(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open CErrors
open Util
open Names
open Univ
open Sorts
open UVars

let template_default_univs = Summary.ref ~name:"template default univs" Univ.Level.Set.empty

let cache_template_default_univs us =
  let open Summary.Ref in
  template_default_univs := Univ.Level.Set.union !template_default_univs us

let template_default_univs_obj =
  Libobject.declare_object {
    (Libobject.default_object "template default univs") with
    cache_function = cache_template_default_univs;
    load_function = (fun _ us -> cache_template_default_univs us);
    discharge_function = (fun x -> Some x);
    classify_function = (fun _ -> Escape);
  }

let add_template_default_univs env kn =
  match Declareops.inductive_template (Environ.lookup_mind kn env) with
  | None -> ()
  | Some template ->
    let _, us = UVars.LevelInstance.levels template.template_defaults in
    Lib.add_leaf (template_default_univs_obj us)

let template_default_univs () =
  let open Summary.Ref in
  !template_default_univs

let _debug_ustate_flag, debug = CDebug.create_full ~name:"ustate" ()
let _debug_ustate_restrict_flag, debug_restrict = CDebug.create_full ~name:"ustate_restrict" ()
let _debug_ustate_model_flag, debug_model = CDebug.create_full ~name:"ustate_model" ()

type universes_entry =
| Monomorphic_entry of Univ.ContextSet.t * UVars.universe_level_subst
  (** The context only mentions global levels, the substitution maps the
      unification levels it replaces to them. *)
| Polymorphic_entry of UVars.UContext.t * Entries.variance_entry

module UNameMap = Id.Map

type uinfo = {
  uname : Id.t option;
  uloc : Loc.t option;
}

open Quality

exception SortInconsistency of UGraph.univ_inconsistency

let sort_inconsistency ?explain cst l r =
  let explain = Option.map (fun p -> UGraph.Other p) explain in
  raise (SortInconsistency (None, (cst, l, r, explain)))

let univ_inconsistency ?explain cst l r =
  let explain = Option.map (fun p -> UGraph.Other p) explain in
  raise (UGraph.UniverseInconsistency (None, (cst, l, r, explain)))

module QSet = QVar.Set
module QMap = QVar.Map

type above_prop = AboveProp | BelowType

module QState : sig
  type t
  type elt = QVar.t
  val empty : t
  val merge : fail:(t -> Quality.t -> Quality.t -> t) -> into:t -> t -> t
  val is_empty : t -> bool
  val add : check_fresh:bool -> rigid:bool -> elt -> t -> t
  val repr : elt -> t -> Quality.t
  val repr_opt : elt -> t -> Quality.t option
  val is_rigid : t -> QVar.t -> bool
  val is_above_prop : t -> QVar.t -> bool
  val unify_quality : fail:(unit -> t) -> Conversion.conv_pb -> Quality.t -> Quality.t -> t -> t
  val undefined : t -> QVar.Set.t
  val collapse : ?except:QVar.Set.t -> only_above_prop:bool -> t -> t
  val pr : Sorts.Quality.printer -> (QVar.t -> Id.t option) -> t -> Pp.t
  val of_elims : QGraph.t -> t
  val elims : t -> QGraph.t
  val set_elims : QGraph.t -> t -> t
  val initial_elims : t -> QGraph.t
  val merge_constraints : (QGraph.t -> QGraph.t) -> t -> t
  val normalize_elim_constraints : t -> ElimConstraints.t -> ElimConstraints.t
end =
struct

type canonical_status =
  | Rigid
  (** Rigid variables may not be set to another *)
  | RelatedToType of above_prop
  (** Quality variables known to be either in Prop or Type. *)
  | Default

type node =
| Equiv of Quality.t
| Canonical of { status : canonical_status }

type t = {
  qmap : node QMap.t;
  (* TODO: use a persistent union-find structure *)
  elims : QGraph.t;
  (** Elimination graph for quality variables. *)
  initial_elims : QGraph.t;
  (** Keep the qvar domain without any constraints to optimize computation. *)
}

type elt = QVar.t

let empty = {
  qmap = QMap.empty;
  elims = QGraph.initial_graph;
  initial_elims = QGraph.initial_graph;
}

let is_empty m = QMap.is_empty m.qmap

let rec repr q m = match QMap.find q m.qmap with
| Canonical _ -> QVar q
| Equiv (QVar q) -> repr q m
| Equiv (QConstant _ | QGlobal _ as q) -> q
| exception Not_found -> QVar q

let repr_opt q m = match QMap.find q m.qmap with
| Canonical _ -> None
| Equiv (QVar q) -> Some (repr q m)
| Equiv (QConstant _ | QGlobal _ as q) -> Some q
| exception Not_found -> None

type repr =
| ReprConstant of Quality.constant
| ReprGlobal of QGlobal.t
| ReprVar of QVar.t * canonical_status

let rec repr_node_qvar q m = match QMap.find q m.qmap with
| Canonical { status } -> ReprVar (q, status)
| Equiv q -> repr_node q m
| exception Not_found -> ReprVar (q, Rigid) (* a bit dubious but missing variables are considered rigid *)

and repr_node q m = match q with
| QVar q -> repr_node_qvar q m
| (QConstant qc) -> ReprConstant qc
| (QGlobal q) -> ReprGlobal q

let is_above_prop m q =
  match repr_node_qvar q m with
  | ReprConstant _ | ReprGlobal _ ->
    CErrors.anomaly Pp.(str "is_above_prop called on a defined sort quality.")
  | ReprVar (_, RelatedToType _) -> true
  | ReprVar (_, (Rigid | Default)) -> false

let eliminates_to_prop m q =
  QGraph.eliminates_to_prop m.elims (QVar q)

let is_rigid m q =
  match repr_node_qvar q m with
  | ReprConstant _ | ReprGlobal _
  | ReprVar (_, Rigid) -> true
  | ReprVar (_, (RelatedToType _ | Default)) -> false

let set q qv m =
  let q = repr_node_qvar q m in
  let q, status = match q with
    | ReprVar (q, status) -> q, status
    | ReprConstant _ | ReprGlobal _ -> assert false
  in
  let qv = repr_node qv m in
  let enforce_eq q1 q2 g =
    let ans = QGraph.enforce_eliminates_to q1 q2 (QGraph.enforce_eliminates_to q2 q1 g) in
    let () = QGraph.check_rigid_paths ans in
    ans
  in
  let merge_status from into =
    match from, into with
    | Rigid, _ -> None
    | Default, into -> Some into
    | from, Default -> Some from
    | _, Rigid -> None
    | RelatedToType BelowType, RelatedToType _
    | RelatedToType _, RelatedToType BelowType -> Some (RelatedToType BelowType)
    | RelatedToType AboveProp, RelatedToType AboveProp -> Some (RelatedToType AboveProp)
  in
  match status, qv with
  | status, ReprVar (qv, status') ->
    if QVar.equal q qv then Some m else
    begin match merge_status status status' with
    | None -> None
    | Some merged ->
      let map = if merged == status' then m.qmap else
        QMap.set qv (Canonical { status = merged }) m.qmap
      in
      Some { m with
        qmap = QMap.set q (Equiv (QVar qv)) map;
        elims = enforce_eq (QVar qv) (QVar q) m.elims;
      }
    end
  | Rigid, _ -> None
  | RelatedToType _, ReprConstant (QProp | QType as qc) ->
    let qv = QConstant qc in
    Some { m with
      qmap = QMap.set q (Equiv qv) m.qmap;
      elims = enforce_eq qv (QVar q) m.elims;
    }
  | RelatedToType _, _ -> None
  | Default, ReprConstant qc ->
    if qc == QSProp && eliminates_to_prop m q then None
    (* Is this not redundant with enforce_eq below? *)
    else
      let qv = QConstant qc in
      Some { m with
        qmap = QMap.set q (Equiv qv) m.qmap;
        elims = enforce_eq qv (QVar q) m.elims;
      }
  | Default, ReprGlobal qg ->
    let qv = QGlobal qg in
    Some { m with
      qmap = QMap.set q (Equiv qv) m.qmap;
      elims = enforce_eq qv (QVar q) m.elims;
    }

let set_above_prop q above m =
  let q = repr_node_qvar q m in
  let q, rigid = match q with ReprVar (q, rigid) -> q, rigid | ReprConstant _ | ReprGlobal _ -> assert false in
  match rigid with
  | Rigid -> None
  | Default | RelatedToType AboveProp ->
    Some { m with qmap = QMap.set q (Canonical { status = RelatedToType above }) m.qmap }
  | RelatedToType BelowType -> Some m

let unify_quality ~fail c q1 q2 local = match q1, q2 with
| QConstant QType, QConstant QType
| QConstant QProp, QConstant QProp
| QConstant QSProp, QConstant QSProp -> local
| QGlobal q1, QGlobal q2 -> if QGlobal.equal q1 q2 then local else fail ()
| QConstant QProp, QVar q when c == Conversion.CUMUL ->
  begin match set_above_prop q AboveProp local with
  | Some local -> local
  | None -> fail ()
  end
| QVar qv1, QVar qv2 -> begin match set qv1 q2 local with
    | Some local -> local
    | None -> match set qv2 q1 local with
      | Some local -> local
      | None -> fail ()
  end
| QVar q, QConstant QType when c == CUMUL ->
  begin match set_above_prop q BelowType local with
  | Some local -> local
  | None -> fail ()
  end
| QVar q, (QConstant (QType | QProp | QSProp) | QGlobal _ as qv)
| (QConstant (QType | QProp | QSProp) | QGlobal _ as qv), QVar q ->
  begin match set q qv local with
  | Some local -> local
  | None -> fail ()
  end
| QGlobal _, QConstant _| QConstant _, QGlobal _ -> fail ()
| (QConstant QType, QConstant (QProp | QSProp)) -> fail ()
| (QConstant QProp, QConstant QType) ->
  begin match c with
  | CONV -> fail ()
  | CUMUL -> local
  end
| (QConstant QSProp, QConstant (QType | QProp)) -> fail ()
| (QConstant QProp, QConstant QSProp) -> fail ()

let add ~check_fresh ~rigid q m =
  if check_fresh then assert (not (QMap.mem q m.qmap));
  let add_quality g =
    try QGraph.add_quality (QVar q) g
    with QGraph.AlreadyDeclared as e -> if check_fresh then raise e else g
  in
  let status = if rigid then Rigid else Default in
  { qmap = QMap.add q (Canonical { status }) m.qmap;
    elims = add_quality m.elims;
    initial_elims = add_quality m.initial_elims }

let of_elims elims =
  { empty with elims; initial_elims = elims }

let merge ~fail ~into m' =
  let additional = QSet.diff (QGraph.qvar_domain m'.elims) (QGraph.qvar_domain into.elims) in

  let m = QSet.fold (add ~check_fresh:false ~rigid:false) additional into in
  (* Not rigid for now, will be updated below *)
  (* XXX: What about the additional elim constraints in m'? *)
  let m = QMap.fold (fun s node m ->
    match node with
    | Equiv q ->
      unify_quality ~fail:(fun () -> fail m (QVar s) q) CONV (repr s m) (Quality.subst (fun s -> repr s m) q) m
    | Canonical { status = Default } -> m
    | Canonical { status = RelatedToType AboveProp } ->
      unify_quality ~fail:(fun () -> fail m qprop (QVar s)) CUMUL qprop (repr s m) m
    | Canonical { status = RelatedToType BelowType } ->
      unify_quality ~fail:(fun () -> fail m (QVar s) qtype) CUMUL (repr s m) qtype m
    | Canonical { status = Rigid } ->
      begin match QMap.find_opt s m.qmap with
      | Some Canonical { status = Rigid } -> m
      | Some Canonical { status = Default } ->
        { m with qmap = QMap.set s (Canonical { status = Rigid }) m.qmap }
      | _ -> CErrors.anomaly Pp.(str "QState.merge on incompatible states.")
      end)
    m'.qmap m
  in
  m

(* XXX what about qvars in the elimination graph? *)
let undefined m =
  let filter _ v = match v with
  | Canonical _ -> true
  | Equiv _ -> false
  in
  let mq = QMap.filter filter m.qmap in
  QMap.domain mq

let collapse ?(except=QSet.empty) ~only_above_prop m =
  QMap.fold (fun s node m ->
    match node with
    | Equiv _ -> m
    | Canonical { status = Rigid } -> m
    | Canonical _ when QSet.mem s except -> m
    | Canonical { status = RelatedToType AboveProp } ->
      set s qprop m |> Option.get
    | Canonical { status = RelatedToType BelowType } ->
      (* Something about a check with eliminations was present here *)
      set s qtype m |> Option.get
    | Canonical { status = Default } ->
      if only_above_prop then m
      else set s qtype m |> Option.get )
    m.qmap m

(* The value of a quality under the definitions *)
let value m = function
  | QVar q -> repr q m
  | QConstant _ | QGlobal _ as q -> q

let pr prqvar local_name ({ qmap; elims } as m) =
  let open Pp in
  (* Print the "body" of the QVar, e.g. "α1 := Type", "α2 >= Prop" *)
  let prbody u = function
  | Canonical { status } ->
    begin match status with
    | RelatedToType AboveProp -> str " >= Prop"
    | RelatedToType BelowType -> str " <= Type"
    | Rigid -> str " (rigid)"
    | Default -> mt ()
    end
  | Equiv q ->
    let q = Quality.pr prqvar q in
    str " := " ++ q
  in
  (* Print the "name" (given by the user) of the Qvar, e.g. "(named s)" *)
  let prqvar_name q = match local_name q with
  | None -> mt ()
  | Some qid -> str " (named " ++ Id.print qid ++ str ")"
  in
  let prqvar_full (q1, q2) = QVar.raw_pr q1 ++ prbody q1 q2 ++ prqvar_name q1 in
  (* The equivalences [q <-> q'] of the elimination graph between qualities
     with the same value under the definitions (e.g. [α <-> Type] for
     [α := Type]) are implied by the definitions *)
  let skip_alias q q' = Quality.equal (value m q) (value m q') in
  hov 0 (prlist_with_sep fnl prqvar_full (QMap.bindings qmap) ++
    str " |=" ++ brk (1, 2) ++ hov 0 (QGraph.pr_qualities ~skip_alias prqvar elims))

let elims m = m.elims

let set_elims elims m = { m with elims }

let initial_elims m = m.initial_elims

let merge_constraints f m =
  { m with elims = f m.elims }

let normalize_elim_constraints m cstrs =
  let subst q = match q with
    | QConstant _ | QGlobal _ -> q
    | QVar qv -> repr qv m
  in
  let is_instantiated q = is_qconst q || is_qglobal q in
  let can_drop (q1,_,q2) = not (is_instantiated q1 && is_instantiated q2) in
  let subst_cst (q1,c,q2) = (subst q1,c,subst q2) in
  let cstrs = ElimConstraints.map subst_cst cstrs in
  let cstrs = ElimConstraints.filter can_drop cstrs in
  ElimConstraints.filter (fun (q1, _, q2) -> not @@ Quality.equal q1 q2) cstrs
end

module UPairSet = UnivMinim.UPairSet

type univ_names = UnivNames.universe_binders * (uinfo QVar.Map.t * uinfo Level.Map.t)

(* Checks consistency on the fly using the graph. The graph carries a substitution
  from levels to universes, but informs us of equivalences found between universes. *)
type t =
 { names : univ_names;
   (** Printing/location information *)

   local : Sorts.ElimConstraints.t; (** The local graph of universes (variables and constraints) *)

   (* The universe variables are the universes of the context of the graph [universes] (see
      [UGraph.local_levels]): its local universes, and the ones substituted by rigid local ones.
      The flexible variables, i.e. the unification variables, are those that it considers
      flexible (see [UGraph.is_flexible]). The universes which are demoted, i.e. declared
      globally by a side effect, are global in the graph, with their constraints. *)

   fixed_rigid_universes : bool;
   (** Are the rigid universes fixed. In this case, all the flexible variables will be instantiated during minimization *)

   fixed_rigid_constraints : bool;
  (** Are the (rigid) constraints fixed. In this case, at each constraint addition, we check that no new constraint on rigid universes
    are implied. *)

   sort_variables : QState.t;
   (** Local quality variables. *)

   universes : UGraph.t;
   (** The current graph extended with the local constraints *)

   initial_universes : UGraph.t;
   (** The graph at the creation of the evar_map + local universes
                                     (but not local constraints) *)

   variances : InferCumulativity.variances option;
   minim_extra : UnivMinim.extra;
   supply : UnivGen.Supply.t;
   (** Fresh w.r.t. the unification levels and sort variables of the state *)
 }

(** 3 Projections *)

let subst uctx = UGraph.subst ~local:true uctx.universes

(* Only the flexible universes are substituted in terms: the rigid ones, e.g. those named by the
   user or of sections, stay as they are even when they are equal to other universes. *)
let subst_fn uctx = UGraph.normalize_flexible uctx.universes

(* Whether [u] is rigid, for a canonical or a substituted universe *)
let is_rigid_level uctx u =
  match UGraph.alias_rigidity uctx.universes u with
  | Some rigid -> rigid
  | None -> not (UGraph.is_flexible uctx.universes u)

let ugraph uctx = uctx.universes

let is_flexible l uctx = UGraph.is_flexible uctx.universes l

let add_parameter_only_levels uctx levels =
  let levels = Level.Set.filter (fun l -> is_flexible l uctx) levels in
  if Level.Set.is_empty levels then uctx else
  let parameter_only = Level.Set.union levels uctx.minim_extra.UnivMinim.parameter_only in
  { uctx with minim_extra = { uctx.minim_extra with UnivMinim.parameter_only } }

let add_internal_levels uctx levels =
  let levels = Level.Set.filter (fun l -> is_flexible l uctx) levels in
  if Level.Set.is_empty levels then uctx else
  let internal = Level.Set.union levels uctx.minim_extra.UnivMinim.internal in
  { uctx with minim_extra = { uctx.minim_extra with UnivMinim.internal } }

let flexible_variables uctx = UGraph.flexible_local_levels uctx.universes

(* The universe variables which are not flexible: the rigid local universes, canonical or
   substituted *)
let rigid_variables uctx = UGraph.rigid_local_levels uctx.universes

(* The rigidity of universes is recorded in the graphs. [initial_universes] is updated too, as
   it is used to rebuild [universes] (see [restrict_univ_constraints]). *)
let set_rigidity rigid levels uctx =
  if Level.Set.is_empty levels then uctx
  else
    let set g = Level.Set.fold (UGraph.set_rigid rigid) levels g in
    { uctx with universes = set uctx.universes; initial_universes = set uctx.initial_universes }

let is_declared uctx l = UGraph.is_declared uctx.universes l
let empty =
  { names = UnivNames.empty_binders, (QVar.Map.empty, Level.Map.empty);
    local = Sorts.ElimConstraints.empty ;
    fixed_rigid_universes = false;
    fixed_rigid_constraints = false;
    sort_variables = QState.empty;
    (* Local graphs, as in [from_env]: the universes added later are local, and so can be
       flexible (see [UGraph.is_flexible]) *)
    universes = UGraph.set_local UGraph.initial_universes;
    initial_universes = UGraph.set_local UGraph.initial_universes;
    variances = None;
    minim_extra = UnivMinim.empty_extra;
    supply = UnivGen.Supply.empty; }

let id_of_level uctx l =
  try (Level.Map.find l (snd (snd uctx.names))).uname
  with Not_found -> None

let loc_of_level uctx l =
  try (Level.Map.find l (snd (snd uctx.names))).uloc
  with Not_found -> None

let id_of_qvar uctx l =
  try (QVar.Map.find l (fst (snd uctx.names))).uname
  with Not_found -> None

let is_rigid_qvar uctx q = QState.is_rigid uctx.sort_variables q

let get_uname info = match info.uname with
| None -> raise Not_found
| Some id -> id

let qualid_of_qvar_names (bind, (qrev,_)) l =
  try Some (Libnames.qualid_of_ident (get_uname (QVar.Map.find l qrev)))
  with Not_found ->
    UnivNames.qualid_of_quality bind (QVar l)

let qualid_of_level_names (bind, (_,urev)) l =
  try Some (Libnames.qualid_of_ident (get_uname (Level.Map.find l urev)))
  with Not_found ->
    UnivNames.qualid_of_level bind l

let qualid_of_level uctx l = qualid_of_level_names uctx.names l

let pr_uctx_qvar_names names l =
  match qualid_of_qvar_names names l with
  | Some qid -> Libnames.pr_qualid qid
  | None -> QVar.raw_pr l

let quality_printer_names names = {
  Sorts.Quality.prvar = pr_uctx_qvar_names names;
  prglobal = (UnivNames.quality_printer (fst names)).prglobal;
}

let quality_printer uctx = quality_printer_names uctx.names

let pr_uctx_level_names names l =
  match qualid_of_level_names names l with
  | Some qid -> Libnames.pr_qualid qid
  | None -> Level.raw_pr l

let sort_printer_names names = {
  Sorts.prq = quality_printer_names names;
  pru = pr_uctx_level_names names;
}

let sort_printer uctx = sort_printer_names uctx.names

let pr_uctx_level uctx l = pr_uctx_level_names uctx.names l

let pr_uctx_qglobal uctx q =
  UnivNames.pr_quality_with_global_universes ~binders:(fst uctx.names) (QGlobal q)

let pr_uctx_qvar uctx l = pr_uctx_qvar_names uctx.names l

let pr_weak prl {minim_extra={UnivMinim.weak_constraints=weak; above_prop; above_zero}} =
  let open Pp in
  v 0 (
    prlist_with_sep cut (fun (u,v) -> h (Universe.pr prl u ++ str " ~ " ++ Universe.pr prl v)) (UPairSet.elements weak)
    ++ if UPairSet.is_empty weak || Level.Set.is_empty above_prop then mt() else cut () ++
    prlist_with_sep cut (fun u -> h (str "Prop ≤ " ++ prl u)) (Level.Set.elements above_prop) ++
    if Level.Set.is_empty above_prop || Level.Set.is_empty above_zero then mt() else cut () ++
    prlist_with_sep cut (fun u -> h (str "Prop ≤ " ++ prl u)) (Level.Set.elements above_zero))

let pr_sort_opt_subst uctx =
  let local_name q = try Some (get_uname (QVar.Map.find q (fst @@ snd uctx.names)))
    with Not_found -> None
  in
  QState.pr (quality_printer uctx)
    local_name
    uctx.sort_variables

let is_empty uctx =
  Level.Set.is_empty (flexible_variables uctx) &&
  QState.is_empty uctx.sort_variables &&
  Option.is_empty uctx.variances &&
  UPairSet.is_empty uctx.minim_extra.weak_constraints &&
  Level.Set.is_empty uctx.minim_extra.above_prop &&
  Level.Set.is_empty uctx.minim_extra.above_zero &&
  (let levels, cstrs, eqs = UGraph.constraints_of_universes ~only_local:true uctx.universes in
   Level.Set.is_empty levels && UnivConstraints.is_empty cstrs && Level.Map.is_empty eqs)

let pr ?(local=false) ctx =
  let open Pp in
  let prl = pr_uctx_level ctx in
  if is_empty ctx then mt ()
  else
    let _, cstrs, eqs = UGraph.constraints_of_universes ~only_local:local ctx.universes in
    (* All the defined variables on one line, breaking only between two
       definitions (unless one does not fit on a line) *)
    let preq (l, (localeq, univ)) =
      let pr = prl l ++ str " = " ++ Univ.Universe.pr prl univ ++
        (match localeq with Loop_checking.Local -> str " (local)" | _ -> str " (global)")
      in
      let flat = unbreakable pr in
      if Unicode.utf8_length (string_of_ppcmds flat) <= 70 then flat else hov 2 pr
    in
    (* The flexible variables are printed with a ? *)
    let prvar l = if is_flexible l ctx then str "?" ++ prl l else prl l in
    v 0
      (str"UNIVERSE VARIABLES:" ++ brk(0,1) ++
       h (Level.Set.pr prvar (UGraph.local_levels ctx.universes)) ++ fnl () ++
       str"DEFINED LOCAL VARIABLES:" ++ brk(0,1) ++
       hov 0 (prlist_with_sep pr_comma preq (Level.Map.bindings eqs)) ++ fnl () ++
       str"UNIVERSES:"++brk(0,1)++
       Univ.UnivConstraints.pr_grouped prl cstrs ++ fnl() ++
       str"SORTS:"++brk(0,1)++
       h (pr_sort_opt_subst ctx) ++ fnl() ++
       (pr_opt (fun variances -> str"VARIANCES:"++brk(0,1)++
       InferCumulativity.pr_variances prl variances ++ fnl ()) ctx.variances) ++
       str "WEAK CONSTRAINTS:"++brk(0,1)++
       h (pr_weak prl ctx) ++ fnl ())

let filter_set_constraints cstrs =
  UnivConstraints.filter (fun (l, d, r) -> not (Universe.is_type0 l && d == Le)) cstrs

(* The local equations of the substitution: those of the rigid local universes, which are
   variables of the context, and those of the global universes. The flexible universes are
   substituted in terms, they are not variables. *)
let constraints_of_substitution graph substitution (levels, cstrs) =
   Level.Map.fold (fun l (locality, u) (levels, cstrs) ->
     match locality with
     | UGraph.Global -> levels, UnivConstraints.add (Universe.make l, Eq, u) cstrs
     | UGraph.Local ->
       if UGraph.is_context_level graph l then
         Level.Set.add l levels, UnivConstraints.add (Universe.make l, Eq, u) cstrs
       else levels, cstrs) substitution (levels, cstrs)

let univ_context_set uctx : Univ.ContextSet.t =
  let levels, cstrs, eqs =
    UGraph.constraints_of_universes ~only_local:true uctx.universes in
  let cstrs = filter_set_constraints cstrs in
  constraints_of_substitution uctx.universes eqs (levels, cstrs)

(* [Level.Set.mem l (Univ.ContextSet.levels (univ_context_set uctx))], without
   computing the constraints *)
let is_context_level uctx l = UGraph.is_context_level uctx.universes l

let univ_context_set uctx =
  let ctx = univ_context_set uctx in
  debug Pp.(fun () -> str"Rigid context set of " ++ pr ~local:true uctx ++ fnl () ++ str" = " ++ Univ.ContextSet.pr Level.raw_pr ctx);
  ctx

let context_set uctx =
  let levels, univ_csts = univ_context_set uctx in
  levels, (uctx.local, univ_csts)

let merge_univ_constraints uctx cstrs g =
  try UGraph.merge_constraints cstrs g
  with UGraph.UniverseInconsistency (_, i) ->
    raise (UGraph.UniverseInconsistency (Some (sort_printer uctx), i))

type constraint_source =
| Internal
| Rigid
| Static

let merge_elim_constraints ?(src = Internal) uctx cstrs g =
  try
    let g = QGraph.merge_constraints cstrs g in
    match src with
    | Static -> g
    | Internal ->
      let () = if not (ElimConstraints.is_empty cstrs) then QGraph.check_rigid_paths g in
      g
    | Rigid ->
      let fold (q1, _, q2) accu = QGraph.add_rigid_path q1 q2 accu in
      Sorts.ElimConstraints.fold fold cstrs g
  with QGraph.(EliminationError (QualityInconsistency (_, i))) ->
    raise (QGraph.(EliminationError (QualityInconsistency (Some (quality_printer uctx), i))))

let uname_union s t =
  if s == t then s
  else
    UNameMap.merge (fun k l r ->
        match l, r with
        | Some _, _ -> l
        | _, _ -> r) s t

let names_union ((qbind,ubind),(qrev,urev)) ((qbind',ubind'),(qrev',urev')) =
  let qbind = uname_union qbind qbind'
  and ubind = uname_union ubind ubind'
  and qrev = QVar.Map.union (fun _ l _ -> Some l) qrev qrev'
  and urev = Level.Map.lunion urev urev' in
  ((qbind,ubind),(qrev,urev))

(* [subst] are the new aliases of [graph]. The non-rigid ones are substituted in the terms (see
   [subst_fn]): they are no longer variables, and lose their variances. The rigid ones stay in
   the terms: they stay variables, with their variances, and their equations are part of the
   context. *)
let update_univ_subst_gen f graph variances subst =
  let substituted l = match UGraph.alias_rigidity graph l with
    | Some rigid -> not rigid
    | None -> false
  in
  Option.map (fun variances -> List.fold_right (fun (l, u) variances ->
    let variances = UnivMinim.update_variances variances l (Univ.Universe.levels (f u)) in
    if substituted l then Level.Map.remove l variances else variances) subst variances) variances

let update_univ_subst = update_univ_subst_gen identity
let update_univ_expr_subst = update_univ_subst_gen Universe.of_expr

let push_subst eqs graph =
  let fold l (local, u) (graph, equivs) =
    try let graph, equivs' = UGraph.set l u graph in
      graph, (l, u) :: List.map (fun (l, u) -> l, Universe.of_expr u) equivs' @ equivs
    with Loop_checking.NotCanonical
       | Loop_checking.OccurCheck
       | Loop_checking.InconsistentEquality ->
        let graph, equivs' = UGraph.enforce_constraint (Universe.make l, Eq, u) graph in
        graph, List.map (fun (l, u) -> l, Universe.of_expr u) equivs' @ equivs
  in
  Level.Map.fold fold eqs (graph, [])

let merge ~into:uctx uctx' =
  if uctx == uctx' then uctx
  else if is_empty uctx' then uctx
  else
    let () = debug Pp.(fun () -> str"Union of " ++ pr ~local:true uctx ++ str " and " ++ spc () ++ pr ~local:true uctx') in
    (* Note: levelsr does not contain the domain of eqs *)
    let levelsr, cstrsr, eqs = UGraph.constraints_of_universes ~only_local:true uctx'.universes in
    (* Declare all levels: we are going to [set] the defined ones *)
    let levelsr = Level.Set.union levelsr (Level.Map.domain eqs) in
    let () = debug Pp.(fun () -> str"Levelsr = " ++ Level.Set.pr Level.raw_pr levelsr) in
    let uctx_subst = subst uctx in
    let levelsr = Level.Set.diff levelsr (Level.Map.domain uctx_subst) in
    let () = debug Pp.(fun () -> str"Levelsr = " ++ Level.Set.pr Level.raw_pr levelsr) in
    let local = ElimConstraints.union uctx.local uctx'.local in
    let names = names_union uctx.names uctx'.names in
    let variances = Option.union InferCumulativity.union_variances uctx.variances uctx'.variances in
    let extra = UnivMinim.extra_union uctx.minim_extra uctx'.minim_extra in
    let declarenew levels g =
      Level.Set.fold (fun u g ->
        if UGraph.is_declared g u then g
        else UGraph.add_universe u ~strict:false
        ~rigid:(is_rigid_level uctx' u) g) levels g
    in
    (* A universe of both states is rigid when it is rigid in one of them: a rigid universe is
       never made flexible *)
    let rigid g = Level.Set.fold (UGraph.set_rigid true) (rigid_variables uctx') g in
    let fail_union s q1 q2 =
      if QGraph.ignore_constraints (QState.elims uctx.sort_variables) then s else
      CErrors.user_err
        Pp.(str "Could not merge universe contexts: could not unify" ++ spc() ++
           Quality.raw_pr q1 ++ strbrk " and " ++ Quality.raw_pr q2 ++ str ".")
    in
    let universes = rigid (declarenew levelsr uctx.universes) in
    let universes, equivs = push_subst eqs universes in
    let variances = update_univ_subst universes variances equivs in
    debug Pp.(fun () -> str"Union of substitutions = " ++ UGraph.pr ~local:true Level.raw_pr universes);
    let universes, equivs = merge_univ_constraints uctx cstrsr universes in
    let variances = update_univ_expr_subst universes variances equivs in
    let uctx = { names;
        local;
        fixed_rigid_universes = uctx.fixed_rigid_universes;
        fixed_rigid_constraints = uctx.fixed_rigid_constraints;
        sort_variables = QState.merge ~fail:fail_union ~into:uctx.sort_variables uctx'.sort_variables;
        initial_universes = rigid (declarenew levelsr uctx.initial_universes);
        universes;
        variances;
        minim_extra = extra;
        supply = UnivGen.Supply.union uctx.supply uctx'.supply } in
    debug Pp.(fun () -> str"Union = " ++ pr ~local:true uctx);
    uctx

let union uctx uctx' = merge ~into:uctx uctx'

let universe_context_set uctx = univ_context_set uctx

let sort_context_set uctx =
  let us, csts = context_set uctx in
  (QState.undefined uctx.sort_variables, us), csts

let constraints uctx = snd (context_set uctx)

let compute_instance_binders uctx inst =
  let (qrev, urev) = snd uctx.names in
  let qinst, uinst = LevelInstance.to_array inst in
  let qmap = function
    | QVar q ->
      begin try Name (get_uname (QVar.Map.find q qrev))
      with Not_found -> Anonymous
      end
    | QConstant _ | QGlobal _ -> assert false
  in
  let umap lvl =
    try Name (get_uname (Level.Map.find lvl urev))
    with Not_found -> Anonymous
  in
  {quals = Array.map qmap qinst; univs =  Array.map umap uinst}

(* The constraints of a declaration are instantiated at each of its uses, and printed, so we
   remove the inequalities that the others entail: e.g. [u < w] with [u <= v] and [v < w], which
   the graph keeps (its clauses with a single premise are not kept irredundant), and those with an
   algebraic universe making equal the maxima of copies of universes,
   [max(u,v) = max(u',v') = max(u'',v'')], of which the pairwise encoding is quadratic. The
   graph of the constraints is built once, without the global
   constraints, which can only entail more, and each candidate is removed from it when the
   remaining clauses entail it: the remaining constraints have the same models. The candidates
   with the most levels are tried first, so that a constraint subsumed by a smaller one is the one
   removed.
   This needs the clauses of the graph to be the ones of the constraints: the graph keeps the
   premises that the other clauses make redundant (see [UGraph.keep_redundant_premises]), and
   the universes it makes equal must be made equal by the equalities of [csts], which are never
   removed. Otherwise a merge may come from a candidate, e.g. [u = v] from [max(u, w) <= v] and
   [v <= u], and then entail it: the constraints are kept as they are. *)
let remove_redundant_constraints csts =
  let size u = List.length (Universe.repr u) in
  (* A constraint [l <= r] can only be entailed by the others if each level of [l] has another
     upper bound: it is in the left-hand side of another inequality, or in an equality *)
  let bounds = UnivConstraints.fold (fun (l, d, r) acc ->
      let add acc (v, _) = Level.Map.update v (fun n -> Some (Option.default 0 n + 1)) acc in
      let acc = List.fold_left add acc (Universe.repr l) in
      if d == Eq then
        (* counted twice, as equalities are never removed *)
        let acc = List.fold_left add (List.fold_left add acc (Universe.repr l)) (Universe.repr r) in
        List.fold_left add acc (Universe.repr r)
      else acc) csts Level.Map.empty in
  let has_other_bound (v, _) = Level.Map.find v bounds >= 2 in
  let candidates = UnivConstraints.fold (fun (l, d, r as c) acc ->
    let n = size l + size r in
    if d == Le && List.for_all has_other_bound (Universe.repr l) then (n, c) :: acc else acc)
    csts [] in
  if CList.is_empty candidates then csts
  else
    let candidates = List.stable_sort (fun (n, _) (n', _) -> Int.compare n' n) candidates in
    let levels = UnivConstraints.levels csts in
    let graph csts =
      let g = UGraph.keep_redundant_premises (UGraph.set_local UGraph.initial_universes) in
      let g = Level.Set.fold (fun v g -> if Level.is_set v then g else
        UGraph.add_universe v ~strict:false ~rigid:false g) levels g in
      UGraph.merge_constraints csts g
    in
    let equalities_entailed equivs =
      CList.is_empty equivs ||
      let eqs = UnivConstraints.filter (fun (_, d, _) -> d == Eq) csts in
      match graph eqs with
      | exception UGraph.UniverseInconsistency _ -> false
      | geqs, _ ->
        List.for_all (fun (l, (l', k)) ->
            let u = Universe.make l and u' = Universe.make l' in
            let c = if k >= 0 then (u, UnivConstraint.Eq, Universe.addn u' k)
              else (Universe.addn u (-k), UnivConstraint.Eq, u') in
            UGraph.check_constraint geqs c) equivs
    in
    match graph csts with
    | exception UGraph.UniverseInconsistency _ -> csts
    | _, equivs when not (equalities_entailed equivs) -> csts
    | g, _ ->
      fst (List.fold_left (fun (csts, g) (_, c) ->
          match UGraph.remove_if_entailed c g with
          | Some g -> UnivConstraints.remove c csts, g
          | None -> csts, g) (csts, g) candidates)

let remove_redundant_constraints csts =
  let csts' = remove_redundant_constraints csts in
  debug Pp.(fun () ->
    let n = UnivConstraints.cardinal csts and n' = UnivConstraints.cardinal csts' in
    if n = n' then mt () else
      str "Removed " ++ int (n - n') ++ str " redundant constraints out of " ++ int n);
  csts'

let context uctx =
  let qvars = QState.undefined uctx.sort_variables in
  let levels, csts = univ_context_set uctx in
  let csts = remove_redundant_constraints csts in
  UContext.of_context_set (compute_instance_binders uctx) ((qvars, uctx.local), (levels, csts))

type named_universes_entry = universes_entry * UnivNames.universe_binders

let check_mono_sort_constraints uctx =
  (* This looks very stringent but it passes nonetheless all the tests? *)
  let () = assert (Sorts.ElimConstraints.is_empty uctx.local) in
  univ_context_set uctx

let globalized_entry ~subst ctx (qs, us) =
  let ctx, subst = UnivGen.globalize_context_set ~subst ctx in
  Monomorphic_entry (ctx, subst), (qs, Id.Map.map (UnivGen.globalized_level subst) us)

let monomorphic_entry ctx binders = globalized_entry ~subst:Level.Map.empty ctx binders

(* The unification levels defined to a level which is not a unification level, e.g. the global
   level that replaced them in a previous declaration. The graph also records the definitions of
   global levels, made equal to others: these are constraints of the declaration, and are not
   replaced *)
let global_definitions uctx =
  Level.Map.fold (fun l (_, u) acc ->
      if not (Level.is_unif l) then acc
      else match Universe.level u with
      | Some g when not (Level.is_unif g) -> Level.Map.add l (Universe.make g) acc
      | Some _ | None -> acc)
    (subst uctx) Level.Map.empty

(* The levels of [uctx] defined to global levels, e.g. the global levels that replaced
   them in a previous declaration, are replaced by these levels, already declared *)
let uctx_monomorphic_entry uctx (ls, csts) binders =
  let subst = global_definitions uctx in
  let ls = Level.Set.filter (fun l -> not (Level.Map.mem l subst)) ls in
  globalized_entry ~subst (ls, csts) binders

let entry_subst = function
  | Monomorphic_entry (_, subst), _ -> subst
  | Polymorphic_entry _, _ -> Level.Map.empty

let univ_entry ~poly ?variances uctx =
  let (binders, _) = uctx.names in
  if PolyFlags.univ_poly poly then Polymorphic_entry (context uctx, variances), binders
  else
    (assert (Option.is_empty variances);
     uctx_monomorphic_entry uctx (check_mono_sort_constraints uctx) binders)

(** Merge the given constraint set in the universe context. Assumes the universes
  from the constraints are already declared. *)
let merge_constraints uctx cstrs =
  let universes, equivs = merge_univ_constraints uctx cstrs uctx.universes in
  let variances = update_univ_expr_subst universes uctx.variances equivs in
  { uctx with universes; variances }

(** Merge the given context set in the universe context.
  Does not assume the universes from the context are already declared. *)
let merge_context_universes ~strict uctx (us, csts)  =
  debug Pp.(fun () -> str"merge_context_universes : " ++ Univ.ContextSet.pr Level.raw_pr (us, csts));
  let declarenew g = Level.Set.fold (fun v g -> if Level.is_set v then g else
    try UGraph.add_universe v ~strict ~rigid:true g with UGraph.AlreadyDeclared -> g) us g in
  let uctx = merge_constraints { uctx with universes = declarenew uctx.universes;
    initial_universes = declarenew uctx.initial_universes } csts in
  debug Pp.(fun () -> str"After merge of context set: " ++ pr uctx);
  uctx

let elim_graph uctx = QState.elims uctx.sort_variables
let initial_elim_graph uctx = QState.initial_elims uctx.sort_variables

let is_above_prop uctx qv = QState.is_above_prop uctx.sort_variables qv

let of_names (ubind,(revqbind,revubind)) =
  let revqbind = QVar.Map.map (fun id -> { uname = Some id; uloc = None }) revqbind in
  let revubind = Level.Map.map (fun id -> { uname = Some id; uloc = None }) revubind in
  let qgraph = QVar.Map.fold (fun v _ -> QGraph.add_quality (QVar v)) revqbind QGraph.initial_graph in
  { empty with names = (ubind,(revqbind,revubind));
               sort_variables = QState.of_elims qgraph; }

let universe_of_name uctx s =
  UNameMap.find s (snd (fst uctx.names))

let quality_of_name uctx s =
  Id.Map.find s (fst (fst uctx.names))

let name_level level id uctx =
  let ((qbind,ubind),(qrev,urev)) = uctx.names in
  assert(not(Id.Map.mem id ubind));
  let ubind = Id.Map.add id level ubind in
  let urev = Level.Map.add level { uname = Some id; uloc = None } urev in
  { uctx with names = ((qbind,ubind),(qrev,urev)) }

let universe_binders uctx =
  let named, _ = uctx.names in
  named

let nf_qvar uctx q = QState.repr q uctx.sort_variables

let nf_qvar_opt uctx q = QState.repr_opt q uctx.sort_variables

exception UniversesDiffer

let { Goptions.get = weak_constraints } =
  Goptions.declare_bool_option_and_ref
    ~key:["Cumulativity";"Weak";"Constraints"]
    ~value:true
    ()

let level_inconsistency cst l r =
  let mk u = Sorts.sort_of_univ @@ Universe.make u in
  raise (UGraph.UniverseInconsistency (None, (cst, mk l, mk r, None)))

let nf_universe uctx u =
  UnivSubst.(subst_univs_universe (subst_fn uctx)) u

let nf_level uctx u =
  UnivSubst.(level_subst_of (subst_fn uctx)) u

let nf_instance uctx u = Instance.subst_opt_fn (nf_qvar_opt uctx, subst_fn uctx) u

let nf_quality uctx q = Quality.subst_opt (nf_qvar_opt uctx) q

let nf_sort uctx s = Sorts.subst_opt_fn (nf_qvar_opt uctx, subst_fn uctx) s

let nf_relevance uctx r = match r with
| Relevant | Irrelevant -> r
| RelevanceVar q ->
  match nf_qvar_opt uctx q with
  | None -> if QState.is_above_prop uctx.sort_variables q then Relevant else r
  | Some (QConstant QSProp) -> Sorts.Irrelevant
  | Some (QConstant QProp | QConstant QType | QGlobal _) -> Sorts.Relevant
  | Some (QVar q') ->
    (* XXX currently not used in nf_evars_and_universes_opt_subst
       does it matter? *)
    if QState.is_above_prop uctx.sort_variables q' then Relevant
    else if QVar.equal q q' then r
    else Sorts.RelevanceVar q'

let nf_universes uctx c =
  let nf_univ u = subst_fn uctx u in
  let rec self () c = match Constr.kind c with
  | Evar (evk, args) ->
    let args' = SList.Smart.map (self ()) args in
    if args == args' then c else Constr.mkEvar (evk, args')
  | _ -> UnivSubst.map_sorts_opt_subst_with_binders ignore self (nf_relevance uctx) (nf_qvar_opt uctx) nf_univ () c
  in
  self ()  c

type sort_classification =
| USmall (* Set, i.e. the universe 0 *)
| ULevel of Level.t * Universe.t (* Var or Global *)
| UAlgebraic of Universe.t (* Arbitrary algebraic expression *)

let classify u =
  if Universe.is_type0 u then USmall
  else match Universe.level u with
  | None -> UAlgebraic u
  | Some l -> ULevel (l, u)

let update_local_expr_equivalences universes local equivs =
  let variances = update_univ_expr_subst universes local.variances equivs in
  { local with universes; variances }

let update_local_equivalences universes local equivs =
  let variances = update_univ_subst universes local.variances equivs in
  { local with universes; variances }

let add_local_univ cstr local =
  let universes, equivs = UGraph.enforce_constraint cstr local.universes in
  update_local_expr_equivalences universes local equivs

(* Constraint with algebraic on the left and a single level on the right *)
let enforce_leq_up u v local =
  add_local_univ (u, Le, Universe.make v) local

let pr_level_equiv =
  let open Pp in
  let pr_subst (l, u) = Level.raw_pr l ++ str " := " ++ Universe.pr Level.raw_pr u in
  prlist_with_sep spc pr_subst

let pr_graph g =
  let repr = UGraph.repr ~local:true g in
  UGraph.pr_universes Level.raw_pr repr

let instantiate_variable l (b : Universe.t) local =
  debug Pp.(fun () -> str"Instantiating " ++ Level.raw_pr l ++ str " with " ++ Universe.pr Level.raw_pr b ++ str" variances? " ++ bool (not (Option.is_empty local.variances)));
  debug Pp.(fun () -> str"Constraints: :" ++ pr_graph local.universes);
  let universes, equivs =
    try UGraph.set l b local.universes
    with Loop_checking.NotCanonical
       | Loop_checking.OccurCheck -> UGraph.enforce_constraint (Universe.make l, Eq, b) local.universes
       | UGraph.InconsistentEquality ->
      debug Pp.(fun () -> str"Inconsistent equality!");
      univ_inconsistency Eq (Sorts.sort_of_univ (Universe.make l)) (Sorts.sort_of_univ b)
  in
  let equivs = (l, b) :: List.map (fun (l, u) -> l, Universe.of_expr u) equivs in
  debug Pp.(fun () -> str"Equivalences from set: " ++ pr_level_equiv equivs);
  debug_model Pp.(fun () -> str"Model after set: " ++ pr_graph universes);
  let local = update_local_equivalences universes local equivs in
  debug Pp.(fun () -> str"Substitution after set: " ++ Level.Set.pr Level.raw_pr (flexible_variables local));
  local

let get_constraint = function
| Conversion.CONV -> UnivConstraint.Eq
| Conversion.CUMUL -> UnivConstraint.Le

let warn_template =
  CWarnings.create_warning ~from:[CWarnings.CoreCategories.fragile] ~default:Disabled ~name:"bad-template-constraint" ()

let do_warn_template = CWarnings.create_in warn_template
    Pp.(fun (uctx,csts) ->
        str "Adding constraints involving global template universes:" ++ spc() ++
        UnivConstraints.pr (pr_uctx_level uctx) csts )

(*FIXME: MS reenable warning *)
let _warn_template uctx csts =
  match CWarnings.warning_status warn_template with
  | Disabled -> ()
  | Enabled | AsError ->
  let is_template u = Level.Set.subset (Universe.levels u) (template_default_univs()) in
  let csts = UnivConstraints.filter (fun (u,_,v as cst) ->
      not (Universe.is_type0 u) && not (Universe.is_type0 v) &&
      (is_template u || is_template v) &&
      not (UGraph.check_constraint uctx.universes cst)) csts in
  if not @@ UnivConstraints.is_empty csts then
    do_warn_template (uctx,csts)

let unify_quality c s1 s2 l =
  let fail () =
    if QGraph.ignore_constraints (QState.elims l.sort_variables) then l.sort_variables else
    sort_inconsistency (get_constraint c) s1 s2
  in
  { l with
    sort_variables = QState.unify_quality ~fail
        c (Sorts.quality s1) (Sorts.quality s2) l.sort_variables;
  }

let normalize_universe graph u = UnivSubst.(subst_univs_universe (UGraph.normalize graph)) u

let add_local_univ fo c local =
  let is_flexible local l = UGraph.is_flexible local.universes l in
  let all_rigid = Universe.for_all (fun (l,k) -> not (is_flexible local l)) in
  if fo then
    if UGraph.check_constraint local.universes c then local
    else raise UniversesDiffer
  else if local.fixed_rigid_constraints then
    (* Check that we don't add a constraint that is too strict w.r.t. rigid universes *)
    let (l, cst, r) = c in
    if all_rigid l && all_rigid r then
      if UGraph.check_constraint local.universes c then local
      else
        (* The constraint is too strict *)
        raise (UGraph.UniverseInconsistency (None, (cst, Sorts.sort_of_univ l, Sorts.sort_of_univ r, None)))
    else add_local_univ c local
  else add_local_univ c local

let process_constraints ?src uctx cstrs =
  let open UnivProblem in
  (* let quals = elim_graph uctx in *)
  let normalize local u = UGraph.normalize local.universes u in
  let qnormalize local q = QState.repr_opt q local.sort_variables in
  let normalize_univ local u = normalize_universe local.universes u in
  let normalize_sort local s = Sorts.subst_opt_fn (qnormalize local, normalize local) s in
  let nf_constraint local = function
    | QElimTo (a, b) -> QElimTo (Quality.subst_opt (qnormalize local) a, Quality.subst_opt (qnormalize local) b)
    | QLeq (a, b) -> QLeq (Quality.subst_opt (qnormalize local) a, Quality.subst_opt (qnormalize local) b)
    | QEq (a, b) -> QEq (Quality.subst_opt (qnormalize local) a, Quality.subst_opt (qnormalize local) b)
    | ULub (c, u, v) -> ULub (c, normalize_univ local u, normalize_univ local v)
    | UWeak (u, v) -> UWeak (normalize_univ local u, normalize_univ local v)
    | UEq (u, v) -> UEq (normalize_sort local u, normalize_sort local v)
    | ULe (u, v) -> ULe (normalize_sort local u, normalize_sort local v)
  in
  let is_flexible local l = UGraph.is_flexible local.universes l in
  let all_flexible local = Universe.for_all (fun (l,k) -> is_flexible local l) in
  let equalize_small fo s local =
    if UGraph.check_eq local.universes Universe.type0 s then local
    else match classify s with
    | USmall -> assert false
    | ULevel (r, ru) ->
      if is_flexible local r then
        try instantiate_variable r Universe.type0 local
        with UGraph.OccurCheck -> assert false
      else
        (* Warn? Setting a rigid universe to 0 *)
        add_local_univ fo (ru, Eq, Universe.type0) local
    | UAlgebraic u ->
      let inst = univ_level_rem Level.set u u in
      let repr = Univ.Universe.repr inst in
      if List.for_all (fun (l, k) -> Int.equal k 0 && is_flexible local l) repr then (* No n+k expression, we can just unify set with each expression *)
        let rec instantiate_univ local repr =
          List.fold_left (fun local (l, _) ->
            try
              match normalize local l with
              | None ->
                if is_flexible local l then instantiate_variable l Universe.type0 local
                else add_local_univ fo (Universe.make l, Eq, Universe.type0) local
              | Some u -> instantiate_univ local (Univ.Universe.repr u)
            with UGraph.OccurCheck -> assert false) local repr
        in instantiate_univ local repr
      else univ_inconsistency Eq Sorts.set (Sorts.sort_of_univ s)
  in
  let equalize_variables fo l' r' local =
    if Level.equal l' r' then local
    else
      if is_flexible local l' then
        (* When both are flexible, instantiate the one with fewer constraints: instantiating a
           variable moves all its constraints to the other one, so instantiating the one which
           accumulated many (e.g. lower bounds) each time it is equated with a fresh one is quadratic *)
        if is_flexible local r' &&
           UGraph.clause_count local.universes r' < UGraph.clause_count local.universes l' then
          instantiate_variable r' (Universe.make l') local
        else
        instantiate_variable l' (Universe.make r') local
      else if is_flexible local r' then
        instantiate_variable r' (Universe.make l') local
      else
        if (Level.is_set l') || (Level.is_set r') then
          level_inconsistency Eq l' r'
        else
          add_local_univ fo (Universe.make l', Eq, Universe.make r') local
  in
  let equalize_variables fo l r local =
    try equalize_variables fo l r local
    with UGraph.OccurCheck -> add_local_univ fo (Universe.make l, Eq, Universe.make r) local
  in
  let equalize_algebraic fo l ru local =
    if univ_level_mem l ru then
      (* [l = max(l, inst)] only says [inst <= l]: instantiating [l := inst] would lose the
         solutions where [l] is larger, e.g. make a universe of the binders [Set] when [inst] is *)
      enforce_leq_up (univ_level_rem l ru ru) l local
    else if Level.Set.mem l (Universe.levels ru) then
      (* [l = max(l+k, ...)] with [k > 0] *)
      univ_inconsistency Eq (sort_of_univ (Universe.make l)) (sort_of_univ ru)
    else if is_flexible local l then
      (try instantiate_variable l ru local
       with UGraph.OccurCheck -> assert false)
    else
      add_local_univ fo (Universe.make l, Eq, ru) local
  in
  let equalize_universes fo l r local = match classify l, classify r with
  | USmall, (USmall | ULevel _ | UAlgebraic _) ->
    equalize_small fo r local
  | (ULevel _ | UAlgebraic _), USmall ->
    equalize_small fo l local
  | ULevel (l', _), ULevel (r', _) ->
    equalize_variables fo l' r' local
  | ULevel (l', _), UAlgebraic r | UAlgebraic r, ULevel (l', _) ->
    equalize_algebraic fo l' r local
  | UAlgebraic l', UAlgebraic r' ->
    let fo = fo && (not (all_flexible local l') && not (all_flexible local r')) in
    add_local_univ fo (l', Eq, r') local
  in
  let enforce_le fo local l r =
    let local = unify_quality CUMUL l r local in
    let l = normalize_sort local l in
    let r = normalize_sort local r in
    begin match classify (Sorts.univ_of_sort r) with
    | USmall ->
      (* Invariant: there are no universes u <= Set in the graph. Except for
          template levels, Set <= u anyways. Otherwise, for template
          levels, any constraint u <= Set is turned into u := Set. *)
      if UGraph.type_in_type local.universes then local
      else begin match classify (Sorts.univ_of_sort l) with
      | UAlgebraic ul ->
        if Universe.is_levels ul then
          let fold l' local =
            if Level.is_set l' || is_flexible local l' then
              equalize_variables false l' Level.set local
            else
              let l = Sorts.sort_of_univ @@ Universe.make l' in
              univ_inconsistency Le l r
          in
          Level.Set.fold fold (Universe.levels ul) local
        else
          (* l contains a +1 and r small so l <= r impossible *)
          univ_inconsistency Le l r
      | USmall -> local
      | ULevel (l', _) ->
        if is_flexible local l' then
          (* Unbounded universe constrained from above, we equalize it *)
          (try instantiate_variable l' Universe.type0 local
            with UGraph.OccurCheck -> assert false)
        else
          univ_inconsistency Le l r
      end
    | ULevel (_, r') | UAlgebraic r' ->
      (* We insert the constraint in the graph even if the graph
          already contains it.  Indeed, checking the existence of the
          constraint is costly when the constraint does not already
          exist directly as a single edge in the graph, but adding an
          edge in the graph which is implied by others is cheap.
          Hence, by doing this, we avoid a costly check here, and
          make further checks of this constraint easier since it will
          exist directly in the graph. *)
      match classify (Sorts.univ_of_sort l) with
      | USmall ->
        if Sorts.is_prop l then
          let minim_extra = UnivMinim.{ local.minim_extra with above_prop = Level.Set.union (Universe.levels r') local.minim_extra.above_prop } in
          { local with minim_extra }
        else
        let minim_extra = UnivMinim.{ local.minim_extra with above_zero = Level.Set.union (Universe.levels r') local.minim_extra.above_zero } in
        let local = { local with minim_extra } in
        add_local_univ fo (Universe.type0, Le, r') local
      | ULevel (_, l') | UAlgebraic l' ->
        add_local_univ fo (l', Le, r') local
    end
  in
  let unify_universes cst local =
    let cst = nf_constraint local cst in
    (* TODO univ_inconsistency should be able to handle raw
       qualities instead of having to make a dummy sort *)
    let mk q = Sorts.make q Universe.type0 in
    if UnivProblem.is_trivial cst then local
    else match cst with
    | QEq (a, b) -> unify_quality CONV (mk a) (mk b) local
    | QLeq (a, b) -> unify_quality CUMUL (mk a) (mk b) local
    | QElimTo (a, b) ->
       let local' = ElimConstraints.add (a, ElimConstraint.ElimTo, b) local.local in
       { local with local = local' }
    | ULe (l, r) -> enforce_le false local l r
    | ULub (c, l, r) ->
      if all_flexible local l || all_flexible local r then
        match c with
        | Eq -> equalize_universes false l r local
        | Le -> enforce_le false local (Sorts.sort_of_univ l) (Sorts.sort_of_univ r)
      else
      (match Universe.level l, c, Universe.level r with
      | Some l, Eq, Some r -> equalize_variables true l r local
      | _, _, _ ->
        match c with
        | Eq -> equalize_universes true l r local
        | Le -> enforce_le true local (Sorts.sort_of_univ l) (Sorts.sort_of_univ r))
    | UWeak (l, r) ->
      if weak_constraints ()
      then
        let minim_extra = UnivMinim.{ local.minim_extra with
           weak_constraints = UPairSet.add (l, r) local.minim_extra.weak_constraints } in
        { local with minim_extra }
      else local
    | UEq (l, r) ->
      let local = unify_quality CONV l r local in
      let l = normalize_sort local l in
      let r = normalize_sort local r in
      equalize_universes false (Sorts.univ_of_sort l) (Sorts.univ_of_sort r) local
  in
  let unify_universes cst local =
    try unify_universes cst local
    with
      | SortInconsistency e
        when QGraph.ignore_constraints (QState.elims local.sort_variables) -> local
      | SortInconsistency e as exn ->
        let info = Exninfo.info exn in
        Exninfo.iraise (UGraph.UniverseInconsistency e, info)
      | UGraph.UniverseInconsistency _ when UGraph.type_in_type local.universes -> local
  in
  let uctx' = UnivProblem.Set.fold unify_universes cstrs uctx in
  (* FIXME: MS: reinstant warn template on the clauses that are added *)
  (* let () = warn_template uctx' ( PConstraints.univs local.local_cst) in *)
  uctx'

let process_constraints ?src (uctx : t) cstrs =
  if UnivProblem.Set.is_empty cstrs then uctx
  else begin
    debug Pp.(fun () -> str"Calling process_universe_constraints with: " ++ UnivProblem.Set.pr cstrs);
    try let res = process_constraints ?src uctx cstrs in
      debug Pp.(fun () -> str"process_constraints terminated with: " ++ pr ~local:true res);
      res
    with Stack_overflow -> CErrors.anomaly (Pp.str "process_constraint raised a stack overflow")
    | UGraph.UniverseInconsistency incon as e ->
      debug Pp.(fun () -> str"process_constraint failed with inconsistency: "
      ++ UGraph.explain_universe_inconsistency (sort_printer uctx) incon); raise e
  end

(* FIXME: MS: enforce quality constraints as part of process_constraints *)

let add_constraints ?src uctx cstrs =
  let uctx' = process_constraints uctx cstrs in
  let sorts = uctx'.sort_variables in
  let sort_variables =
    QState.merge_constraints (merge_elim_constraints ?src uctx uctx'.local) sorts
  in
  { uctx' with
    local = ElimConstraints.union uctx.local uctx'.local;
    sort_variables;
    }

let set_above_prop q above uctx =
  (* we use add_constraints instead of directly QState.set_above_prop to get more uniform errors *)
  match above with
  | AboveProp ->
    add_constraints uctx (UnivProblem.Set.singleton (QLeq (QConstant QProp, QVar q)))
  | BelowType ->
    add_constraints uctx (UnivProblem.Set.singleton (QLeq (QVar q, QConstant QType)))

let problem_of_univ_constraints cstrs =
  UnivConstraints.fold (fun (l,d,r) acc ->
      let l = sort_of_univ l and r = sort_of_univ r in
      let cstr' = let open UnivProblem in
        match d with
        | Le -> ULe (l, r)
        | Eq -> UEq (l, r)
      in UnivProblem.Set.add cstr' acc)
    cstrs UnivProblem.Set.empty

let problem_of_elim_constraints cstrs =
  ElimConstraints.fold (fun (l, k, r) pbs ->
      let open ElimConstraint in
      match k with
      | ElimTo -> UnivProblem.Set.add (QElimTo (l, r)) pbs)
    cstrs UnivProblem.Set.empty

let add_univ_constraints uctx cstrs =
  let cstrs = problem_of_univ_constraints cstrs in
  add_constraints ~src:Static uctx cstrs

let add_poly_constraints ?src uctx (qcstrs, ucstrs) =
  let lvl_pbs = problem_of_univ_constraints ucstrs in
  let elim_pbs = problem_of_elim_constraints qcstrs in
  let uctx = add_constraints ?src uctx (UnivProblem.Set.union lvl_pbs elim_pbs) in
  let sort_variables = QState.merge_constraints (fun cst -> merge_elim_constraints ?src uctx qcstrs cst) uctx.sort_variables in
  { uctx with sort_variables }

(** Constraints already checked by the kernel, e.g. those of the universe
    context of a global declaration. They are merged in the graphs as they are
    rather than going through the unification of [process_constraints], which
    refuses to identify a rigid universe with Set whereas the kernel allows it
    (e.g. for a polymorphic section universe constrained by [u = Set]). *)
let add_trusted_poly_constraints ?src uctx (qcstrs, ucstrs) =
  let uctx = merge_constraints uctx ucstrs in
  { uctx with
    local = ElimConstraints.union uctx.local qcstrs;
    sort_variables = QState.merge_constraints (merge_elim_constraints ?src uctx qcstrs) uctx.sort_variables }

let check_elim_constraints uctx csts =
  Sorts.ElimConstraints.for_all (fun (l,k,r) ->
      let l = nf_quality uctx l in
      let r = nf_quality uctx r in
      match l,k,r with
        | _, ElimTo, _ -> Inductive.eliminates_to (QState.elims uctx.sort_variables) l r)
    csts

let check_eq_quality uctx q1 q2 =
  Sorts.Quality.equal q1 q2 || Sorts.Quality.equal (nf_quality uctx q1) (nf_quality uctx q2)

let check_constraint uctx (c:UnivProblem.t) =
  match c with
  | QEq (a,b) ->
    let a = nf_quality uctx a in
    let b = nf_quality uctx b in
    Quality.equal a b
  | QLeq (a,b) ->
    let a = nf_quality uctx a in
    let b = nf_quality uctx b in
    Quality.equal a b ||
      begin
        match a, b with
        | QConstant QProp, QConstant QType -> true
        | QConstant QProp, QVar q -> QState.is_above_prop uctx.sort_variables q
        | (QConstant _ | QVar _ | QGlobal _), _ -> false
      end
  | QElimTo (a, b) ->
    let a = nf_quality uctx a in
    let b = nf_quality uctx b in
    Inductive.eliminates_to (QState.elims uctx.sort_variables) a b
  | ULe (u,v) -> UGraph.check_leq_sort (fun q1 q2 -> check_eq_quality uctx q1 q2) uctx.universes u v
  | UEq (u,v) -> UGraph.check_eq_sort (fun q1 q2 -> check_eq_quality uctx q1 q2) uctx.universes u v
  | ULub (Eq,u,v) -> UGraph.check_eq uctx.universes u v
  | ULub (Le,u,v) -> UGraph.check_leq uctx.universes u v
  | UWeak _ -> true

let check_constraints uctx csts =
  debug Pp.(fun () -> str"Calling check_constraints with: " ++ UnivProblem.Set.pr csts);
  UnivProblem.Set.for_all (check_constraint uctx) csts

(* The universes of [diff] are made rigid, even the substituted ones: they stay variables of the
   context, with their equations *)
let constrain_variables diff (uctx : t) = set_rigidity true diff uctx

type ('a, 'b, 'c, 'd, 'e) gen_universe_decl = {
  univdecl_qualities : 'a;
  univdecl_extensible_qualities : bool;
  univdecl_elim_constraints : 'b;
  univdecl_instance : 'c; (* Declared universes *)
  univdecl_extensible_instance : bool; (* Can new universes be added *)
  univdecl_variances : 'd; (* Universe variance information *)
  univdecl_univ_constraints : 'e; (* Declared univ constraints *)
  univdecl_extensible_constraints : bool; (* Can new constraints (elim or univ) be added *) }

type pre_variances = UVars.Variance.t option list option

type universe_decl =
  (QVar.t list, Sorts.ElimConstraints.t, Level.t list, pre_variances, Univ.UnivConstraints.t) gen_universe_decl

let default_univ_decl =
  { univdecl_qualities = [];
    (* in practice non named qualities will get collapsed for toplevel definitions,
       but side effects see named qualities from the surrounding definitions
       while using default_univ_decl *)
    univdecl_extensible_qualities = true;
    univdecl_elim_constraints = ElimConstraints.empty;
    univdecl_instance = [];
    univdecl_extensible_instance = true;
    univdecl_variances = None;
    univdecl_univ_constraints = UnivConstraints.empty;
    univdecl_extensible_constraints = true }

let univ_decl_csts decl =
  PConstraints.make decl.univdecl_elim_constraints decl.univdecl_univ_constraints

let pr_error_unbound_universes quals univs names =
  let open Pp in
  let nqs = QVar.Set.cardinal quals in
  let prqvar q =
    let info = QVar.Map.find_opt q (fst (snd names)) in
    h (pr_uctx_qvar_names names q ++ (match info with
        | None | Some {uloc=None} -> mt ()
        | Some {uloc=Some loc} -> spc() ++ str"(" ++ Loc.pr loc ++ str")"))
  in
  let nus = Level.Set.cardinal univs in
  let prlev u =
    let info = Level.Map.find_opt u (snd (snd names)) in
    h (pr_uctx_level_names names u ++ (match info with
        | None | Some {uloc=None} -> mt ()
        | Some {uloc=Some loc} -> spc() ++ str"(" ++ Loc.pr loc ++ str")"))
  in
  let ppqs = if nqs > 0 then
      str (if nqs = 1 then "Quality" else "Qualities") ++ spc () ++
      prlist_with_sep spc prqvar (QVar.Set.elements quals)
    else mt()
  in
  let ppus = if nus > 0 then
      let universe_s = CString.plural nus "universe" in
      let universe_s = if nqs = 0 then CString.capitalize_ascii universe_s else universe_s in
      str universe_s ++ spc () ++
      prlist_with_sep spc prlev (Level.Set.elements univs)
    else mt()
  in
  (hv 0
     (ppqs ++
      (if nqs > 0 && nus > 0 then strbrk " and " else mt()) ++
      ppus ++
      spc () ++ str (CString.conjugate_verb_to_be (nus + nqs)) ++ str" unbound."))

exception UnboundUnivs of QVar.Set.t * Level.Set.t * univ_names

(* XXX when we have multi location errors we won't have to pick an arbitrary error *)
let error_unbound_universes qs us uctx =
  let exception Found of Loc.t in
  let loc =
    try
      Level.Set.iter (fun u ->
          match Level.Map.find_opt u (snd (snd uctx)) with
          | None -> ()
          | Some info -> match info.uloc with
            | None -> ()
            | Some loc -> raise_notrace (Found loc))
        us;
      QVar.Set.iter (fun s ->
          match QVar.Map.find_opt s (fst (snd uctx)) with
          | None -> ()
          | Some info -> match info.uloc with
            | None -> ()
            | Some loc -> raise_notrace (Found loc))
        qs;
      None
    with Found loc -> Some loc
  in
  Loc.raise ?loc (UnboundUnivs (qs,us,uctx))

let () = CErrors.register_handler (function
    | UnboundUnivs (qs,us,uctx) -> Some (pr_error_unbound_universes qs us uctx)
    | _ -> None)

let universe_context_inst decl qvars levels names =
  let leftqs = List.fold_left (fun acc l -> QSet.remove l acc) qvars decl.univdecl_qualities in
  let leftus = List.fold_left (fun acc l -> Level.Set.remove l acc) levels decl.univdecl_instance in
  let () =
    let unboundqs = if decl.univdecl_extensible_qualities then QSet.empty else leftqs in
    let unboundus = if decl.univdecl_extensible_instance then Level.Set.empty else leftus in
    if not (QSet.is_empty unboundqs && Level.Set.is_empty unboundus)
    then error_unbound_universes unboundqs unboundus names
  in
  let leftqs = UContext.sort_qualities
      (Array.map_of_list (fun q -> Quality.QVar q) (QVar.Set.elements leftqs))
  in
  let leftus = UContext.sort_levels (Array.of_list (Level.Set.elements leftus)) in
  let instq = Array.append
      (Array.map_of_list (fun q -> QVar q) decl.univdecl_qualities)
      leftqs
  in
  let instu = Array.append (Array.of_list decl.univdecl_instance) leftus in
  let inst = LevelInstance.of_array (instq,instu) in
  inst

let check_universe_context_set ~prefix levels names =
  let left =
    List.fold_left (fun left l -> Level.Set.remove l left)
      levels prefix
  in
  if not (Level.Set.is_empty left)
  then error_unbound_universes QVar.Set.empty left names

let check_univ_implication uctx cstrs cstrs' =
  let gr = uctx.initial_universes in
  let grext, _ = merge_univ_constraints uctx cstrs gr in
  let cstrs' = UnivConstraints.filter (fun c -> not (UGraph.check_constraint grext c)) cstrs' in
  if UnivConstraints.is_empty cstrs' then ()
  else CErrors.user_err
      Pp.(str "Universe constraints are not implied by the ones declared: " ++
          UnivConstraints.pr (pr_uctx_level uctx) cstrs')

let check_elim_implication uctx cstrs cstrs' =
  let g = initial_elim_graph uctx in
  let grext = merge_elim_constraints ~src:Rigid uctx cstrs g in
  let cstrs' = ElimConstraints.filter (fun c -> not (QGraph.check_constraint grext c)) cstrs' in
  if ElimConstraints.is_empty cstrs' then ()
  else CErrors.user_err
      Pp.(str "Elimination constraints are not implied by the ones declared: " ++
          ElimConstraints.pr (quality_printer uctx) cstrs')

let check_implication uctx (elim_csts,univ_csts) (elim_csts',univ_csts') =
  check_univ_implication uctx univ_csts univ_csts';
  check_elim_implication uctx elim_csts elim_csts'

let check_template_univ_decl uctx ~template_qvars decl =
  let () =
    match List.filter (fun q -> not @@ QSet.mem q template_qvars) decl.univdecl_qualities with
    | (_ :: _) as qvars ->
      CErrors.user_err
        Pp.(str "Qualities " ++ prlist_with_sep spc (pr_uctx_qvar uctx) qvars ++
            str " cannot be template.")
    | [] ->
      if not (QVar.Set.equal template_qvars (QState.undefined uctx.sort_variables))
      then CErrors.anomaly Pp.(str "Bugged template univ declaration.")
  in
  (* XXX: when the kernel takes template entries closer to the polymorphic ones,
     we should perform some additional checks here. *)
  let () = assert (Sorts.ElimConstraints.is_empty decl.univdecl_elim_constraints) in
  let levels, csts = univ_context_set uctx in
  let () =
    let prefix = decl.univdecl_instance in
    if not decl.univdecl_extensible_instance
    then check_universe_context_set ~prefix levels uctx.names
  in
  if decl.univdecl_extensible_constraints then (levels, csts)
  else begin
    check_implication uctx (univ_decl_csts decl) (uctx.local, csts);
    levels, decl.univdecl_univ_constraints
  end

let check_mono_univ_decl uctx decl =
  (* Note: if [decl] is [default_univ_decl], behave like [uctx.local] *)
  let () =
    if not (List.is_empty decl.univdecl_qualities)
    || not (QSet.is_empty (QState.undefined uctx.sort_variables))
    then CErrors.user_err Pp.(str "Monomorphic declarations may not have sort variables.")
  in
  let levels, csts as ctx = univ_context_set uctx in
  let () =
    let prefix = decl.univdecl_instance in
    if not decl.univdecl_extensible_instance
    then check_universe_context_set ~prefix levels uctx.names
  in
  if decl.univdecl_extensible_constraints then check_mono_sort_constraints uctx
  else
    let () = assert (Sorts.ElimConstraints.is_empty uctx.local) in
    let () = check_implication uctx (univ_decl_csts decl) (uctx.local, csts) in
    levels, decl.univdecl_univ_constraints

let extend_variances inst variances =
  let open UVars in
  let _, ulen = LevelInstance.length inst in
  let variances = Array.of_list variances in
  let vlen = Array.length variances in
  if Int.equal vlen ulen then variances
  else if vlen > ulen then CErrors.user_err Pp.(str"More variance annotations than bound universes")
  else Array.append variances (Array.make (ulen - vlen) None)

let force_variance ~force_in_term ?(kind=PolyFlags.Definition) fv (VarianceOccurrence.{ in_binders = (binder_mode, occs); in_term; in_type; _ } as vocc) =
  let open VariancePair in
  let bindersv = Option.map (fun var -> { var with cumul_variance = Variance.sup var.cumul_variance fv }) binder_mode in
  let in_term =
    if force_in_term then Some { cumul_variance = Invariant;
      typing_variance = if kind == PolyFlags.Assumption then fv else Option.default Variance.Irrelevant (Option.map typing_variance in_term) }
    else Option.map (fun var -> { cumul_variance = Variance.sup var.cumul_variance fv; typing_variance = fv }) in_term
  in
  { vocc with in_binders = bindersv, occs; in_term; in_type = in_type }

let computed_variances cumulative kind ivariances inst =
  let inferred_variance level =
    match Level.Map.find_opt level ivariances with
    | None -> None
    | Some o ->
      let occ = InferCumulativity.forget_infer_variance_occurrence o in
      if cumulative then Some occ
      else Some (force_variance ~force_in_term:true ~kind Invariant occ)
  in
  let arr = Array.map inferred_variance (snd (LevelInstance.to_array inst)) in
  if not cumulative && Array.for_all Option.is_empty arr then None
  else
    let arr =
      Array.map (function None -> VarianceOccurrence.default_occ | Some v -> v) arr
    in Some (UVars.Variances.make arr)

let pr_pre_variances =
  let open Pp in
  let pr = pr_opt Variance.pr in
  prlist_with_sep spc pr

let check_variances ~cumulative ~kind names ivariances inst variances =
  debug Pp.(fun () -> str"Checking variance annotation with cumulative = " ++ bool cumulative);
  debug Pp.(fun () -> str"Checking variance annotation: " ++ Option.cata pr_pre_variances (str" no annotation") variances);
  debug Pp.(fun () -> str"Inferred variances: " ++ Option.cata (InferCumulativity.pr_variances Level.raw_pr) (str" no inferred variances") ivariances);
  let variances = Option.map (extend_variances inst) variances in
  match variances with
  | None -> (match ivariances with
    | None -> if cumulative then CErrors.anomaly Pp.(str"Variance was not inferred when checking universe declaration of cumulative definition") else None
    | Some ivariances -> computed_variances cumulative kind ivariances inst)
  | Some variances ->
    if not cumulative then
      CErrors.user_err
        Pp.(strbrk "Universe variance was specified but this definition will not be cumulative.")
    else
      match ivariances with
      | None -> CErrors.anomaly Pp.(str"Variance was not inferred when checking universe declaration of cumulative definition")
      | Some ivariances ->
        let check_var level variance =
          match Univ.Level.Map.find_opt level ivariances with
          | None -> CErrors.user_err Pp.(str"Variance annotation " ++ pr_opt UVars.Variance.pr variance ++ str" for unused universe binder " ++
            (pr_uctx_level_names names level))
          | Some iv ->
            debug Pp.(fun () -> str"Checking variance annotation: " ++ pr_opt UVars.Variance.pr variance ++ str " vs inferred variances " ++
              InferCumulativity.pr_variance_occurrence iv);
            let iv = InferCumulativity.forget_infer_variance_occurrence iv in
            match variance with
            | None -> iv
            | Some variance ->
              let ivariance = UVars.VarianceOccurrence.typing_variances iv in
              (* FIXME should we force only the cumulativity variance ? *)
              if UVars.Variance.le ivariance variance then force_variance ~force_in_term:false variance iv
              else CErrors.user_err Pp.(str"Variance annotation " ++ Variance.pr variance ++ str" for universe binder " ++
                (pr_uctx_level_names names level) ++ str" is incorrect, inferred variances are " ++
                  VarianceOccurrence.pr iv ++ str" and typing variance is hence " ++ Variance.pr ivariance)
        in
        Some (UVars.Variances.make (Array.map2 check_var (snd (LevelInstance.to_array inst)) variances))

let update_variances_qvars qs variances =
  let upd vocc =
    match vocc.InferCumulativity.infer_under_impred_qvars with
    | None -> vocc
    | qvars ->
      let upd qv = Some (QState.repr qv qs) in
      { vocc with infer_under_impred_qvars = UVars.update_impred_qvars upd qvars }
  in
  Univ.Level.Map.Smart.map upd variances

let check_poly_univ_decl ~cumulative ~kind uctx decl =
  (* Note: if [decl] is [default_univ_decl], behave like [context uctx] *)
  let levels, (elim_csts, univ_csts) = context_set uctx in
  debug Pp.(fun () -> str"Checking universe declaration: cumulative = " ++ bool cumulative ++
    str", extensible instance? " ++ bool decl.univdecl_extensible_instance ++
    str", extensible constraints? " ++ bool decl.univdecl_extensible_constraints);
  let qvars = QState.undefined uctx.sort_variables in
  let inst = universe_context_inst decl qvars levels uctx.names in
  let nas = compute_instance_binders uctx inst in
  let univ_csts = if decl.univdecl_extensible_constraints then remove_redundant_constraints univ_csts
    else begin
      check_univ_implication uctx
        decl.univdecl_univ_constraints
        univ_csts;
      decl.univdecl_univ_constraints
    end
  in
  let elim_csts = if decl.univdecl_extensible_constraints then elim_csts
    else begin
      check_elim_implication uctx
        decl.univdecl_elim_constraints
        elim_csts;
      decl.univdecl_elim_constraints
    end
  in
  (* The sort variables on which the impredicativity of the occurrences depends may have been
     defined since the variances were inferred: they must not remain in the declaration *)
  let inferred = Option.map (update_variances_qvars uctx.sort_variables) uctx.variances in
  let variances = check_variances ~cumulative ~kind uctx.names inferred inst decl.univdecl_variances in
  let uctx = UContext.make nas (inst, (elim_csts,univ_csts)) in
  uctx, variances

let pr_univ_entry e =
  let open Pp in
  let pr_variances = function
    | Entries.Infer_variances -> str"Infer"
    | Check_variances v -> str"Check: " ++ UVars.Variances.pr v
  in
  match e with
  | Polymorphic_entry (uctx, variances) ->
    str"Polymorphic_entry " ++ UContext.pr Sorts.raw_printer uctx ++ str" variances: " ++
      pr_opt pr_variances variances
  | Monomorphic_entry (ctx, _) -> str"Monomorphic_entry: " ++ ContextSet.pr Level.raw_pr ctx

let check_univ_decl ~poly ~kind uctx decl =
  let (binders, _) = uctx.names in
  let entry =
    if PolyFlags.univ_poly poly then
      let uctx, variances = check_poly_univ_decl ~cumulative:(PolyFlags.cumulative poly) ~kind uctx decl in
      Polymorphic_entry (uctx, Option.map (fun v -> Entries.Check_variances v) variances), binders
    else
      if not (Option.is_empty decl.univdecl_variances) then
        CErrors.user_err
          Pp.(strbrk "Universe variance was specified but this definition will not be cumulative.")
      else uctx_monomorphic_entry uctx (check_mono_univ_decl uctx decl) binders in
  debug Pp.(fun () -> str"check_univ_decl: " ++ pr_univ_entry (fst entry));
  entry

let merge_graph_context g (us, csts) =
  let g = Level.Set.fold (fun v g -> if Level.is_set v then g else
    UGraph.add_universe v ~strict:false ~rigid:false g) us g in
  UGraph.merge_constraints csts g

let restrict_universe_context (univs, univ_csts) keep =
  debug_restrict Pp.(fun () -> str"Restricting universe context set: "  ++ Univ.ContextSet.pr Level.raw_pr (univs, univ_csts) ++
    str " to " ++ Level.Set.pr Level.raw_pr keep);
  let removed = Level.Set.diff univs keep in
  if Level.Set.is_empty removed then univs, univ_csts
  else
  let allunivs = UnivConstraints.fold (fun (u,_,v) all ->
    Level.Set.union (Level.Set.union (Universe.levels u) (Universe.levels v)) all) univ_csts univs in
  let g = UGraph.initial_universes in
  let g, _equivs = merge_graph_context g (allunivs, univ_csts) in
  let allkept = Level.Set.union (UGraph.domain UGraph.initial_universes) (Level.Set.diff allunivs removed) in
  let univ_csts = UGraph.constraints_for ~kept:allkept g in
  let univ_csts = UnivConstraints.filter (fun (l,d,r) -> not (Universe.is_type0 l && d == Le)) univ_csts in
  let uctx = (Level.Set.inter univs keep, univ_csts) in
  (* debug Pp.(fun () -> str"Extras" ++ Level.Set.pr Level.raw_pr extras); *)
  debug_restrict Pp.(fun () -> str"Restricted universe context" ++ Univ.ContextSet.pr Level.raw_pr uctx);
  uctx

let restrict_uctx uctx keep =
  debug_restrict Pp.(fun () -> str"Restricting universe context: "  ++ pr ~local:true uctx ++
    str " to " ++ Level.Set.pr Level.raw_pr keep);
  let removed = Level.Set.diff (UGraph.local_levels uctx.universes) keep in
  if Level.Set.is_empty removed then uctx
  else
    let universes = UGraph.remove removed uctx.universes in
    let uctx' = { uctx with
      variances = Option.map (fun v -> Level.Set.fold Level.Map.remove removed v) uctx.variances;
      (* Normalized first, so that the weak constraints on aliases of removed universes
         are removed, and those on removed aliases of kept universes are kept *)
      minim_extra = UnivMinim.remove_from_extra removed (UnivMinim.nf_extra (nf_universe uctx) uctx.minim_extra);
      universes } in
    debug_restrict Pp.(fun () -> str"Restricted universe context" ++ pr ~local:true uctx');
    uctx'

let restrict uctx vars =
  let vars =
    Id.Map.fold (fun id l vars -> Level.Set.add l vars) (snd (fst uctx.names)) vars
  in
  restrict_uctx uctx vars

let restrict_even_binders uctx vars = restrict_uctx uctx vars

let restrict_univ_constraints uctx csts =
  let levels = UGraph.variables ~local:true ~with_subst:false uctx.universes in
  merge_context_universes { uctx with universes = uctx.initial_universes } ~strict:false (levels, csts)

let restrict_elim_constraints ?src uctx csts =
  let elim_csts = uctx.local in
  let g = initial_elim_graph uctx in
  (* XXX we are wreaking havoc with elimination constraints *)
  let sort_variables = QState.set_elims g uctx.sort_variables in
  let sort_variables = QState.merge_constraints (fun cst -> merge_elim_constraints ?src uctx elim_csts cst) sort_variables in
  { uctx with local = csts; sort_variables }

type rigid =
  | UnivRigid
  | UnivFlexible

let univ_rigid = UnivRigid
let univ_flexible = UnivFlexible

(** ~sideff indicates that it is ok to redeclare a universe.
    Also merges the universe context in the local constraint structures
    and not only in the graph. *)
let merge_universe_context_set ?loc ~sideff rigid uctx uctx' =
  if Univ.ContextSet.is_empty uctx' then uctx
  else
    let () = debug Pp.(fun () -> str"merge (sideff: " ++ bool sideff ++ str"):  " ++ Univ.ContextSet.pr (pr_uctx_level uctx) uctx' ++
      str " in " ++ fnl () ++ pr ~local:true uctx) in
    let levels = Univ.ContextSet.levels uctx' in
    let declare g =
      Level.Set.fold (fun u g ->
          try UGraph.add_universe ~strict:false ~rigid:(rigid == UnivRigid) u g
          with UGraph.AlreadyDeclared when sideff -> g)
        levels g
    in
    let names =
      let fold u accu =
        let update = function
          | None -> Some { uname = None; uloc = loc }
          | Some info -> match info.uloc with
            | None -> Some { info with uloc = loc }
            | Some _ -> Some info
        in
        Level.Map.update u update accu
      in
      (fst uctx.names, (fst (snd uctx.names), Level.Set.fold fold levels (snd (snd uctx.names))))
    in
    let initial_universes = uctx.initial_universes in
    (* The flexible levels are declared non-rigid by [declare] *)
    let () = assert (rigid == UnivRigid || not sideff) in
    (* With [sideff], the universes may have been demoted, i.e. made global (see
       [demote_global_univs]): they are local again, as the side effect is inlined *)
    let relocalize g =
      if not sideff then g
      else Level.Set.fold (fun u g -> UGraph.set_rigid true u (UGraph.set_locality UGraph.Local u g)) levels g
    in
    let initial = relocalize (declare initial_universes) in
    let universes = relocalize (declare uctx.universes) in
    let variances =
      match uctx.variances with
      | None -> None
      | Some variances ->
        let fold u variances =
          Level.Map.add u InferCumulativity.default_occ variances
        in
        Some (Level.Set.fold fold levels variances)
    in
    let cstrs' = Univ.ContextSet.constraints uctx' in
    (* With [sideff], the constraints of the context, of the inlined side effects, were demoted
       with them, i.e. made global (see [demote_global_univs]), even in the initial graph.
       They are local again, to be declared with the current proof. *)
    let supply = UnivGen.Supply.add_levels levels uctx.supply in
    let uctx = { uctx with names; universes; variances; initial_universes = initial; supply } in
    let uctx = merge_constraints uctx cstrs'
      (* with Loop_checking.Undeclared u ->
        CErrors.user_err Pp.(str"Undeclared universe " ++ Level.raw_pr u ++ str" during UState.merge" ++
          bool (UGraph.is_declared uctx.universes u)) in *)
    in
    let uctx = if sideff then { uctx with universes = UGraph.localize cstrs' uctx.universes } else uctx in
    let () = debug Pp.(fun () -> str"merge = " ++ pr ~local:true uctx) in
    uctx

let merge_sort_variables ?loc ?(sort_rigid=false) ?src ~sideff uctx (qvars, csts) =
  let sort_variables =
    QVar.Set.fold (fun qv qstate -> QState.add ~check_fresh:(not sideff) ~rigid:sort_rigid qv qstate)
      qvars
      uctx.sort_variables
  in
  let names =
    let fold u accu =
      let update = function
        | None -> Some { uname = None; uloc = loc }
        | Some info -> match info.uloc with
          | None -> Some { info with uloc = loc }
          | Some _ -> Some info
      in
      QVar.Map.update u update accu
    in
    let qrev = QVar.Set.fold fold qvars (fst (snd uctx.names)) in
    (fst uctx.names, (qrev, snd (snd uctx.names)))
  in
  let sort_variables = QState.merge_constraints (merge_elim_constraints ?src uctx csts) sort_variables in
  let local = Sorts.ElimConstraints.union uctx.local csts in
  let supply = UnivGen.Supply.add_qvars qvars uctx.supply in
  { uctx with local; sort_variables; names; supply }

let merge_sort_context_set ?loc ?sort_rigid ?src ~sideff rigid uctx ((qvars, levels), (qcst, ucst) as ctx) =
  if UnivGen.is_empty_sort_context ctx then uctx else
  let uctx = merge_sort_variables ?loc ?sort_rigid ?src ~sideff uctx (qvars, qcst) in
  merge_universe_context_set ?loc ~sideff rigid uctx (levels, ucst)

let demote_global_univs (lvl_set, univ_csts) uctx =
  debug Pp.(fun () -> str"demote_global_univs:" ++ Univ.ContextSet.pr Level.raw_pr (lvl_set, univ_csts) ++ fnl () ++ str"From: " ++ pr ~local:false uctx);
  let update_ugraph g =
    let g = Level.Set.fold (fun u g ->
        try UGraph.add_universe u ~strict:true ~rigid:true g
        with UGraph.AlreadyDeclared -> g)
        lvl_set
        g
    in
    (* The demoted universes are global, hence not flexible, and so are their constraints: they
       are no longer part of the local context *)
    let g = Level.Set.fold (fun u g -> UGraph.set_rigid true u (UGraph.set_locality UGraph.Global u g)) lvl_set g in
    UGraph.merge_global_constraints univ_csts g
  in
  let initial_universes, _equivs = update_ugraph uctx.initial_universes in
  let universes, _equivs' = update_ugraph uctx.universes in
  { uctx with universes; initial_universes }

let merge_subst uctx subst =
  let universes, equivs = push_subst subst uctx.universes in
  let variances = update_univ_subst universes uctx.variances equivs in
  { uctx with universes; variances }

(* Check bug_4363 bug_6323 bug_3539 and success/rewrite lemma l1
   for quick feedback when changing this code *)
let emit_side_effects eff u =
  let uctx = Safe_typing.universes_of_private eff in
  demote_global_univs uctx u

let merge_seff (uctx : t) (uctx' : t) =
  debug Pp.(fun () -> str"merge_seff: " ++ pr ~local:true uctx' ++ str " in " ++ pr ~local:true uctx);
  let (levels, constraints, subst) = UGraph.constraints_of_universes ~only_local:true uctx'.universes in
  (* Declare all levels: we are going to [set] the defined ones *)
  debug Pp.(fun () -> str"merge_seff constraints: " ++ UnivConstraints.pr Level.raw_pr constraints);
  let levels = Level.Set.union levels (Level.Map.domain subst) in
  let declare g =
    Level.Set.fold (fun u g ->
        try UGraph.add_universe ~strict:false ~rigid:(is_rigid_level uctx' u) u g
        with UGraph.AlreadyDeclared -> g)
      levels g
  in
  let initial_universes = declare uctx.initial_universes in
  let universes = declare uctx.universes in
  (* A universe of both states is rigid when it is rigid in one of them: a rigid universe is
     never made flexible *)
  let uctx = set_rigidity true (rigid_variables uctx')
      { uctx with universes; initial_universes; supply = UnivGen.Supply.union uctx.supply uctx'.supply } in
  let uctx = merge_subst uctx subst in
  let uctx = merge_constraints uctx constraints in
  debug Pp.(fun () -> str"Merge result: " ++ pr ~local:true uctx);
  uctx

(* The [demoted] universes, of the side effects (see [demote_global_univs]), are global in the
   graphs of [uctx], but they are not in [univs] *)
let update_sigma_univs ?(demoted = Univ.ContextSet.empty) uctx univs =
  let eunivs =
    { uctx with
      initial_universes = UGraph.set_local univs;
      universes = UGraph.set_local univs }
  in
  let eunivs = if Univ.ContextSet.is_empty demoted then eunivs else demote_global_univs demoted eunivs in
  merge_seff eunivs uctx

let add_qnames ?loc s l ((qnames,unames), (qnames_rev,unames_rev)) =
  if Id.Map.mem s qnames
  then user_err ?loc
      Pp.(str "Quality " ++ Id.print s ++ str" already bound.");
  ((Id.Map.add s l qnames, unames),
   (QVar.Map.add l { uname = Some s; uloc = loc } qnames_rev, unames_rev))

let add_names ?loc s l ((qnames,unames), (qnames_rev,unames_rev)) =
  if UNameMap.mem s unames
  then user_err ?loc
      Pp.(str "Universe " ++ Id.print s ++ str" already bound.");
  ((qnames,UNameMap.add s l unames),
   (qnames_rev, Level.Map.add l { uname = Some s; uloc = loc } unames_rev))

let add_qloc l loc (names, (qnames_rev,unames_rev) as orig) =
  match loc with
  | None -> orig
  | Some _ -> (names, (QVar.Map.add l { uname = None; uloc = loc } qnames_rev, unames_rev))

let add_loc l loc (names, (qnames_rev,unames_rev) as orig) =
  match loc with
  | None -> orig
  | Some _ -> (names, (qnames_rev, Level.Map.add l { uname = None; uloc = loc } unames_rev))

let add_quality_variable ?loc ?(check_fresh=true) ~name ~rigid uctx q =
  let sort_variables = QState.add ~check_fresh ~rigid q uctx.sort_variables in
  let names = match name with
    | Some n -> add_qnames ?loc n q uctx.names
    | None -> add_qloc q loc uctx.names
  in
  let supply = UnivGen.Supply.add_qvars (QVar.Set.singleton q) uctx.supply in
  { uctx with sort_variables; names; supply }

let add_universe ?loc name ~strict ~rigid uctx u =
  let initial_universes = UGraph.add_universe ~strict ~rigid u uctx.initial_universes in
  let universes = UGraph.add_universe ~strict ~rigid u uctx.universes in
  let variances = Option.map (Level.Map.add u InferCumulativity.default_occ) uctx.variances in
  let names =
    match name with
    | Some n -> add_names ?loc n u uctx.names
    | None -> add_loc u loc uctx.names
  in
  let supply = UnivGen.Supply.add_levels (Level.Set.singleton u) uctx.supply in
  { uctx with names; initial_universes; universes; variances; supply }

let with_supply uctx f =
  let supply, x = f uctx.supply in
  { uctx with supply }, x

let supply_namespace uctx = UnivGen.Supply.namespace uctx.supply

let set_supply_namespace ns uctx =
  { uctx with supply = UnivGen.Supply.set_namespace ns uctx.supply }

let with_fresh_context rigid uctx f =
  let uctx, (x, ctx) = with_supply uctx f in
  merge_sort_context_set ~sideff:false rigid ~src:Internal uctx ctx, x

let fresh_instance rigid uctx auctx =
  with_fresh_context rigid uctx (fun s -> UnivGen.fresh_instance s auctx)

let new_quality_variable ?loc ?(sort_rigid = false) ?name uctx =
  let uctx, q = with_supply uctx UnivGen.Supply.fresh_qvar in
  (* don't need to check_fresh as it's guaranteed new *)
  add_quality_variable ?loc ~name ~rigid:(sort_rigid || Option.has_some name) uctx q, q

let new_univ_level_variable ?loc ?(strict=false) rigid name uctx =
  let uctx, u = with_supply uctx UnivGen.Supply.fresh_level in
  let uctx = add_universe ?loc name ~strict ~rigid:(rigid == UnivRigid) uctx u in
  uctx, u

let add_forgotten_univ uctx u = add_universe None ~strict:true ~rigid:true uctx u

(* The local levels in the domain of [subst] become levels defined to their image: the graph
   keeps the definition, and they are no longer local variables (see [merge_subst]) *)
let define_levels subst uctx =
  if Level.Map.is_empty subst then uctx
  else
    let declare l _ uctx =
      if UGraph.is_declared uctx.universes l then uctx
      else add_universe None ~strict:false ~rigid:false uctx l
    in
    let uctx = Level.Map.fold declare subst uctx in
    merge_subst uctx (Level.Map.map (fun u -> (UGraph.Local, u)) subst)

let demote_global_univ_entry entry uctx = match entry with
| Monomorphic_entry (ucst, subst) ->
  let uctx = demote_global_univs ucst uctx in
  (* the local unification levels are now defined to their global counterparts *)
  let locals = UGraph.local_levels uctx.universes in
  let local_subst = Level.Map.filter (fun l _ -> Level.Set.mem l locals) subst in
  define_levels local_subst uctx
| Polymorphic_entry _ -> uctx

let globalize_levels ls uctx =
  let defined = subst uctx in
  let locals = UGraph.local_levels uctx.universes in
  let globalize l subst =
    if Level.is_unif l && Level.Set.mem l locals && not (Level.Map.mem l defined)
    then Level.Map.add l (Level.make (UnivGen.new_univ_global ())) subst
    else subst
  in
  let subst = Level.Set.fold globalize ls Level.Map.empty in
  let uctx = Level.Map.fold (fun _ g uctx -> add_universe None ~strict:false ~rigid:true uctx g) subst uctx in
  let subst = Level.Map.map Universe.make subst in
  define_levels subst uctx, subst

let from_env env =
  let universes = UGraph.set_local (Environ.universes env) in
  { empty with
    universes;
    initial_universes = universes;
    sort_variables = QState.of_elims (Environ.qualities env);
  }

let warn_unsat_constraints = CWarnings.create ~name:"print-unsatisfiable-ref"
    Pp.(fun (ustate,e) ->
        str "This reference relies on unsatisfiable constraints:" ++ spc() ++
        hov 2 (UGraph.explain_universe_inconsistency (sort_printer ustate) e))

let from_auctx ?(of_template=false) env auctx =
  let ustate = from_env env in
  let names = AbstractContext.names auctx in
  let name_to_option = function Name id -> Some id | Anonymous -> None in
  (* Inlined call to [AbstractContext.repr] to know what qvars, levels and constraints to add *)
  let add_qvar i ustate name =
    let q = QVar.make_var i in
    let ustate = add_quality_variable ~rigid:(not of_template) ~name:(name_to_option name) ustate q in
    if not of_template then ustate
    else set_above_prop q BelowType ustate
  in
  let ustate = Array.fold_left_i add_qvar ustate names.quals in
  let ustate = Array.fold_left_i (fun i ustate name -> add_universe (name_to_option name) ~strict:false ~rigid:true ustate (Level.var i)) ustate names.univs in
  let ustate = try add_trusted_poly_constraints ustate (AbstractContext.constraints auctx)
    with UGraph.UniverseInconsistency e ->
      warn_unsat_constraints (ustate,e);
      ustate
  in
  ustate

let normalize_quality_variables uctx =
  let elim_cstrs = uctx.local in
  let elim_cstrs = QState.normalize_elim_constraints uctx.sort_variables elim_cstrs in
  { uctx with local = elim_cstrs }

let normalize_variables uctx =
  normalize_quality_variables uctx

let fix_undefined_variables ?vars uctx =
  let vars = match vars with
    | None -> flexible_variables uctx
    | Some vars -> Level.Set.inter vars (flexible_variables uctx)
  in
  set_rigidity true vars uctx

let disable_universe_extension uctx ~with_cstrs =
  { uctx with fixed_rigid_universes = true; fixed_rigid_constraints = with_cstrs }

let collapse_sort_variables ?except ~only_above_prop uctx =
  let sorts = QState.collapse ?except ~only_above_prop uctx.sort_variables in
  normalize_quality_variables { uctx with sort_variables = sorts }

let get_variances uctx = uctx.variances
let set_variances uctx variances = { uctx with variances = Some variances }
let reset_variances uctx = { uctx with variances = None }

let warn_no_variances =
  CWarnings.create ~name:"minimization-without-variances" ~category:CWarnings.CoreCategories.universes ~default:CWarnings.Enabled
    Pp.(fun () -> str"Calling minimization without variance information is a noop, see dev/doc/universes.md for an explanation.")

let minimize
  ~partial ?(solve_term=false) ?minimize_internal ?transparent_body ?type_only
  ?(keep=Level.Set.empty) uctx =
  let open UnivMinim in
  match uctx.variances with
  | None -> warn_no_variances (); uctx
  | Some variances ->
    let variances = update_variances_qvars uctx.sort_variables variances in
    let flexible_variables = flexible_variables uctx in
    (* The universes to keep are rigid during the minimization, so that no substitution sets
       them, even through an equivalence, then flexible again *)
    let keep = Level.Set.inter keep flexible_variables in
    let flexible_variables = Level.Set.diff flexible_variables keep in
    let graph = Level.Set.fold (UGraph.set_rigid true) keep uctx.universes in
    let flexible_variables', variances, universes =
      (* Not before all the information is there: the flexibles of a closed declaration whose
         obligations are still evars would be solved with their bounds, e.g. set to [Set] *)
      normalize_context_set ~solve_flexibles:(uctx.fixed_rigid_universes && not partial)
        ~solve_term ?minimize_internal
        ~variances ~partial ?transparent_body ?type_only graph
        ~flexible_variables
        ~binders:(fst uctx.names) uctx.minim_extra
    in
    let universes = Level.Set.fold (UGraph.set_rigid false) keep universes in
    (* Minimization only removes the flexible variables it substitutes; the others which it
       would no longer consider flexible are fixed. Not with partial information: a later
       minimization, with the complete information, must be able to set them as if this one
       had not happened, e.g. the final one of a [Program] declaration, whose obligations were
       still evars here, and whose result must be the one it would have with the obligations
       expanded. For the same reason, the extra information (weak constraints, universes
       only bounding parameters, ...) is kept for it. *)
    let fixed =
      if partial then Level.Set.empty
      else Level.Set.filter (UGraph.is_flexible universes)
          (Level.Set.diff flexible_variables flexible_variables') in
    let universes = Level.Set.fold (UGraph.set_rigid true) fixed universes in
    let initial_universes = Level.Set.fold (UGraph.set_rigid true) fixed uctx.initial_universes in
    let uctx' =
      { names = uctx.names;
        local = uctx.local;
        fixed_rigid_universes = uctx.fixed_rigid_universes;
        fixed_rigid_constraints = uctx.fixed_rigid_constraints;
        sort_variables = uctx.sort_variables;
        universes;
        initial_universes;
        variances = Some variances;
        minim_extra = UnivMinim.empty_extra; (* weak constraints are consumed *)
        supply = uctx.supply; }
    in
    if partial then { uctx' with minim_extra = UnivMinim.nf_extra (nf_universe uctx') uctx.minim_extra }
    else uctx'

let universe_context_inst_decl decl qvars levels names =
  let leftqs = List.fold_left (fun acc l -> QSet.remove l acc) qvars decl.univdecl_qualities in
  let leftus = List.fold_left (fun acc l -> Level.Set.remove l acc) levels decl.univdecl_instance in
  let () =
    let unboundqs = if decl.univdecl_extensible_qualities then QSet.empty else leftqs in
    let unboundus = if decl.univdecl_extensible_instance then Level.Set.empty else leftus in
    if not (QSet.is_empty unboundqs && Level.Set.is_empty unboundus)
    then error_unbound_universes unboundqs unboundus names
  in
  let instq = Array.map_of_list (fun q -> QVar q) (decl.univdecl_qualities @ QSet.elements leftqs) in
  let instu = Array.of_list (decl.univdecl_instance @ Level.Set.elements leftus) in
  let inst = LevelInstance.of_array (instq,instu) in
  inst

let check_univ_decl_rev uctx decl =
  let levels, (elim_csts, univ_csts as csts) = context_set uctx in
  let qvars = QState.undefined uctx.sort_variables in
  let inst = universe_context_inst_decl decl qvars levels uctx.names in
  let nas = compute_instance_binders uctx inst in
  let () = check_implication uctx csts (univ_decl_csts decl)
  in
  let uctx = fix_undefined_variables uctx in
  let uctx, univ_csts =
    if decl.univdecl_extensible_constraints
    then uctx, univ_csts
    else restrict_univ_constraints uctx decl.univdecl_univ_constraints,
         univ_csts
  in
  let uctx, elim_csts =
    if decl.univdecl_extensible_constraints
    then uctx, elim_csts
    else restrict_elim_constraints ~src:Rigid uctx decl.univdecl_elim_constraints,
         elim_csts
  in
  let uctx' = UContext.make nas (inst, (elim_csts,univ_csts)) in
  uctx, uctx'

let check_uctx_impl ~fail uctx uctx' =
  let local = context_set uctx in
  let levels, (elim_csts,univ_csts) = context_set uctx' in
  let qvars_diff =
    QVar.Set.diff
      (QState.undefined uctx'.sort_variables)
      (QState.undefined uctx.sort_variables)
  in
  let levels_diff = Level.Set.diff levels (fst local) in
  let () = if not @@ (QVar.Set.is_empty qvars_diff && Level.Set.is_empty levels_diff) then
    error_unbound_universes qvars_diff levels_diff uctx'.names
  in
  let () =
    let grext = ugraph uctx in
    let cstrs' = UnivConstraints.filter (fun c -> not (UGraph.check_constraint grext c)) univ_csts in
    if UnivConstraints.is_empty cstrs' then ()
    else fail (UnivConstraints.pr (pr_uctx_level uctx) cstrs')
  in
  let () =
    let grext = elim_graph uctx in
    let cstrs' = ElimConstraints.filter (fun c -> not (QGraph.check_constraint grext c)) elim_csts in
    if ElimConstraints.is_empty cstrs' then ()
    else fail (ElimConstraints.pr (quality_printer uctx) cstrs')
  in
  ()


let disable_minim, _ = CDebug.create_full ~name:"minimization" ()

let minimize ~partial ?(solve_term=false) ?minimize_internal ?transparent_body ?type_only ?keep
    uctx =
  if CDebug.get_flag disable_minim then uctx
  else minimize ~partial ~solve_term ?minimize_internal ?transparent_body ?type_only ?keep uctx

module Internal =
struct

let reboot ~subst:entry_subst env uctx =
  debug Pp.(fun () -> str"rebooting");
  let uctx_global = from_env env in
  (* The unification levels of [uctx] in [subst] have been declared as global levels:
     they remain valid for the terms still mentioning them, as levels defined to their
     global levels *)
  let locals = UGraph.local_levels uctx.universes in
  let local_subst = Level.Map.filter (fun l _ -> Level.Set.mem l locals) entry_subst in
  (* The unification levels already defined to global universes, e.g. by a previous reboot,
     remain so *)
  let is_global u =
    Level.Set.for_all (fun l -> UGraph.is_declared uctx_global.universes l) (Universe.levels u)
  in
  let defined = Level.Map.filter_map (fun l (_, u) ->
      if Level.is_unif l && is_global u then Some u else None)
      (subst uctx)
  in
  let local_subst = Level.Map.union (fun _ u _ -> Some u) local_subst defined in
  let uctx' = { uctx_global with sort_variables = uctx.sort_variables; supply = uctx.supply } in
  define_levels local_subst uctx'

end
