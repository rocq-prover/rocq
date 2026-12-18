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

module PContextSet = struct
  open PConstraints
  type t = Level.Set.t constrained

  let empty = (Level.Set.empty, empty)
  let is_empty (univs, cst) = Level.Set.is_empty univs && is_empty cst

  let union (univs, cst as x) (univs', cst' as y) =
    if x == y then x
    else Level.Set.union univs univs', union cst cst'

  let add_level u (univs, cst) =
    Level.Set.add u univs, cst

  let pr printer (univs, cst) =
    UnivGen.pr_sort_context printer ((Sorts.QVar.Set.empty, univs), cst)

  let univ_context_set (uvars, (_, uctx)) = (uvars, uctx)
  let univ_constraints (_, (_,csts)) = csts
  let levels (univs, _cst) = univs

end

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
    let _, us = UVars.Instance.levels template.template_defaults in
    Lib.add_leaf (template_default_univs_obj us)

let template_default_univs () =
  let open Summary.Ref in
  !template_default_univs

module UnivFlex = UnivFlex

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
  val add : check_fresh:bool -> rigid:bool -> elt -> t -> t
  val repr : elt -> t -> Quality.t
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

let rec repr q m = match QMap.find q m.qmap with
| Canonical _ -> QVar q
| Equiv (QVar q) -> repr q m
| Equiv (QConstant _ | QGlobal _ as q) -> q
| exception Not_found -> QVar q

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

let pr prqvar local_name { qmap; elims } =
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
  hov 0 (prlist_with_sep fnl prqvar_full (QMap.bindings qmap) ++
    str " |=" ++ brk (1, 2) ++ hov 0 (QGraph.pr_qualities prqvar elims))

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

(* 2nd part used to check consistency on the fly. *)
type t =
 { names : univ_names; (** Printing/location information *)
   local : PContextSet.t; (** The local graph of universes (variables and constraints) *)
   univ_variables : UnivFlex.t;
   (** The local universes that are unification variables *)
   sort_variables : QState.t;
   (** Local quality variables. *)
   universes : UGraph.t; (** The current graph extended with the local constraints *)
   initial_universes : UGraph.t; (** The graph at the creation of the evar_map + local universes
                                     (but not local constraints) *)
   minim_extra : UnivMinim.extra;
   variances : InferCumulativity.variances option;
   (** The variances of the universes, as registered by the inference *)
   supply : UnivGen.Supply.t;
   (** Fresh w.r.t. the unification levels and sort variables of the state *)
 }

let empty =
  { names = UnivNames.empty_binders, (QMap.empty, Level.Map.empty);
    local = PContextSet.empty;
    univ_variables = UnivFlex.empty;
    sort_variables = QState.empty;
    universes = UGraph.initial_universes;
    initial_universes = UGraph.initial_universes;
    minim_extra = UnivMinim.empty_extra;
    variances = None;
    supply = UnivGen.Supply.empty; }

let is_empty uctx =
  PContextSet.is_empty uctx.local &&
  UnivFlex.is_empty uctx.univ_variables &&
  Option.is_empty uctx.variances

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

let merge ~into:uctx uctx' =
  if uctx == uctx' then uctx
  else if is_empty uctx' then uctx
  else
    let local = PContextSet.union uctx.local uctx'.local in
    let names = names_union uctx.names uctx'.names in
    let newus = Level.Set.diff (PContextSet.levels uctx'.local)
                               (PContextSet.levels uctx.local) in
    let newus = Level.Set.diff newus (UnivFlex.domain uctx.univ_variables) in
    let extra = UnivMinim.extra_union uctx.minim_extra uctx'.minim_extra in
    let variances = Option.union InferCumulativity.union_variances uctx.variances uctx'.variances in
    let declarenew g =
      Level.Set.fold (fun u g -> UGraph.add_universe u ~strict:false g) newus g
    in
    let fail_union s q1 q2 =
      if QGraph.ignore_constraints (QState.elims uctx.sort_variables) then s else
      CErrors.user_err
        Pp.(str "Could not merge universe contexts: could not unify" ++ spc() ++
           Quality.raw_pr q1 ++ strbrk " and " ++ Quality.raw_pr q2 ++ str ".")
    in
      { names;
        local = local;
        univ_variables =
          UnivFlex.biased_union uctx.univ_variables uctx'.univ_variables;
        (* FIXME: merge constraints from contextset *)
        sort_variables = QState.merge ~fail:fail_union ~into:uctx.sort_variables uctx'.sort_variables;
        initial_universes = declarenew uctx.initial_universes;
        universes =
          (if local == uctx.local then uctx.universes
           else
             let cstrsr = PContextSet.univ_constraints uctx'.local in
             merge_univ_constraints uctx cstrsr (declarenew uctx.universes));
        minim_extra = extra;
        variances;
        supply = UnivGen.Supply.union uctx.supply uctx'.supply;
      }

let union uctx uctx' = merge ~into:uctx uctx'

let context_set uctx = uctx.local

let universe_context_set uctx =
  let us, (_, ucst) = uctx.local in
  us, ucst

let sort_context_set uctx =
  let us, csts = uctx.local in
  (QState.undefined uctx.sort_variables, us), csts

let constraints uctx = snd uctx.local

let compute_instance_binders uctx inst =
  let (qrev, urev) = snd uctx.names in
  let qinst, uinst = Instance.to_array inst in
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

let context uctx =
  let qvars = QState.undefined uctx.sort_variables in
  let (uvars, (qcst, ucst)) = uctx.local in
  UContext.of_context_set (compute_instance_binders uctx) ((qvars, qcst), (uvars, ucst))

type named_universes_entry = universes_entry * UnivNames.universe_binders

let check_mono_sort_constraints uctx =
  let (uvar, (qcst, ucst)) = uctx.local in
  (* This looks very stringent but it passes nonetheless all the tests? *)
  let () = assert (Sorts.ElimConstraints.is_empty qcst) in
  (uvar, ucst)

let globalized_entry ~subst ctx (qs, us) =
  let ctx, subst = UnivGen.globalize_context_set ~subst ctx in
  Monomorphic_entry (ctx, subst), (qs, Id.Map.map (subst_univs_level_level subst) us)

let monomorphic_entry ctx binders = globalized_entry ~subst:Level.Map.empty ctx binders

(* The levels of [uctx] defined to global levels, e.g. the global levels that replaced
   them in a previous declaration, are replaced by these levels, already declared *)
let uctx_monomorphic_entry uctx (ls, csts) binders =
  let subst = UnivFlex.global_definitions uctx.univ_variables in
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

type universe_opt_subst = UnivFlex.t

let subst uctx = uctx.univ_variables
let ugraph uctx = uctx.universes

let elim_graph uctx = QState.elims uctx.sort_variables
let initial_elim_graph uctx = QState.initial_elims uctx.sort_variables

let is_above_prop uctx qv = QState.is_above_prop uctx.sort_variables qv

let is_algebraic l uctx = UnivFlex.is_algebraic l uctx.univ_variables

(** Deprecated *)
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

let instantiate_variable l (b : Universe.t) v =
  v := UnivFlex.define l b !v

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
  UnivSubst.(subst_univs_universe (UnivFlex.normalize_univ_variable uctx.univ_variables)) u

let nf_level uctx u =
  UnivSubst.(level_subst_of (UnivFlex.normalize_univ_variable uctx.univ_variables)) u

let nf_instance uctx u = Instance.subst_fn (nf_qvar uctx, nf_level uctx) u

let nf_quality uctx q = Quality.subst (nf_qvar uctx) q

let nf_sort uctx s =
  let normalize u = nf_universe uctx u in
  let qnormalize q = QState.repr q uctx.sort_variables in
  Sorts.subst_fn (qnormalize, normalize) s

let nf_relevance uctx r = match r with
| Relevant | Irrelevant -> r
| RelevanceVar q ->
  match nf_qvar uctx q with
  | QConstant QSProp -> Sorts.Irrelevant
  | QConstant QProp | QConstant QType | QGlobal _ -> Sorts.Relevant
  | QVar q' ->
    (* XXX currently not used in nf_evars_and_universes_opt_subst
       does it matter? *)
    if QState.is_above_prop uctx.sort_variables q' then Relevant
    else if QVar.equal q q' then r
    else Sorts.RelevanceVar q'

let nf_universes uctx c =
  let lsubst = uctx.univ_variables in
  let nf_univ u = UnivFlex.normalize_univ_variable lsubst u in
  let rec self () c = match Constr.kind c with
  | Evar (evk, args) ->
    let args' = SList.Smart.map (self ()) args in
    if args == args' then c else Constr.mkEvar (evk, args')
  | _ -> UnivSubst.map_universes_opt_subst_with_binders ignore self (nf_relevance uctx) (nf_qvar uctx) nf_univ () c
  in
  self ()  c

type sort_classification =
| USmall
| ULevel of Level.t (* Var or Global *)
| UMax of Universe.t * Level.Set.t (* Max of Set, Var, Global without increments *)
| UAlgebraic of Universe.t (* Arbitrary algebraic expression *)

let classify u =
  if Universe.is_type0 u then USmall
  else if Universe.is_levels u then match Universe.level u with
  | None -> UMax (u, Universe.levels u)
  | Some u -> ULevel u
  else UAlgebraic u

type local = {
  local_cst : PConstraints.t;
  local_above_prop : Level.Set.t;
  local_weak : UPairSet.t;
  local_sorts : QState.t;
}

let add_univ_local cst local =
  { local with local_cst = PConstraints.add_univ cst local.local_cst }

(* Constraint with algebraic on the left and a single level on the right *)
let enforce_leq_up u v local =
  let elim_csts = PConstraints.qualities local.local_cst in
  let univ_csts = UnivSubst.enforce_leq u (Universe.make v) @@
                    PConstraints.univs local.local_cst in
  { local with local_cst = PConstraints.make elim_csts univ_csts }

let get_constraint = function
| Conversion.CONV -> UnivConstraint.Eq
| Conversion.CUMUL -> UnivConstraint.Le

let warn_template =
  CWarnings.create_warning ~from:[CWarnings.CoreCategories.fragile] ~default:Disabled ~name:"bad-template-constraint" ()

let do_warn_template = CWarnings.create_in warn_template
    Pp.(fun (uctx,csts) ->
        str "Adding constraints involving global template universes:" ++ spc() ++
        UnivConstraints.pr (pr_uctx_level uctx) csts )

let warn_template uctx csts =
  match CWarnings.warning_status warn_template with
  | Disabled -> ()
  | Enabled | AsError ->
  let is_template u = Level.Set.mem u (template_default_univs()) in
  let csts = UnivConstraints.filter (fun (u,_,v as cst) ->
      not (Level.is_set u) && not (Level.is_set v) &&
      (is_template u || is_template v) &&
      not (UGraph.check_constraint uctx.universes cst)) csts in
  if not @@ UnivConstraints.is_empty csts then
    do_warn_template (uctx,csts)

let unify_quality c s1 s2 l =
  let fail () =
    if QGraph.ignore_constraints (QState.elims l.local_sorts) then l.local_sorts else
    sort_inconsistency (get_constraint c) s1 s2
  in
  { l with
    local_sorts = QState.unify_quality ~fail
        c (Sorts.quality s1) (Sorts.quality s2) l.local_sorts;
  }

let process_constraints uctx cstrs =
  let open UnivSubst in
  let open UnivProblem in
  let univs = uctx.universes in
  let vars = ref uctx.univ_variables in
  let normalize u = UnivFlex.normalize_univ_variable !vars u in
  let qnormalize sorts q = QState.repr q sorts in
  let normalize_sort sorts s =
    Sorts.subst_fn ((qnormalize sorts), subst_univs_universe normalize) s
  in
  let nf_constraint sorts = function
    | QElimTo (a, b) -> QElimTo (Quality.subst (qnormalize sorts) a, Quality.subst (qnormalize sorts) b)
    | QLeq (a, b) -> QLeq (Quality.subst (qnormalize sorts) a, Quality.subst (qnormalize sorts) b)
    | QEq (a, b) -> QEq (Quality.subst (qnormalize sorts) a, Quality.subst (qnormalize sorts) b)
    | ULub (c, u, v) -> ULub (c, level_subst_of normalize u, level_subst_of normalize v)
    | UWeak (u, v) -> UWeak (level_subst_of normalize u, level_subst_of normalize v)
    | UEq (u, v) -> UEq (normalize_sort sorts u, normalize_sort sorts v)
    | ULe (u, v) -> ULe (normalize_sort sorts u, normalize_sort sorts v)
  in
  let is_local l = UnivFlex.mem l !vars in
  let equalize_small s local =
    if UGraph.check_eq univs Universe.type0 s then local
    else match classify s with
    | USmall -> assert false
    | ULevel r ->
      if is_local r then
        let () = instantiate_variable r Universe.type0 vars in
        add_univ_local (Level.set, Eq, r) local
      else
        univ_inconsistency Eq set (Sorts.sort_of_univ s)
    | UMax (u, _)| UAlgebraic u ->
      if univ_level_mem Level.set u then
        let inst = univ_level_rem Level.set u u in
        enforce_leq_up inst Level.set local
      else
        univ_inconsistency Eq Sorts.set (Sorts.sort_of_univ s)
  in
  let equalize_variables fo l' r' local =
    if Level.equal l' r' then local
    else
      let () =
        if is_local l' then
          instantiate_variable l' (Universe.make r') vars
        else if is_local r' then
          instantiate_variable r' (Universe.make l') vars
        else if not (UnivProblem.check_eq_level univs l' r') then
          (* Two rigid/global levels, none of them being local,
              one of them being Prop/Set, disallow *)
          if Level.is_set l' || Level.is_set r' then
            level_inconsistency Eq l' r'
          else if fo then
            raise UniversesDiffer
      in
      add_univ_local (l', Eq, r') local
  in
  let equalize_algebraic l ru local =
    let alg = UnivFlex.is_algebraic l uctx.univ_variables in
    let inst = univ_level_rem l ru ru in
    if alg && not (Level.Set.mem l (Universe.levels inst)) then
      let () = instantiate_variable l inst vars in
      local
    else
      if univ_level_mem l ru then
        enforce_leq_up inst l local
      else univ_inconsistency Eq (sort_of_univ (Universe.make l)) (sort_of_univ ru)
  in
  let equalize_universes l r local = match classify l, classify r with
  | USmall, (USmall | ULevel _ | UMax _ | UAlgebraic _) ->
    equalize_small r local
  | (ULevel _ | UMax _ | UAlgebraic _), USmall ->
    equalize_small l local
  | ULevel l', ULevel r' ->
    equalize_variables false l' r' local
  | ULevel l', (UAlgebraic r | UMax (r, _)) | (UAlgebraic r | UMax (r, _)), ULevel l' ->
    equalize_algebraic l' r local
  | (UAlgebraic _ | UMax _), (UAlgebraic _ | UMax _) ->
    (* both are algebraic *)
    if UGraph.check_eq univs l r then local
    else univ_inconsistency Eq (Sorts.sort_of_univ l) (Sorts.sort_of_univ r)
  in
  let rec unify_universes cst local =
    let cst = nf_constraint local.local_sorts cst in
    if UnivProblem.is_trivial cst then local
    else
      (* TODO sort_inconsistency should be able to handle raw
         qualities instead of having to make a dummy sort *)
      let mk q = Sorts.make q Universe.type0 in
      match cst with
    | QEq (a, b) -> unify_quality CONV (mk a) (mk b) local
    | QLeq (a, b) -> unify_quality CUMUL (mk a) (mk b) local
    | QElimTo (a, b) -> { local with local_cst = PConstraints.add_quality (a, ElimTo, b) local.local_cst }
    | ULe (l, r) ->
      let local = unify_quality CUMUL l r local in
      let l = normalize_sort local.local_sorts l in
      let r = normalize_sort local.local_sorts r in
      begin match classify (Sorts.univ_of_sort r) with
      | UAlgebraic _ | UMax _ ->
        if UGraph.check_leq univs (Sorts.univ_of_sort l) (Sorts.univ_of_sort r) then local
        else
          univ_inconsistency Le l r
            ~explain:(Pp.str "(cannot handle algebraic on the right)")
      | USmall ->
        (* Invariant: there are no universes u <= Set in the graph. Except for
           template levels, Set <= u anyways. Otherwise, for template
           levels, any constraint u <= Set is turned into u := Set. *)
        if UGraph.type_in_type univs then local
        else begin match classify (Sorts.univ_of_sort l) with
        | UAlgebraic _ ->
          (* l contains a +1 and r small so l <= r impossible *)
          univ_inconsistency Le l r
        | USmall -> local
        | ULevel l' ->
          if is_local l' then
            (* Unbounded universe constrained from above, we equalize it *)
            let () = instantiate_variable l' Universe.type0 vars in
            add_univ_local (l', Eq, Level.set) local
          else
            univ_inconsistency Le l r
        | UMax (_, levels) ->
          let fold l' local =
            let l = sort_of_univ @@ Universe.make l' in
            if Level.is_set l' || is_local l' then
              equalize_variables false l' Level.set local
            else univ_inconsistency Le l r
          in
          Level.Set.fold fold levels local
        end
      | ULevel r' ->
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
            { local with local_above_prop = Level.Set.add r' local.local_above_prop }
          else add_univ_local (Level.set, Le, r') local
        | ULevel l' ->
          add_univ_local (l', Le, r') local
        | UAlgebraic l ->
          enforce_leq_up l r' local
        | UMax (_, l) ->
          Univ.Level.Set.fold (fun l' accu -> add_univ_local (l', Le, r') accu) l local
      end
    | ULub (Eq, l, r) ->
      equalize_variables true l r local
    | ULub ((Le | Lt) as c, l, r) ->
      (* A first-order constraint: only flexible universes may be constrained,
         otherwise it must already hold *)
      if is_local l || is_local r then
        let l = Universe.make l in
        let l = if c == Lt then Universe.super l else l in
        unify_universes (ULe (Sorts.sort_of_univ l, Sorts.sort_of_univ (Universe.make r))) local
      else if UGraph.check_constraint univs (l, c, r) then local
      else raise UniversesDiffer
    | UWeak (l, r) ->
      if weak_constraints ()
      then { local with local_weak = UPairSet.add (l, r) local.local_weak }
      else local
    | UEq (l, r) ->
      let local = unify_quality CONV l r local in
      let l = normalize_sort local.local_sorts l in
      let r = normalize_sort local.local_sorts r in
      equalize_universes (Sorts.univ_of_sort l) (Sorts.univ_of_sort r) local
  in
  let unify_universes cst local =
    try unify_universes cst local
    with
      | SortInconsistency e
        when QGraph.ignore_constraints (QState.elims local.local_sorts) -> local
      | SortInconsistency e as exn ->
        let info = Exninfo.info exn in
        Exninfo.iraise (UGraph.UniverseInconsistency e, info)
      | UGraph.UniverseInconsistency _ when UGraph.type_in_type univs -> local
  in
  let local = {
    local_cst = PConstraints.empty;
    local_weak = uctx.minim_extra.UnivMinim.weak_constraints;
    local_above_prop = uctx.minim_extra.UnivMinim.above_prop;
    local_sorts = uctx.sort_variables;
  } in
  let local = UnivProblem.Set.fold unify_universes cstrs local in
  let extra = { UnivMinim.above_prop = local.local_above_prop; UnivMinim.weak_constraints = local.local_weak } in
  let () = warn_template uctx (PConstraints.univs local.local_cst) in
  !vars, extra, local.local_cst, local.local_sorts

let add_constraints ?src uctx cstrs =
  let univs, local = uctx.local in
  let vars, extra, local', sorts = process_constraints uctx cstrs in
  { uctx with
    local = (univs, PConstraints.union local local');
    univ_variables = vars;
    universes = merge_univ_constraints uctx (PConstraints.univs local') uctx.universes;
    sort_variables =
          QState.merge_constraints (merge_elim_constraints ?src uctx (PConstraints.qualities local')) sorts ;
    minim_extra = extra; }

let set_above_prop q above uctx =
  (* we use add_constraints instead of directly QState.set_above_prop to get more uniform errors *)
  match above with
  | AboveProp ->
    add_constraints uctx (UnivProblem.Set.singleton (QLeq (QConstant QProp, QVar q)))
  | BelowType ->
    add_constraints uctx (UnivProblem.Set.singleton (QLeq (QVar q, QConstant QType)))

let problem_of_univ_constraints cstrs =
  UnivConstraints.fold (fun (l,d,r) acc ->
      let l = Universe.make l and r = sort_of_univ @@ Universe.make r in
      let cstr' = let open UnivProblem in
        match d with
        | Lt ->
          ULe (sort_of_univ @@ Universe.super l, r)
        | Le -> ULe (sort_of_univ l, r)
        | Eq -> UEq (sort_of_univ l, r)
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
  let local = on_snd (fun cst -> PConstraints.union cst (PConstraints.of_qualities qcstrs)) uctx.local in
  let sort_variables = QState.merge_constraints (fun cst -> merge_elim_constraints ?src uctx qcstrs cst) uctx.sort_variables in
  { uctx with local; sort_variables }

(** Constraints already checked by the kernel, e.g. those of the universe
    context of a global declaration. They are merged in the graphs as they are
    rather than going through the unification of [process_constraints], which
    refuses to identify a rigid universe with Set whereas the kernel allows it
    (e.g. for a polymorphic section universe constrained by [u = Set]). *)
let add_trusted_poly_constraints ?src uctx (qcstrs, ucstrs as cstrs) =
  let univs, local = uctx.local in
  { uctx with
    local = (univs, PConstraints.union local cstrs);
    universes = merge_univ_constraints uctx ucstrs uctx.universes;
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
  | ULub (c,u,v) -> UGraph.check_constraint uctx.universes (u,c,v)
  | UWeak _ -> true

let check_constraints uctx csts =
  UnivProblem.Set.for_all (check_constraint uctx) csts

let constrain_variables diff uctx =
  let (us, (qcst, ucst)) = uctx.local in
  let (us, ucst), vars = UnivFlex.constrain_variables diff uctx.univ_variables (us, ucst) in
  { uctx with local = (us, (qcst, ucst)); univ_variables = vars }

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
  let inst = Instance.of_array (instq,instu) in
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
  let grext = merge_univ_constraints uctx cstrs gr in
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
  let levels, csts = uctx.local in
  let () =
    let prefix = decl.univdecl_instance in
    if not decl.univdecl_extensible_instance
    then check_universe_context_set ~prefix levels uctx.names
  in
  if decl.univdecl_extensible_constraints then
    PContextSet.univ_context_set uctx.local
  else
    let () = check_implication uctx (univ_decl_csts decl) csts in
    (levels, decl.univdecl_univ_constraints)

let check_mono_univ_decl uctx decl =
  (* Note: if [decl] is [default_univ_decl], behave like [uctx.local] *)
  let () =
    if not (List.is_empty decl.univdecl_qualities)
    || not (QSet.is_empty (QState.undefined uctx.sort_variables))
    then CErrors.user_err Pp.(str "Monomorphic declarations may not have sort variables.")
  in
  let levels, csts = uctx.local in
  let () =
    let prefix = decl.univdecl_instance in
    if not decl.univdecl_extensible_instance
    then check_universe_context_set ~prefix levels uctx.names
  in
  if decl.univdecl_extensible_constraints then check_mono_sort_constraints uctx
  else
    let () = assert (Sorts.ElimConstraints.is_empty (fst csts)) in
    let () = check_implication uctx (univ_decl_csts decl) csts in
    levels, decl.univdecl_univ_constraints

let debug = CDebug.create ~name:"ustate_variances" ()

let extend_variances inst variances =
  let open UVars in
  let _, ulen = Instance.length inst in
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
  let arr = Array.map inferred_variance (snd (Instance.to_array inst)) in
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
        Some (UVars.Variances.make (Array.map2 check_var (snd (Instance.to_array inst)) variances))

let update_variances_qvars qs variances =
  let upd vocc =
    match vocc.InferCumulativity.infer_under_impred_qvars with
    | None -> vocc
    | qvars ->
      let upd qv = Some (QState.repr qv qs) in
      { vocc with infer_under_impred_qvars = UVars.update_impred_qvars upd qvars }
  in
  Univ.Level.Map.Smart.map upd variances

(* The registered variances of the levels defined since their registration are
   merged into the variances of the levels of their definition *)
let normalized_variances uctx variances =
  let fold l _occ acc =
    let u = nf_universe uctx (Universe.make l) in
    match Universe.level u with
    | Some l' when Level.equal l l' -> acc
    | _ ->
      let acc = UnivMinim.update_variances acc l (Universe.levels u) in
      Level.Map.remove l acc
  in
  let variances = Level.Map.fold fold variances variances in
  update_variances_qvars uctx.sort_variables variances

let check_poly_univ_decl ~cumulative ~kind uctx decl =
  (* Note: if [decl] is [default_univ_decl], behave like [context uctx] *)
  let levels, (elim_csts,univ_csts) = uctx.local in
  let qvars = QState.undefined uctx.sort_variables in
  let inst = universe_context_inst decl qvars levels uctx.names in
  let nas = compute_instance_binders uctx inst in
  let univ_csts = if decl.univdecl_extensible_constraints then univ_csts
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
  let inferred = Option.map (normalized_variances uctx) uctx.variances in
  let variances = check_variances ~cumulative ~kind uctx.names inferred inst decl.univdecl_variances in
  let uctx = UContext.make nas (inst, (elim_csts,univ_csts)) in
  uctx, variances

let check_univ_decl ~poly ~kind uctx decl =
  let (binders, _) = uctx.names in
  if PolyFlags.univ_poly poly then
    let uctx, variances = check_poly_univ_decl ~cumulative:(PolyFlags.cumulative poly) ~kind uctx decl in
    Polymorphic_entry (uctx, Option.map (fun v -> Entries.Check_variances v) variances), binders
  else
    if not (Option.is_empty decl.univdecl_variances) then
      CErrors.user_err
        Pp.(strbrk "Universe variance was specified but this definition will not be cumulative.")
    else uctx_monomorphic_entry uctx (check_mono_univ_decl uctx decl) binders

let restrict_universe_context (univs, univ_csts) keep =
  let removed = Level.Set.diff univs keep in
  if Level.Set.is_empty removed then univs, univ_csts
  else
  let allunivs = UnivConstraints.fold (fun (u,_,v) all -> Level.Set.add u (Level.Set.add v all)) univ_csts univs in
  let g = UGraph.initial_universes in
  let g = Level.Set.fold (fun v g ->
      if Level.is_set v then g else
        UGraph.add_universe v ~strict:false g) allunivs g in
  let g = UGraph.merge_constraints univ_csts g in
  let allkept = Level.Set.union (UGraph.domain UGraph.initial_universes) (Level.Set.diff allunivs removed) in
  let univ_csts = UGraph.constraints_for ~kept:allkept g in
  let univ_csts = UnivConstraints.filter (fun (l,d,r) -> not (Level.is_set l && d == Le)) univ_csts in
  (Level.Set.inter univs keep, univ_csts)

let restrict_universe_pcontext (us, (qcst, ucst)) keep =
  let (us, ucst) = restrict_universe_context (us, ucst) keep in
  (us, (qcst, ucst))

let restrict uctx vars =
  let vars = Id.Map.fold (fun na l vars -> Level.Set.add l vars)
      (snd (fst uctx.names)) vars
  in
  let uctx' = restrict_universe_pcontext uctx.local vars in
  { uctx with local = uctx' }

let restrict_even_binders uctx vars =
  let uctx' = restrict_universe_pcontext uctx.local vars in
  { uctx with local = uctx' }

let restrict_univ_constraints uctx csts =
  let levels, (elim_csts,univ_csts) = uctx.local in
  let uctx' = { uctx with local = (levels,(elim_csts,UnivConstraints.empty)); universes = uctx.initial_universes } in
  add_univ_constraints uctx' csts

let restrict_elim_constraints ?src uctx csts =
  let levels, (elim_csts,univ_csts) = uctx.local in
  let g = initial_elim_graph uctx in
  (* XXX we are wreaking havoc with elimination constraints *)
  let sort_variables = QState.set_elims g uctx.sort_variables in
  let sort_variables = QState.merge_constraints (fun cst -> merge_elim_constraints ?src uctx elim_csts cst) sort_variables in
  { uctx with local = (levels, (csts, univ_csts)); sort_variables }

type rigid =
  | UnivRigid
  | UnivFlexible of bool (** Is substitution by an algebraic ok? *)

let univ_rigid = UnivRigid
let univ_flexible = UnivFlexible false
let univ_flexible_alg = UnivFlexible true

(** ~sideff indicates that it is ok to redeclare a universe.
    Also merges the universe context in the local constraint structures
    and not only in the graph. *)
let merge_universe_context_set ?loc ~sideff rigid uctx (levels, ucst) =
  let declare g =
    Level.Set.fold (fun u g ->
        try UGraph.add_universe ~strict:false u g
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
  let initial = declare uctx.initial_universes in
  let univs = declare uctx.universes in
  let universes = merge_univ_constraints uctx ucst univs in
  let uctx =
    match rigid with
    | UnivRigid -> uctx
    | UnivFlexible b ->
      assert (not sideff);
      let uvars' = UnivFlex.add_levels levels ~algebraic:b uctx.univ_variables in
      { uctx with univ_variables = uvars' }
  in
  let variances =
    let fold u variances = Level.Map.add u InferCumulativity.default_occ variances in
    Option.map (Level.Set.fold fold levels) uctx.variances
  in
  let (us, (qcst, ucst0)) = uctx.local in
  let local = (Univ.Level.Set.union us levels, (qcst, Univ.UnivConstraints.union ucst0 ucst)) in
  let supply = UnivGen.Supply.add_levels levels uctx.supply in
  { uctx with names; local; universes; variances;
              initial_universes = initial; supply }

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
  let (us, (qcst, ucst)) = uctx.local in
  let local = (us, (Sorts.ElimConstraints.union qcst csts, ucst)) in
  let supply = UnivGen.Supply.add_qvars qvars uctx.supply in
  { uctx with local; sort_variables; names; supply }

let merge_sort_context_set ?loc ?sort_rigid ?src ~sideff rigid uctx ((qvars, levels), (qcst, ucst)) =
  let uctx = merge_sort_variables ?loc ?sort_rigid ?src ~sideff uctx (qvars, qcst) in
  merge_universe_context_set ?loc ~sideff rigid uctx (levels, ucst)

let demote_global_univs (lvl_set, univ_csts) uctx =
  let (local_univs, local_constraints) = uctx.local in
  let local_univs = Level.Set.diff local_univs lvl_set in
  let univ_variables = Level.Set.fold UnivFlex.remove lvl_set uctx.univ_variables in
  let update_ugraph g =
    let g = Level.Set.fold (fun u g ->
        try UGraph.add_universe u ~strict:true g
        with UGraph.AlreadyDeclared -> g)
        lvl_set
        g
    in
    UGraph.merge_constraints univ_csts g
  in
  let initial_universes = update_ugraph uctx.initial_universes in
  let universes = update_ugraph uctx.universes in
  { uctx with local = (local_univs, local_constraints); univ_variables; universes; initial_universes }

(* The local levels in the domain of [subst] become flexible levels defined to their image *)
let define_levels subst uctx =
  let uctx = { uctx with univ_variables = UnivFlex.subst_levels subst uctx.univ_variables } in
  let cstrs = Level.Map.fold (fun l g acc -> UnivConstraints.add (l, Eq, g) acc)
      subst UnivConstraints.empty
  in
  let (us, (qcst, ucst)) = uctx.local in
  { uctx with local = (us, (qcst, UnivConstraints.union cstrs ucst));
              universes = merge_univ_constraints uctx cstrs uctx.universes }

let demote_global_univ_entry entry uctx = match entry with
| Monomorphic_entry (ucst, subst) ->
  let uctx = demote_global_univs ucst uctx in
  (* the local unification levels are now defined to their global counterparts *)
  let us = fst uctx.local in
  let local_subst = Level.Map.filter (fun l _ -> Level.Set.mem l us) subst in
  define_levels local_subst uctx
| Polymorphic_entry _ -> uctx

(* Check bug_4363 bug_6323 bug_3539 and success/rewrite lemma l1
   for quick feedback when changing this code *)
let emit_side_effects eff u =
  let uctx = Safe_typing.universes_of_private eff in
  demote_global_univs uctx u

let merge_seff uctx uctx' =
  let levels = PContextSet.levels uctx' in
  let declare g =
    Level.Set.fold (fun u g ->
        try UGraph.add_universe ~strict:false u g
        with UGraph.AlreadyDeclared -> g)
      levels g
  in
  let initial_universes = declare uctx.initial_universes in
  let univs = declare uctx.universes in
  let universes = merge_univ_constraints uctx (PContextSet.univ_constraints uctx') univs in
  { uctx with universes; initial_universes }

let update_sigma_univs uctx univs =
  let eunivs =
    { uctx with
      initial_universes = univs;
      universes = univs }
  in
  merge_seff eunivs eunivs.local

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

let add_universe ?loc name strict uctx u =
  let initial_universes = UGraph.add_universe ~strict u uctx.initial_universes in
  let universes = UGraph.add_universe ~strict u uctx.universes in
  let local = PContextSet.add_level u uctx.local in
  let variances = Option.map (Level.Map.add u InferCumulativity.default_occ) uctx.variances in
  let names =
    match name with
    | Some n -> add_names ?loc n u uctx.names
    | None -> add_loc u loc uctx.names
  in
  let supply = UnivGen.Supply.add_levels (Level.Set.singleton u) uctx.supply in
  { uctx with names; local; initial_universes; universes; variances; supply }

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

let new_univ_level_variable ?loc rigid name uctx =
  let uctx, u = with_supply uctx UnivGen.Supply.fresh_level in
  let uctx =
    match rigid with
    | UnivRigid -> uctx
    | UnivFlexible algebraic ->
      let univ_variables = UnivFlex.add u ~algebraic uctx.univ_variables in
      { uctx with univ_variables }
  in
  let uctx = add_universe ?loc name false uctx u in
  uctx, u

let add_forgotten_univ uctx u = add_universe None true uctx u

let globalize_levels ls uctx =
  let defined = UnivFlex.normalize_univ_variable uctx.univ_variables in
  let us = fst uctx.local in
  let globalize l subst =
    if Level.is_unif l && Level.Set.mem l us && Option.is_empty (defined l)
    then Level.Map.add l (Level.make (UnivGen.new_univ_global ())) subst
    else subst
  in
  let subst = Level.Set.fold globalize ls Level.Map.empty in
  let uctx = Level.Map.fold (fun _ g uctx -> add_universe None false uctx g) subst uctx in
  define_levels subst uctx, subst

let from_env env =
  { empty with
    universes = Environ.universes env;
    initial_universes = Environ.universes env;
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
  let ustate = Array.fold_left_i (fun i ustate name -> add_universe (name_to_option name) false ustate (Level.var i)) ustate names.univs in
  let ustate = try add_trusted_poly_constraints ustate (AbstractContext.constraints auctx)
    with UGraph.UniverseInconsistency e ->
      warn_unsat_constraints (ustate,e);
      ustate
  in
  ustate

let make_nonalgebraic_variable uctx u =
  { uctx with univ_variables = UnivFlex.make_nonalgebraic_variable uctx.univ_variables u }

let make_flexible_nonalgebraic uctx =
  { uctx with univ_variables = UnivFlex.make_all_undefined_nonalgebraic uctx.univ_variables }

let subst_univs_context_with_def def usubst (uctx, (elim_csts,univ_csts)) =
  (Level.Set.diff uctx def, PConstraints.make elim_csts @@
                              UnivSubst.subst_univs_constraints usubst univ_csts)

let normalize_univ_variables uctx =
  let normalized_variables, def, subst =
    UnivFlex.normalize_univ_variables uctx.univ_variables
  in
  let uctx_local = subst_univs_context_with_def def subst uctx.local in
  let univs = UGraph.merge_constraints (snd (snd uctx_local)) uctx.initial_universes in
  { uctx with
    local = uctx_local;
    univ_variables = normalized_variables;
    universes = univs }

let normalize_quality_variables uctx =
  let (lvls, (elim_cstrs, lvl_cstrs)) = uctx.local in
  let elim_cstrs = QState.normalize_elim_constraints uctx.sort_variables elim_cstrs in
  { uctx with local = (lvls, (elim_cstrs, lvl_cstrs)) }

let normalize_variables uctx =
  let uctx = normalize_univ_variables uctx in
  normalize_quality_variables uctx

let fix_undefined_variables uctx =
  { uctx with univ_variables = UnivFlex.fix_undefined_variables uctx.univ_variables }

let get_variances uctx = Option.map (normalized_variances uctx) uctx.variances
let set_variances uctx variances = { uctx with variances = Some variances }

let collapse_sort_variables ?except ~only_above_prop uctx =
  let sorts = QState.collapse ?except ~only_above_prop uctx.sort_variables in
  normalize_quality_variables { uctx with sort_variables = sorts }

let minimize uctx =
  let open UnivMinim in
  let (us, (qcst, ucst)) = uctx.local in
  let (vars', (us', ucst')) =
    normalize_context_set uctx.universes (us, ucst) uctx.univ_variables
      uctx.minim_extra
  in
  if Univ.ContextSet.equal (us', ucst') (us, ucst) then uctx
  else
    let universes = UGraph.merge_constraints ucst' uctx.initial_universes in
      { names = uctx.names;
        local = (us', (qcst, ucst'));
        univ_variables = vars';
        sort_variables = uctx.sort_variables;
        universes = universes;
        initial_universes = uctx.initial_universes;
        minim_extra = UnivMinim.empty_extra; (* weak constraints are consumed *)
        variances = uctx.variances;
        supply = uctx.supply; }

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
  let inst = Instance.of_array (instq,instu) in
  inst

let check_univ_decl_rev uctx decl =
  let levels, (elim_csts,univ_csts as csts) = uctx.local in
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
  let levels, (elim_csts,univ_csts) = uctx'.local in
  let qvars_diff =
    QVar.Set.diff
      (QState.undefined uctx'.sort_variables)
      (QState.undefined uctx.sort_variables)
  in
  let levels_diff = Level.Set.diff levels (fst uctx.local) in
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


(* XXX print above_prop too *)
let pr_weak prl {minim_extra={UnivMinim.weak_constraints=weak; above_prop}} =
  let open Pp in
  v 0 (
    prlist_with_sep cut (fun (u,v) -> h (prl u ++ str " ~ " ++ prl v)) (UPairSet.elements weak)
    ++ if UPairSet.is_empty weak || Level.Set.is_empty above_prop then mt() else cut () ++
    prlist_with_sep cut (fun u -> h (str "Prop <= " ++ prl u)) (Level.Set.elements above_prop))

let pr_sort_opt_subst uctx =
  let local_name q = try Some (get_uname (QVar.Map.find q (fst @@ snd uctx.names)))
    with Not_found -> None
  in
  QState.pr (quality_printer uctx)
    local_name
    uctx.sort_variables

let pr ctx =
  let open Pp in
  let prl = pr_uctx_level ctx in
  if is_empty ctx then mt ()
  else
    v 0
      (str"UNIVERSES:"++brk(0,1)++
       h (PContextSet.pr (sort_printer ctx) (context_set ctx)) ++ fnl () ++
       UnivFlex.pr prl (subst ctx) ++ fnl() ++
       str"SORTS:"++brk(0,1)++
       h (pr_sort_opt_subst ctx) ++ fnl() ++
       (pr_opt (fun variances -> str"VARIANCES:"++brk(0,1)++
       h (InferCumulativity.pr_variances prl variances) ++ fnl ()) ctx.variances) ++
       str "WEAK CONSTRAINTS:"++brk(0,1)++
       h (pr_weak prl ctx) ++ fnl ())

module Internal =
struct

let reboot ~subst env uctx =
  let uctx_global = from_env env in
  (* The unification levels of [uctx] in [subst] have been declared as global levels:
     they remain valid for the terms still mentioning them, as flexible levels
     defined to their global levels *)
  let local = PContextSet.levels uctx.local in
  let local_subst = Level.Map.filter (fun l _ -> Level.Set.mem l local) subst in
  let univ_variables = UnivFlex.subst_levels local_subst uctx.univ_variables in
  let uctx' = { uctx_global with univ_variables; sort_variables = uctx.sort_variables;
                                 supply = uctx.supply } in
  let keep l g uctx' =
    let uctx' = add_universe None false uctx' l in
    let cst = UnivConstraints.singleton (l, Eq, g) in
    let (us, (qcst, ucst)) = uctx'.local in
    { uctx' with
      local = (us, (qcst, UnivConstraints.union cst ucst));
      universes = merge_univ_constraints uctx' cst uctx'.universes }
  in
  Level.Map.fold keep local_subst uctx'

end
