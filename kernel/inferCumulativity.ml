(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Conversion
open Declarations
open Constr
open Univ
open UVars
open Variance
open Util

exception TrivialVariance

(** Not the same as Type_errors.BadVariance because we don't have the env where we raise. *)
exception BadVariance of Level.t * Variance.t * Variance.t
(* some ocaml bug is triggered if we make this an inline record *)

exception NotInferring

module Inf : sig
  type variances
  val infer_level_eq : Level.t -> variances -> variances
  val infer_level_leq : Level.t -> variances -> variances

  val infer_nested : variances -> variances

  val get_infer_mode : variances -> bool
  val set_infer_mode : bool -> variances -> variances

  val start : (Level.t * Variance.t option) array -> variances
  val finish : variances -> Variance.t array
end = struct
  type inferred = IrrelevantI | CovariantI
  type mode = Check | Infer

  (**
     Each local universe is either in the [univs] map or is Invariant.

     If [univs] is empty all universes are Invariant and there is nothing more to do,
     so we stop by raising [TrivialVariance]. The [soft] check comes before that.

     [nested] is set once an inductive of the block being defined occurs in a
     CONV position, see [infer_nested].
  *)
  type variances = {
    orig_array : (Level.t * Variance.t option) array;
    univs : (mode * inferred) Level.Map.t;
    infer_mode : bool;
    nested : bool;
  }

  let get_infer_mode v = v.infer_mode
  let set_infer_mode b v = if v.infer_mode == b then v else {v with infer_mode=b}

  let to_variance = function
    | IrrelevantI -> Irrelevant
    | CovariantI -> Covariant

  let to_variance_opt o = Option.cata to_variance Invariant o

  let infer_level_eq u (variances : variances) =
    match Level.Map.find_opt u variances.univs with
    | None -> variances
    | Some (Check, expected) ->
      let expected = to_variance expected in
      raise (BadVariance (u, expected, Invariant))
    | Some (Infer, _) ->
      if not variances.infer_mode then raise NotInferring;
      let univs = Level.Map.remove u variances.univs in
      if Level.Map.is_empty univs then raise TrivialVariance;
      {variances with univs}

  let infer_level_leq u variances =
    if variances.nested then infer_level_eq u variances else
    (* can only set Irrelevant -> Covariant so no TrivialVariance *)
    let univs =
      Level.Map.update u (function
          | None -> None
          | Some (_,CovariantI) as x -> x
          | Some (Infer,IrrelevantI) ->
            if not variances.infer_mode then raise NotInferring;
            Some (Infer,CovariantI)
          | Some (Check,IrrelevantI) ->
            raise (BadVariance (u, Irrelevant, Covariant)))
        variances.univs
    in
    if univs == variances.univs then variances else {variances with univs}

  (* An inductive [I] of the block occurs in a CONV position, eg as the
     argument of another inductive in a nested occurrence [list I]. [I@{u}]
     and [I@{v}] are convertible only if [u] and [v] agree on the universes
     which are not irrelevant for [I]: those which are covariant so far are
     now invariant, and so are those which become relevant later on. *)
  let infer_nested variances =
    if variances.nested then variances
    else begin
      if not variances.infer_mode then raise NotInferring;
      let variances = {variances with nested = true} in
      Level.Map.fold (fun u (_, inferred) variances ->
          match inferred with
          | IrrelevantI -> variances
          | CovariantI -> infer_level_eq u variances)
        variances.univs variances
    end

  let start us =
    let univs = Array.fold_left (fun univs (u,variance) ->
        match variance with
        | None -> Level.Map.add u (Infer,IrrelevantI) univs
        | Some Invariant -> univs
        | Some Covariant -> Level.Map.add u (Check,CovariantI) univs
        | Some Irrelevant -> Level.Map.add u (Check,IrrelevantI) univs)
        Level.Map.empty us
    in
    if Level.Map.is_empty univs then raise TrivialVariance;
    {univs; orig_array=us; infer_mode=true; nested=false}

  let finish (variances : variances) =
    Array.map
      (fun (u,_check) -> to_variance_opt (Option.map snd (Level.Map.find_opt u variances.univs)))
      variances.orig_array

end
open Inf

let infer_generic_instance_eq variances u =
  Array.fold_left (fun variances u -> infer_level_eq u variances)
    variances
    u

(* no variance for qualities *)
let instance_univs u = snd (Instance.to_array u)

let extend_con_instance cb u =
  (Array.append (instance_univs cb.const_univ_hyps) (instance_univs u))

let extend_ind_instance mib u =
  (Array.append (instance_univs mib.mind_univ_hyps) (instance_univs u))

let extended_mind_variance mind =
  match mind.mind_variance, mind.mind_sec_variance with
  | None, None -> None
  | Some _ as variance, None -> variance
  | None, Some _ -> assert false
  | Some variance, Some sec_variance -> Some (Array.append sec_variance variance)

let infer_cumulative_ind_instance cv_pb mind_variance variances u =
  Array.fold_left2 (fun variances varu u ->
      match cv_pb, varu with
      | _, Irrelevant -> variances
      | _, Invariant | CONV, Covariant -> infer_level_eq u variances
      | CUMUL, Covariant -> infer_level_leq u variances)
    variances
    mind_variance
    u

let infer_inductive_instance cv_pb env variances ind nargs u =
  let mind = Environ.lookup_mind (fst ind) env in
  let u = extend_ind_instance mind u in
  match extended_mind_variance mind with
  | None -> infer_generic_instance_eq variances u
  | Some mind_variance ->
    if not (Int.equal (inductive_cumulativity_arguments (mind,snd ind)) nargs)
    then infer_generic_instance_eq variances u
    else infer_cumulative_ind_instance cv_pb mind_variance variances u

let infer_constructor_instance_eq env variances ((mi,ind),ctor) nargs u =
  let mind = Environ.lookup_mind mi env in
  let u = extend_ind_instance mind u in
  match extended_mind_variance mind with
  | None -> infer_generic_instance_eq variances u
  | Some _ ->
    if not (Int.equal (constructor_cumulativity_arguments (mind,ind,ctor)) nargs)
    then infer_generic_instance_eq variances u
    else variances (* constructors are convertible at common supertype *)

let infer_sort cv_pb variances s =
  match cv_pb with
  | CONV ->
    Level.Set.fold infer_level_eq (Sorts.levels s) variances
  | CUMUL ->
    Level.Set.fold infer_level_leq (Sorts.levels s) variances

let infer_constant env variances (con,u) =
  let cb = Environ.lookup_constant con env in
  let u = extend_con_instance cb u in
  infer_generic_instance_eq variances u

type infos = {
  clos : CClosure.clos_infos;
  tab : CClosure.clos_tab;
  inds : int * int;
  (** [(lo, hi)]: the inductives of the block being defined are the
      declarations of de Bruijn levels [lo] (included) to [hi] (excluded) in
      the environment of [clos]. [(0, 0)] when they are not in scope. *)
}

let whd_stack infos hd stk = CClosure.whd_stack infos.clos infos.tab hd stk

let infos_env infos = CClosure.info_env infos.clos

(* The variables of the environment of [infos] reach the stack machine as
   [FFlex (RelKey p)], where [p] is an index in that environment. *)
let is_block_rel infos p =
  let lvl = Environ.nb_rel (infos_env infos) - p in
  let lo, hi = infos.inds in
  lo <= lvl && lvl < hi

let rec infer_fterm cv_pb infos variances hd stk =
  Control.check_for_interrupt ();
  let hd,stk = whd_stack infos hd stk in
  let open CClosure in
  let push_relevance infos n =
    { infos with clos = push_relevance infos.clos n } in
  let push_relevances infos n =
    { infos with clos = push_relevances infos.clos n } in
  match fterm_of hd with
  | FAtom a ->
    begin match kind a with
      | Sort s -> infer_sort cv_pb variances s
      | Meta _ -> infer_stack infos variances stk
      | _ -> assert false
    end
  | FEvar _ -> assert false
  | FRel _ -> infer_stack infos variances stk
  | FInt _ -> infer_stack infos variances stk
  | FFloat _ -> infer_stack infos variances stk
  | FString _ -> infer_stack infos variances stk
  | FFlex (Names.RelKey p) when is_block_rel infos p ->
    (* An inductive of the block being defined. In a CUMUL position it is
       compared with itself at the other instance, which holds by the
       cumulativity being inferred. In a CONV position, eg in a nested
       occurrence [list I], it has to be convertible to itself at the other
       instance. *)
    let variances = match cv_pb with
      | CUMUL -> variances
      | CONV -> infer_nested variances
    in
    infer_stack infos variances stk
  | FFlex Names.(RelKey _ | VarKey _) ->
    (* We could try to lazily unfold but then we have to analyse the
       universes in the bodies, not worth coding at least for now. *)
    begin match unfold_ref_with_args infos.clos infos.tab hd stk with
    | Some (hd,stk) -> infer_fterm cv_pb infos variances hd stk
    | None -> infer_stack infos variances stk
    end
  | FFlex (Names.ConstKey con) ->
    begin
      let def = unfold_ref_with_args infos.clos infos.tab hd stk in
      try
        let infer_mode = get_infer_mode variances in
        let variances = if Option.has_some def then set_infer_mode false variances else variances in
        let variances = infer_constant (infos_env infos) variances con in
        let variances = infer_stack infos variances stk in
        set_infer_mode infer_mode variances
      with BadVariance _ | NotInferring as e ->
      match def with
      | None -> raise e
      | Some (hd,stk) -> infer_fterm cv_pb infos variances hd stk
    end
  | FProj (_,_,c) ->
    let variances = infer_fterm CONV infos variances c [] in
    infer_stack infos variances stk
  | FLambda _ ->
    let (na,ty,bd) = destFLambda hd in
    let variances = infer_fterm CONV infos variances ty [] in
    infer_fterm CONV (push_relevance infos na) variances bd []
  | FProd (na,dom,codom,e) ->
    let na = usubst_binder e na in
    let variances = infer_fterm CONV infos variances dom [] in
    (* TODO ctx *)
    infer_fterm cv_pb (push_relevance infos na) variances (mk_clos None (CClosure.usubs_lift e) codom) []
  | FInd (ind, u) ->
    let variances =
      let nargs = stack_args_size stk in
      infer_inductive_instance cv_pb (infos_env infos) variances ind nargs u
    in
    infer_stack infos variances stk
  | FConstruct ((ctor,u),args) ->
    assert (List.is_empty stk);
    let variances =
      let nargs = Array.length args in
      infer_constructor_instance_eq (infos_env infos) variances ctor nargs u
    in
    infer_stack infos variances (append_stack args stk)
  | FFix ((_,(na,tys,cl)),e) | FCoFix ((_,(na,tys,cl)),e) ->
    let n = Array.length cl in
    (* TODO ctx *)
    let variances = infer_vect infos variances (Array.map (mk_clos None e) tys) in
    let le = CClosure.usubs_liftn n e in
    let variances =
      let na = Array.map (usubst_binder e) na in
      let infos = push_relevances infos na in
      (* TODO ctx *)
      infer_vect infos variances (Array.map (mk_clos None le) cl)
    in
    infer_stack infos variances stk
  | FArray (u,elemsdef,ty,lft) ->
    let variances = infer_generic_instance_eq variances (instance_univs u) in
    let variances = infer_fterm CONV infos variances (lift_fconstr lft ty) [] in
    let variances = Parray.fold_left (fun variances c ->
        infer_fterm CONV infos variances (lift_fconstr lft c) [])
        variances elemsdef
    in
    infer_stack infos variances stk

  | FCaseInvert (ci, u, pms, p, iv, _, br, e) ->
    (* don't check discriminee: inductive is guaranteed proof irrelevant *)
    let mib = Environ.lookup_mind (fst ci.ci_ind) (infos_env infos) in
    let (_, (p, _), _, _, br) =
      Inductive.expand_case_specif mib (ci, u, pms, p, NoInvert, mkProp, br)
    in
    let infer c variances = infer_fterm CONV infos variances (mk_clos None e c) [] in
    let variances = Array.fold_left (fun variances i ->
        infer_fterm CONV infos variances i [])
        variances (get_invert iv)
    in
    let variances = infer p variances in
    let variances = Array.fold_right infer br variances in
    infer_stack infos variances stk

  (* Removed by whnf *)
  | FLOCKED | FCaseT _ | FLetIn _ | FApp _ | FLIFT _ | FCLOS _ -> assert false
  | FIrrelevant -> assert false (* TODO: use create_conv_infos below and use it? *)

and infer_stack infos variances (stk:CClosure.stack) =
  match stk with
  | [] -> variances
  | z :: stk ->
    let open CClosure in
    let variances = match z with
      | Zapp v -> infer_vect infos variances v
      | Zproj _ -> variances
      | Zfix (fx,a) ->
        let variances = infer_fterm CONV infos variances fx [] in
        infer_stack infos variances a
      | ZcaseT (ci,u,pms,p,br,e) ->
        let ctx = cctx ci and ci = cval ci in
        let dummy = mkProp in
        let case = (ci, u, pms, p, NoInvert, dummy, br) in
        let (_, (p, _), _, _, br) = Inductive.expand_case (infos_env infos) case in
        let variances = infer_fterm CONV infos variances (mk_clos ctx e p) [] in
        infer_vect infos variances (Array.map (mk_clos ctx e) br)
      | Zshift _ -> variances
      | Zupdate _ -> variances
      | Zprimitive (_,_,rargs,kargs) ->
        let variances = List.fold_left (fun variances c -> infer_fterm CONV infos variances c []) variances rargs in
        let variances = List.fold_left (fun variances (_,c) -> infer_fterm CONV infos variances c []) variances kargs in
        variances
    in
    infer_stack infos variances stk

and infer_vect infos variances v =
  Array.fold_left (fun variances c -> infer_fterm CONV infos variances c []) variances v

let infer_term ~inds cv_pb env variances c =
  let open CClosure in
  let reds = RedFlags.red_add_transparent RedFlags.betaiotazeta TransparentState.full in
  let infos =
    { clos = create_clos_infos reds env; tab = create_tab (); inds }
  in
  infer_fterm cv_pb infos variances (CClosure.inject c) []

let infer_arity_constructor ~inds is_arity env variances arcn =
  let infer_term = infer_term ~inds in
  let infer_typ typ (env,variances) =
    match typ with
    | Context.Rel.Declaration.LocalAssum (_, typ') ->
      (Environ.push_rel typ env, infer_term CUMUL env variances typ')
    | Context.Rel.Declaration.LocalDef (_, bdy, typ') ->
      (* [infer_constructor_instance_eq] passes over the instance of a fully
         applied constructor because two such constructors are convertible at
         a common supertype. Here the body is read back as it stands by a
         match, so the type is what gives it that common type: inferring the
         type as a CUMUL position, as for an assumption, makes the type of the
         smaller instance a subtype of the type of the larger one. *)
      let variances = infer_term CUMUL env variances typ' in
      let variances = infer_term CONV env variances bdy in
      (Environ.push_rel typ env, variances)
  in
  let typs, codom = Reduction.whd_decompose_prod_decls env arcn in
  let env, variances = Context.Rel.fold_outside infer_typ typs ~init:(env, variances) in
  (* If we have Inductive foo@{i j} : ... -> Type@{i} := C : ... -> foo Type@{j}
     i is irrelevant, j is invariant. *)
  if not is_arity then infer_term CUMUL env variances codom else variances

let infer_inductive_core ~env_params ~env_ar_par ~nparams ~arities ~ctors
    univs =
  let variances = Inf.start univs in
  let variances = List.fold_left (fun variances arity ->
      infer_arity_constructor ~inds:(0, 0) true env_params variances arity)
      variances arities
  in
  (* In [env_ar_par], the inductives are below the [nparams] declarations of
     the parameters. *)
  let inds =
    let hi = Environ.nb_rel env_ar_par - nparams in
    (hi - List.length arities, hi)
  in
  let variances = List.fold_left
      (List.fold_left (infer_arity_constructor ~inds false env_ar_par))
      variances ctors
  in
  Inf.finish variances

let infer_inductive ~env_params ~env_ar_par ~nparams ~arities ~ctors univs =
  try
    infer_inductive_core ~env_params ~env_ar_par ~nparams ~arities ~ctors univs
  with
  | TrivialVariance -> Array.make (Array.length univs) Invariant
  | BadVariance (lev, expected, actual) ->
    Type_errors.error_bad_variance env_params ~lev ~expected ~actual
