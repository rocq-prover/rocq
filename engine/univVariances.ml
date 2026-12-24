(************************************************************************)
(*         *   The Coq Proof Assistant / The Coq Development Team       *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Univ
open UVars
open InferCumulativity
open Names

let cumulativity_transparent_state = Summary.ref ~name:"transparent state for cumulativity inference" TransparentState.empty

let cache_cumulativity_transparent_state us =
  Summary.Ref.set cumulativity_transparent_state (TransparentState.union (Summary.Ref.get cumulativity_transparent_state) us)

let cumulativity_transparent_state_obj =
  Libobject.declare_object {
    (Libobject.default_object "transparent state for cumulativity inference") with
    cache_function = cache_cumulativity_transparent_state;
    load_function = (fun _ us -> cache_cumulativity_transparent_state us);
    discharge_function = (fun x -> Some x);
    classify_function = (fun _ -> Escape);
  }

let add_cumulativity_transparent_state gr =
  let st' = match gr with
  | GlobRef.VarRef _ -> assert false
  | GlobRef.ConstRef c -> TransparentState.{ empty with tr_cst = Cpred.add c Cpred.empty }
  | GlobRef.IndRef _
  | GlobRef.ConstructRef _ -> assert false
  in
  Lib.add_leaf (cumulativity_transparent_state_obj st')

let cumulativity_transparent_state () = Summary.Ref.get cumulativity_transparent_state

let debug = CDebug.create ~name:"UnivVariances" ()

let _variance_opp x =
  let open Variance in
  match x with
  | Invariant -> Invariant
  | Irrelevant -> Irrelevant
  | Covariant -> Contravariant
  | Contravariant -> Covariant

let _global_variances env gr =
  let open Names.GlobRef in
  let open Environ in
  match gr with
  | ConstRef cst ->
    if not (mem_constant cst env) then None
    else let cb = lookup_constant cst env in Declareops.universes_variances cb.const_universes
  | IndRef ind ->
    if not (mem_mind (fst ind) env) then None
    else let mib = lookup_mind (fst ind) env in Declareops.universes_variances Declareops.(inductive_universes mib)
  | ConstructRef cstr ->
    if not (mem_mind (fst (fst cstr)) env) then None
    else let mib = lookup_mind (fst (fst cstr)) env in Declareops.universes_variances Declareops.(inductive_universes mib)
  | VarRef _id -> None

let compute_variances_constr env ~evars status position (cumul_pb, typing_pb) c =
  let status = Inf.set_position position status in
  try infer_term (cumul_pb, typing_pb) env ~evars status c
  with
  | InferCumulativity.BadVariance (lev, expected, actual) ->
    Type_errors.error_bad_variance env ~lev ~expected ~actual


let compute_variances_constr env sigma status position variance c =
  let status = compute_variances_constr env ~evars:(Evd.evar_handler sigma) status position variance c in
  debug Pp.(fun () -> str"Variances of " ++ (try Termops.Internal.print_constr_env env sigma (EConstr.of_constr c) with _ -> str"<anomaly in printing>") ++ fnl () ++
    InferCumulativity.pr_variances (Termops.pr_evd_level sigma) (InferCumulativity.Inf.inferred status));
  status

let compute_variances env sigma status position variance c =
  let c = EConstr.to_constr ~abort_on_undefined_evars:false sigma c in
  compute_variances_constr env sigma status position variance c

(* The type of a binder of the declaration (of a definition, or a parameter of an inductive) is
   contravariant for typing: where it is covariant in [u], e.g. the sort of [B : Type@{u}] or [P :
   A -> Type@{u}], or [R : Apart@{a u} A] for a constant whose unfolding is covariant in [u], the
   declaration accepts more arguments with a larger [u]. The minimization can then raise a
   universe occurring only there to its upper bound, e.g. [u0 := u] for [{A : Type@{u}} {B :
   Type@{u0}}] with [u0 <= u]. Its cumulativity variance is
   unchanged: conversion compares the domains of products with CONV. Only for the binders of the
   declaration: not for the arguments of constructors, whose sorts bound the one of the
   inductive, nor for its indices ([~params:false]), which are not arguments of the inductive but
   of its arity: an inductive [I (A : Type@{a}) : Type@{b} -> Prop] (test-suite [HoTT_coq_089.v])
   may only be used at the type of [A] through its index. *)
let binder_typing_pb ~params typing_pb = function
  | Position.InBinder _ when params && typing_pb == Conv -> InvCumul
  | _ -> typing_pb

(* [let_types]: also infer the type of a let-in as the type of an assumption.
   A match on a constructor reads the bodies of the let-ins of its type back
   as they stand: their type is what gives them a common type at two
   instances (see [InferCumulativity.infer_arity_constructor]). *)
let compute_variances_context_constr env sigma ?(on_lets=false) ?(let_types=false) ?(params=true) ?(position = fun x -> Position.InBinder x) ?(cumul_pb=Conv) ?(typing_pb=Conv) status ctx =
  (* As in the kernel, binder positions count the assumptions only *)
  let fold_binder binder (env, i, status) =
    let open Context.Rel.Declaration in
    let status = match binder with
    | LocalAssum (na, ty) ->
      let typing_pb = binder_typing_pb ~params typing_pb (position i) in
      compute_variances_constr env sigma status (position i) (cumul_pb, typing_pb) ty
    | LocalDef (_, bdy, ty) ->
      if on_lets then
        let status =
          if let_types then compute_variances_constr env sigma status (position i) (cumul_pb, typing_pb) ty
          else status
        in
        compute_variances_constr env sigma status Position.InTerm (Conv, typing_pb) bdy
      else status
    in
    let i = if is_local_assum binder then succ i else i in
    (Environ.push_rel binder env, i, status)
  in
  let _, _, variances = List.fold_right fold_binder ctx (env, 0, status) in
  variances

let compute_variances_context env sigma ?(on_lets=false) ?(let_types=false) ?(params=true) ?(position = fun x -> Position.InBinder x) ?(cumul_pb=Conv) ?(typing_pb=Conv) status ctx =
  (* As in the kernel, binder positions count the assumptions only *)
  let fold_binder binder (env, i, status) =
    let open Context.Rel.Declaration in
    let status = match binder with
    | LocalAssum (na, ty) ->
      let typing_pb = binder_typing_pb ~params typing_pb (position i) in
      compute_variances env sigma status (position i) (cumul_pb, typing_pb) ty
    | LocalDef (_, bdy, ty) ->
      if on_lets then
        let status =
          if let_types then compute_variances env sigma status (position i) (cumul_pb, typing_pb) ty
          else status
        in
        compute_variances env sigma status Position.InTerm (Conv, typing_pb) bdy
      else status
    in
    let i = if is_local_assum binder then succ i else i in
    (EConstr.push_rel binder env, i, status)
  in
  let _, _, variances = List.fold_right fold_binder ctx (env, 0, status) in
  debug Pp.(fun () -> str"Variances in context: " ++ Inf.pr (Termops.pr_evd_level sigma) variances);
  variances

let compute_variances_named_context env sigma ?(position = fun x -> Position.InBinder x) ?(cumul_pb=Conv) ?(typing_pb=Conv) status ctx =
  let fold_binder i binder status =
    let open Context.Named.Declaration in
    let status = match binder with
    | LocalAssum (na, ty) -> compute_variances_constr env sigma status (position i) (cumul_pb, typing_pb)
      (EConstr.to_constr sigma (EConstr.of_constr ty))
    | LocalDef _ -> status
    in status
  in
  let variances = CList.fold_right_i fold_binder 0 ctx status in
  debug Pp.(fun () -> str"Variances in context: " ++ Inf.pr (Termops.pr_evd_level sigma) variances);
  variances

(* The variances of the universes being inferred only change at their occurrences: when none of
   them occurs in [c], e.g. in a monomorphic proof whose flexible universes are all in its universe
   context but not in its term, the traversal of [c] would leave them unchanged. With Kernel
   Cumulativity Zeta, the inference also unfolds the let-bound variables of the context, whose
   bodies may contain such universes. The search stops at the first occurrence: the term is a whole
   proof, usually with many. *)
let occurs_inferred env status c =
  let inferred = Inf.inferred status in
  let exception Found in
  let check_universe u =
    if Universe.exists (fun (l, _) -> Level.Map.mem l inferred) u then raise_notrace Found
  in
  let visitor = Vars.{
    visit_sort = (fun () -> function
        | Sorts.Type u | Sorts.GSort (_, u) | Sorts.VSort (_, u) -> check_universe u
        | Sorts.(SProp | Prop | Set) -> ());
    visit_instance = (fun () u -> Array.iter check_universe (snd (Instance.to_array u)));
    visit_relevance = (fun () _ -> ());
    visit_ref = (fun () _ -> ());
  } in
  let rec occurs c = Vars.visit_kind_univs visitor () (Constr.kind c); Constr.iter occurs c in
  not (Level.Map.is_empty inferred)
  && ((Environ.typing_flags env).Declarations.cumulativity_zeta
      || (try occurs c; false with Found -> true))

let compute_variances_body_constr env sigma ?(ctx_position = fun i -> Position.InBinder i) ?(ctx_cumul_pb=Conv) ?(term_cumul_pb=Cumul) ?(cumul_pb=Cumul) status c =
  if not (occurs_inferred env status c) then Inf.set_position Position.InTerm status else
  let evars = Evd.evar_handler sigma in
  (* The binders as the kernel finds them (see [InferCumulativity.infer_body]): up to reduction,
     e.g. a fixpoint under let-ins is the toplevel fixpoint of the body *)
  let ctx, c = InferCumulativity.whd_decompose_lambda env ~evars c in
  let status = compute_variances_context_constr env sigma ~on_lets:true ~position:ctx_position ~typing_pb:ctx_cumul_pb status ctx in
  let status = Inf.set_position Position.InTerm status in
  try infer_body (term_cumul_pb, cumul_pb) (Environ.push_rel_context ctx env) ~evars ~shift:(Context.Rel.nhyps ctx) status c
  with
  | InferCumulativity.BadVariance (lev, expected, actual) ->
    Type_errors.error_bad_variance env ~lev ~expected ~actual

let compute_variances_body env sigma ?(ctx_position = fun i -> Position.InBinder i) ?(ctx_cumul_pb=Conv) ?term_cumul_pb ?(cumul_pb=Cumul) status c =
  compute_variances_body_constr env sigma ~ctx_position ~ctx_cumul_pb ?term_cumul_pb ~cumul_pb status (EConstr.to_constr ~abort_on_undefined_evars:false sigma c)

let compute_variances_type_constr env sigma ?(on_lets=false) ?let_types ?params ?(position=Position.InType) ?(ctx_position = fun x -> Position.InBinder x) ?(ctx_cumul_pb=Conv) ?(ctx_typing_pb=Conv) ?(cumul_pb=Cumul) ?(typing_pb=cumul_pb) status c =
  if not (occurs_inferred env status c) then Inf.set_position position status else
  let ctx, c = Term.decompose_prod_decls c in
  let ctx' = if on_lets then ctx else (Vars.smash_rel_context ctx) in
  let status = compute_variances_context_constr env sigma ~on_lets ?let_types ?params ~position:ctx_position ~cumul_pb:ctx_cumul_pb ~typing_pb:ctx_typing_pb status ctx' in
  let status = compute_variances_constr (Environ.push_rel_context ctx env) sigma status position (cumul_pb, typing_pb) c in
  (* With [Universe Minimization Compat], the universes occurring in the type, even ones the
     inference reduces away, are not set to [Set] (see [UnivMinim]): the unification of this
     type, unreduced, would make [Set] reach positions where it matters *)
  if UnivMinim.get_compat_minimization () then
    Inf.add_irrelevant_type_occurrences
      (Vars.universes_of_constr (Term.it_mkProd_or_LetIn c ctx)) status
  else status

let compute_variances_type env sigma ?on_lets ?let_types ?params ?(position=Position.InType) ?(ctx_position = fun x -> Position.InBinder x) ?(ctx_cumul_pb=Conv) ?(ctx_typing_pb=Conv) ?(cumul_pb=Cumul) ?typing_pb status c =
  compute_variances_type_constr env sigma ?on_lets ?let_types ?params status ~position ~ctx_position ~ctx_cumul_pb ~ctx_typing_pb ~cumul_pb ?typing_pb
    (EConstr.to_constr ~abort_on_undefined_evars:false sigma c)

let init_status_ustate env ?(position=Position.InType) ?(udecl : UState.universe_decl option) sigma =
  let ustate = Evd.ustate sigma in
  let volatile = cumulativity_transparent_state () in
  match UState.get_variances ustate with
  | Some variances -> Inf.start_variances ~volatile variances position
  | None ->
    let ctx = UState.universe_context_set ustate in
    let levels = ContextSet.levels ctx in
    let nctx = Environ.named_context env in
    let levels = Level.Set.union (Vars.universes_of_named_context nctx) levels in
    debug Pp.(fun () -> str"Levels in init_status_ustate: " ++ Level.Set.pr Level.raw_pr levels);
    let status =
      match udecl with
      | None -> Inf.start_inference ~volatile levels position
      | Some udecl ->
        let us = udecl.UState.univdecl_instance and variances = udecl.UState.univdecl_variances in
        match variances with
        | None -> Inf.start_inference ~volatile levels position
        | Some vs ->
          assert (Int.equal (List.length vs) (List.length us));
          let comp = CList.combine us vs in
          let map = Level.Set.fold (fun l m ->
            try
              let open InferCumulativity in
              let (_, v) = List.find (fun (l', _) -> Level.equal l l') comp in
              (match v with
              | None -> Level.Map.add l default_occ m
              | Some v -> Level.Map.add l (make_checked_occ (v, InTerm)) m)
            with Not_found -> Level.Map.add l default_occ m)
            levels Level.Map.empty
          in Inf.start_variances ~volatile map position
    in
    let status = compute_variances_named_context env sigma status nctx in
    status

let init_status env ?(position=Position.InType) ?(udecl : UState.universe_decl option) sigma =
  init_status_ustate env ~position ?udecl sigma

let universe_variances_body_ty env sigma status ?typ body =
  let status = Option.fold_left (compute_variances_type env sigma) status typ in
  let status = compute_variances_body env sigma status body in
  debug Pp.(fun () -> Inf.pr (Termops.pr_evd_level sigma) status ++ fnl () ++
    str "Computed from body " ++ Termops.Internal.print_constr_env env sigma body ++ fnl () ++
    str " and type: " ++ Option.cata (Termops.Internal.print_constr_env env sigma) (mt()) typ);
  status

let universe_variances env sigma ?typ body =
  let status = init_status env ~position:InTerm sigma in
  Inf.inferred (universe_variances_body_ty env sigma status ?typ body)

let universe_variances_constr env sigma ?typ body =
  let status = init_status env sigma in
  let status = Option.fold_left (compute_variances_type_constr env sigma) status typ in
  let status = compute_variances_body_constr env sigma status body in
  Inf.inferred status

let finalize sigma status =
  Evd.set_variances sigma (Inf.inferred status)

let register_universe_variances_of env sigma ?typ body =
  let status = init_status env ~position:InTerm sigma in
  let status = universe_variances_body_ty env sigma status ?typ body in
  finalize sigma status

let register_universe_variances_of_constr env sigma ?typ body =
  let status = universe_variances_constr env sigma ?typ body in
  Evd.set_variances sigma status

let register_universe_variances_of_type env sigma ?(cumul_pb=Cumul) typ =
  let status = init_status env sigma in
  let status = compute_variances_type env sigma status ~cumul_pb typ in
  debug Pp.(fun () -> Inf.pr (Termops.pr_evd_level sigma) status ++ fnl () ++
    str "Computed from type " ++ Termops.Internal.print_constr_env env sigma typ);
  finalize sigma status

let register_universe_variances_of_undefined env sigma =
  let status = init_status env sigma in
  let fold ev evi status =
    let env = Evd.evar_env env evi in
    let ty = Evd.evar_concl evi in
    compute_variances env sigma status Position.InType (Conv, Cumul) ty
  in
  let status = Evd.fold_undefined fold sigma status in
  finalize sigma status

let with_zeta env =
  (Environ.typing_flags env).Declarations.cumulativity_zeta

(* Infers the constructors or fields of a block of inductives with [f], in [env_ar_par] where the
   inductives are below the parameters [params], then makes the universes of their nested
   occurrences invariant (see [InferCumulativity.Inf.infer_nested]) *)
let with_block env_ar_par ~params ~ninds status f =
  let hi = Environ.nb_rel env_ar_par - Context.Rel.length params in
  let status = f (Inf.set_block (hi - ninds, hi) status) in
  try Inf.infer_nested (Inf.set_block (0, 0) status)
  with InferCumulativity.BadVariance (lev, expected, actual) ->
    Type_errors.error_bad_variance env_ar_par ~lev ~expected ~actual

(* Precond: arities should be in arity form *)
let register_universe_variances_of_inductive env sigma ~udecl ~cumulative ~params ~arities ~constructors =
  let status = init_status env ~udecl sigma in
  let status =
    if with_zeta env then
      let params = EConstr.Vars.smash_rel_context params in
      compute_variances_context env sigma status params
    else compute_variances_context env sigma ~on_lets:true status params
  in
  let paramlen = Context.Rel.nhyps params in
  let status = List.fold_left (compute_variances_type ~on_lets:true ~let_types:true ~params:false ~ctx_position:(fun i -> InBinder (i + paramlen)) env sigma) status arities in
  let status = with_block env ~params ~ninds:(List.length arities) status (fun status ->
    List.fold_left (fun status (_nas, tys) ->
      List.fold_left (fun status ty ->
        compute_variances_type env sigma ~on_lets:true ~let_types:true status ~position:InTerm ~ctx_position:(fun _ -> InTerm) ~ctx_cumul_pb:Cumul ~ctx_typing_pb:Conv ty) status tys) status constructors)
  in
  finalize sigma status

let register_universe_variances_of_record env sigma ~env_ar_pars ~params ~fields ~types =
  let status = init_status env sigma in
  let status = compute_variances_context env sigma ~on_lets:true status params in
  let paramlen = Context.Rel.length params in
  let status = List.fold_left (compute_variances_type ~params:false ~ctx_position:(fun i -> InBinder (i + paramlen)) env sigma) status types in
  let status = with_block env_ar_pars ~params ~ninds:(List.length types) status (fun status ->
    List.fold_left (compute_variances_context env_ar_pars sigma ~on_lets:true ~let_types:true ~position:(fun _ -> InTerm) ~cumul_pb:Cumul ~typing_pb:Conv) status fields)
  in
  finalize sigma status

(* The variances of the definitions of a block of (co)fixpoints, as the kernel infers them on their
   types and bodies (InferCumulativity.infer_definition) *)
let register_universe_variances_of_fix env sigma ~cofix types bodies =
  let status = init_status env sigma in
  let infer_one status typ body =
    let status = compute_variances_type env sigma status typ in
    Option.iter (fun b -> debug Pp.(fun () -> str"register_universe_variances_of_fix, body: " ++ Termops.Internal.print_constr_env env sigma b)) body;
    if cofix then
      (* A cofixpoint is inferred as any term: its type annotations and bodies are compared by
         conversion *)
      let status = compute_variances env sigma status Position.InTerm (Conv, Cumul) typ in
      Option.fold_left (fun status b -> compute_variances env sigma status Position.InTerm (Conv, Cumul) b) status body
    else
      (* A fixpoint body is inferred as in InferCumulativity.infer_body: the binders of its type and
         of its body are fixpoint binders, its codomain and body are compared by conversion *)
      let fix_binder i = Position.InTopFixBinder i in
      let status = compute_variances_type env sigma ~ctx_position:fix_binder ~cumul_pb:Conv ~typing_pb:Cumul status typ in
      Option.fold_left (fun status b ->
          compute_variances_body env sigma ~ctx_position:fix_binder ~ctx_cumul_pb:Conv ~term_cumul_pb:Conv ~cumul_pb:Cumul status b)
        status body
  in
  let status = List.fold_left2 infer_one status types bodies in
  debug Pp.(fun () -> str"register_universe_variances_of_fix finished with: " ++ Inf.pr Level.raw_pr status);
  finalize sigma status

let register_universe_variances_of_proofs env sigma proofs =
  debug Pp.(fun () -> str"register_universe_variances_of_proofs");
  let status = init_status env sigma in
  let status = List.fold_left (fun status (body, typ) ->
    let status = compute_variances_body_constr env sigma status body in
    compute_variances_type_constr env sigma status typ) status proofs in
  finalize sigma status

let register_universe_variances_of_eproofs env sigma proofs =
  debug Pp.(fun () -> str"register_universe_variances_of_proofs");
  let status = init_status env sigma in
  let status = List.fold_left (fun status (body, typ) ->
    let status = compute_variances_body env sigma status body in
    compute_variances_type env sigma status typ) status proofs in
  finalize sigma status

let register_universe_variances_of_proof_statements env sigma proofs =
  let status = init_status env sigma in
  let status = List.fold_left (fun status typ ->
    compute_variances_type env sigma status typ) status proofs in
  finalize sigma status

let register_universe_variances_of_partial_proofs env sigma proofs =
  let status = init_status env sigma in
  let status = List.fold_left (fun status body ->
    compute_variances_body env sigma status body) status proofs in
  finalize sigma status

let register_universe_variances_of_named_context env sigma ~as_types ?(cumul_pb=Conv) ctx =
  let status = init_status env sigma in
  let fold_binder i binder (env, status) =
    let open Context.Named.Declaration in
    let status =
      if as_types then
        let status = compute_variances_type env sigma status (get_type binder) in
        Option.fold_left (compute_variances_body env sigma) status (get_value binder)
      else
        let status = compute_variances env sigma status (InBinder i) (Conv, cumul_pb) (get_type binder) in
        let status = Option.cata (compute_variances env sigma status (InBinder i) (Conv, cumul_pb)) status (get_value binder) in
        (* With [Universe Minimization Compat], as for the type of a declaration (see
           [compute_variances_type_constr]), the universes occurring in the type of a variable,
           even ones the inference reduces away, e.g. [u] in [G : FreeCat@{v u} S ⟶ P], are not
           set to [Set] as if they occurred nowhere *)
        if UnivMinim.get_compat_minimization () then
          Inf.add_irrelevant_type_occurrences
            (Vars.universes_of_constr (EConstr.to_constr sigma (get_type binder))) status
        else status
    in
    (EConstr.push_named Environ.ProofVar binder env, status)
  in
  let _env, status = CList.fold_right_i fold_binder 0 ctx (env, status) in
  debug Pp.(fun () -> str"Variances in named context: " ++ Inf.pr (Termops.pr_evd_level sigma) status);
  finalize sigma status
