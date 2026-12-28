(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* Created by Jacek Chrzaszcz, Aug 2002 as part of the implementation of
   the Coq module system *)

(* This module provides the main functions for type-checking module
   declarations *)

open Util
open Names
open Declarations
open Mod_declarations
open Entries
open Environ
open Modops
open Mod_subst

let rec mp_from_mexpr = function
  | MEident mp -> mp
  | MEapply (expr,_) -> mp_from_mexpr expr
  | MEwith (expr,_) -> mp_from_mexpr expr

let is_modular = function
  | SFBmodule _ | SFBmodtype _ -> true
  | SFBconst _ | SFBmind _ | SFBrules _ -> false

(** Split a [structure_body] at some label corresponding to
    a modular definition or not. *)

let split_struc k m struc =
  let rec split rev_before = function
    | [] -> raise Not_found
    | (k',b)::after when Id.equal k k' && (is_modular b) == (m : bool) ->
      List.rev rev_before,b,after
    | h::tail -> split (h::rev_before) tail
  in split [] struc

let discr_resolver mp (mb:module_body) = match infer_delta mp mb with
  | Some delta -> delta
  | None -> empty_delta_resolver mp

let infer_gen_conv state env c1 c2 =
  Conversion.generic_conv Conversion.CONV ~l2r:false TransparentState.full env state c1 c2

let infer_gen_conv_leq state env c1 c2 =
  Conversion.generic_conv Conversion.CUMUL ~l2r:false TransparentState.full env state c1 c2

type with_body = {
  w_def : Constr.t;
  w_univs : universes;
  w_bytecode : Vmlibrary.indirect_code;
}

let rec check_with_def (cst, ustate) env struc (idl, wth) mp =
  let lab,idl = match idl with
    | [] -> assert false
    | id::idl -> id, idl
  in
  let error why = error_incorrect_with_constraint lab why in
  try
    let modular = not (List.is_empty idl) in
    let before,spec,after = split_struc lab modular struc in
    let env' = Modops.add_structure mp before env in
    if List.is_empty idl then
      (* Toplevel definition *)
      let cb = match spec with
        | SFBconst cb -> cb
        | _ -> error_not_a_constant lab
      in
      (* In the spirit of subtyping.check_constant, we accept
         any implementations of parameters and opaque terms,
         as long as they have the right type *)
      let (univs, typ), ctx' =
        match cb.const_universes, wth.w_univs with
        | Monomorphic, Monomorphic ->
          let error_univ_mismatch env t1 t2 = function
            | Conversion.Univ err -> error (WithSignatureMismatch (IncompatibleUniverses { err; env; t1; t2 }))
            | Conversion.Qual err -> error (WithSignatureMismatch (IncompatibleQualities { err; env; t1; t2 }))
          in
          let j = Typeops.infer env' wth.w_def in
          begin match cb.const_body with
          | Undef _ | OpaqueDef _ ->
            let typ = cb.const_type in
            begin match infer_gen_conv_leq (cst, ustate) env' j.uj_type typ with
            | Result.Ok cst -> (cb.const_universes, cb.const_type), cst
            | Result.Error None -> error (WithSignatureMismatch (NotConvertibleTypeField (env', j.uj_type, typ)))
            | Result.Error (Some e) -> error_univ_mismatch env' j.uj_type typ e
            end
          | Def c' ->
            begin match infer_gen_conv (cst, ustate) env' wth.w_def c' with
            | Result.Ok cst -> (cb.const_universes, cb.const_type), cst
            | Result.Error None -> error (WithSignatureMismatch (NotConvertibleBodyField (Some (env', wth.w_def, c'))))
            | Result.Error (Some e) -> error_univ_mismatch env' wth.w_def c' e
            end
          | Primitive _ -> error WithCannotConstrainPrimitive
          | Symbol _ -> error WithCannotConstrainSymbol
          end
        | Polymorphic uctx, Polymorphic ctx ->
          let () =
            if not (Subtyping.check_polymorphic_universes env uctx ctx) then
              error (WithSignatureMismatch (IncompatibleUnivConstraints { env; got = ctx; expect = uctx }))
          in
          (** Terms are compared in a context with De Bruijn universe indices *)
          let () = check_ucontext (UVars.AbstractContext.repr uctx) env in
          let j =
            (* Use 1. the external environment with 2. the with Definition constraints *)
            let jenv = Environ.push_context ~strict:false (UVars.AbstractContext.repr ctx) env in
            Typeops.infer jenv wth.w_def
          in
          let env' = Environ.push_context ~strict:false (UVars.AbstractContext.repr uctx) env' in
          let () = match cb.const_body with
            | Undef _ | OpaqueDef _ ->
              let typ = cb.const_type in
              begin match Conversion.conv_leq env' j.uj_type typ with
              | Result.Ok () -> ()
              | Result.Error () -> error (WithSignatureMismatch (NotConvertibleTypeField (env', typ, j.uj_type)))
              end
            | Def c' ->
              begin match Conversion.conv env' wth.w_def c' with
              | Result.Ok () -> ()
              | Result.Error () -> error (WithSignatureMismatch (NotConvertibleBodyField (Some (env', wth.w_def, c'))))
              end
            | Primitive _ -> error WithCannotConstrainPrimitive
            | Symbol _ -> error WithCannotConstrainSymbol
          in
          (cb.const_universes, cb.const_type), cst
        | Monomorphic, Polymorphic _ -> error (WithSignatureMismatch (PolymorphicStatusExpected true))
        | Polymorphic _, Monomorphic -> error (WithSignatureMismatch (PolymorphicStatusExpected false))
      in
      (* Here we have two choices for the type of the constant: either pick the
         type T from module constant or the type U from the with Definition
         constant, including their universe constraints. In general, we only
         have U ≤ T, so the corresponding module types will only satisfy
         MU ≤ MT. In some sense MU is minimal and MT maximal, so both are
         canonical. Depending on the context, one may be preferred to the
         other but there is no "best" choice a priori. Some code out there
         depends on picking MT, so we enshrine this decision here. *)
      let cb' =
        { cb with
          const_body = Def wth.w_def;
          const_type = typ;
          const_universes = univs;
          const_body_code = wth.w_bytecode; }
      in
      before@(lab,SFBconst(cb'))::after, ctx'
    else
      (* Definition inside a sub-module *)
      let mb = match spec with
        | SFBmodule mb -> mb
        | _ -> error_not_a_module_label lab
      in
      begin match Mod_declarations.mod_expr mb with
        | Abstract ->
          let struc = Modops.destr_nofunctor (MPdot (mp,lab)) (mod_type mb) in
          let struc', cst =
            check_with_def (cst, ustate) env' struc (idl, wth) (MPdot(mp,lab))
          in
          let mb' = replace_module_body struc' mb in
          before@(lab,SFBmodule mb')::after, cst
        | _ -> error_abstract_module_expected lab
      end
  with
  | Not_found -> error_no_such_label lab mp

(* [mp] is the ambient modpath of [struc],
   [new_mp] is the path of the module to replace [idl] with *)
let rec check_with_mod (cst, ustate) env struc (idl,new_mp) mp =
  let lab,idl = match idl with
    | [] -> assert false
    | id::idl -> id, idl
  in
  try
    let before,spec,after = split_struc lab true struc in
    let env' = Modops.add_structure mp before env in
    let old = match spec with
      | SFBmodule mb -> mb
      | _ -> error_not_a_module_label lab
    in
    if List.is_empty idl then
      (* Toplevel module definition *)
      let new_mb = lookup_module new_mp env in
      let cst = match Mod_declarations.mod_expr old with
        | Abstract ->
          let mtb_old = module_type_of_module old in
          let cst = Subtyping.check_subtypes (cst, ustate) env' new_mp (MPdot (mp, lab)) mtb_old in
          cst
        | _ -> error_abstract_module_expected lab
      in
      let mp' = MPdot (mp,lab) in
      let new_mb = strengthen_and_subst_module_body new_mp new_mb mp' false in
      (** TODO: check this is fine when new_mb is a functor *)
      let new_mb' = strengthen_module_body ~src:new_mp (mod_type new_mb) new_mb in
      let subreso = discr_resolver mp' new_mb in
      (* we propagate the new equality in the rest of the signature
         with the identity substitution accompanied by the new resolver*)
      let id_subst = map_mp mp' mp' subreso in
      let new_after = subst_structure id_subst mp after in
      before @ (lab, SFBmodule new_mb') :: new_after,
      cst
    else
      (* Module definition of a sub-module *)
      let mp' = MPdot (mp,lab) in
      let old = match spec with
        | SFBmodule msb -> msb
        | _ -> error_not_a_module_label lab
      in
      begin match Mod_declarations.mod_expr old with
      | Abstract ->
        let struc = destr_nofunctor mp' (mod_type old) in
        let struc', cst =
          check_with_mod (cst, ustate) env' struc (idl,new_mp) mp'
        in
        let new_mb = replace_module_body struc' old in
        let reso' = discr_resolver mp' new_mb in
        let id_subst = map_mp mp' mp' reso' in
        let new_after = subst_structure id_subst mp after in
        before @ (lab, SFBmodule new_mb) :: new_after, cst
      | _ -> error_abstract_module_expected lab
      end
  with
  | Not_found -> error_no_such_label lab mp

type 'a vm_handler = { vm_handler : env -> universes -> Constr.t -> 'a -> 'a * Vmlibrary.indirect_code }
type 'a vm_state = 'a * 'a vm_handler

let check_with ustate vmstate env mp (sign,cst,vm) = function
  | WithDef(idl, (c, ctx)) ->
    let struc = destr_nofunctor mp sign in
    let univs = match ctx with None -> Monomorphic | Some uctx -> Polymorphic uctx in
    let vm, bcode = vmstate.vm_handler env univs c vm in
    let body = { w_def = c; w_univs = univs; w_bytecode = bcode } in
    let struc', cst = check_with_def (cst, ustate) env struc (idl, body) mp in
    NoFunctor struc', cst, vm
  | WithMod(idl,new_mp) ->
    let struc = destr_nofunctor mp sign in
    let struc', cst = check_with_mod (cst, ustate) env struc (idl, new_mp) mp in
    NoFunctor struc', cst, vm

let check_with_alg ustate vmstate env mp (sign, cst, vm) wd =
  let struc, cst, vm = check_with ustate vmstate env mp (sign, cst, vm) wd in
  struc, cst, vm


(** {6 Guard rechecking after functor application} *)

(* Guard checking is not stable by conversion, while module subtyping only
   checks that a transparent definition of a functor parameter is implemented
   by a convertible body. The body of a functor is guard-checked with the
   definitions of its parameter, so substituting an implementation whose
   definitions differ syntactically may produce unguarded (co)fixpoints (see
   #23078). When that happens we re-run the guard checker on the substituted
   signature, as [rocqchk] does when it re-checks constant bodies. *)

let rec check_constr_guards env c =
  let open Constr in
  let () = match kind c with
    | Fix fix -> Inductive.check_fix env fix
    | CoFix cofix -> Inductive.check_cofix env cofix
    | Rel _ | Var _ | Meta _ | Evar _ | Sort _ | Cast _ | Prod _ | Lambda _
    | LetIn _ | App _ | Const _ | Ind _ | Construct _ | Case _ | Proj _
    | Int _ | Float _ | String _ | Array _ -> ()
  in
  match kind c with
  | Rel _ | Var _ | Meta _ | Evar _ | Sort _ | Const _ | Ind _ | Construct _
  | Int _ | Float _ | String _ -> ()
  | Cast (c, _, t) ->
    check_constr_guards env c;
    check_constr_guards env t
  | Prod (na, t, b) | Lambda (na, t, b) ->
    check_constr_guards env t;
    check_constr_guards (Environ.push_rel (Context.Rel.Declaration.LocalAssum (na, t)) env) b
  | LetIn (na, b, t, c) ->
    check_constr_guards env b;
    check_constr_guards env t;
    check_constr_guards (Environ.push_rel (Context.Rel.Declaration.LocalDef (na, b, t)) env) c
  | App (f, args) ->
    check_constr_guards env f;
    Array.iter (check_constr_guards env) args
  | Proj (_, _, c) -> check_constr_guards env c
  | Case _ ->
    let ((_, _, params, _, iv, scrut, _) as case) = destCase c in
    Array.iter (check_constr_guards env) params;
    let () = match iv with
      | NoInvert -> ()
      | CaseInvert { indices } -> Array.iter (check_constr_guards env) indices
    in
    check_constr_guards env scrut;
    (* Expanded branches and return clause carry their binders as lambdas. *)
    let _, (p, _), _, _, brs = Inductive.expand_case env case in
    check_constr_guards env p;
    Array.iter (check_constr_guards env) brs
  | Fix (_, recdef) | CoFix (_, recdef) ->
    let _, types, bodies = recdef in
    Array.iter (check_constr_guards env) types;
    let env = Environ.push_rec_types recdef env in
    Array.iter (check_constr_guards env) bodies
  | Array (_, t, def, ty) ->
    Array.iter (check_constr_guards env) t;
    check_constr_guards env def;
    check_constr_guards env ty

let check_rel_context_guards env ctx =
  let open Context.Rel.Declaration in
  ignore (List.fold_right (fun d env ->
      let () = match d with
        | LocalAssum (_, t) -> check_constr_guards env t
        | LocalDef (_, b, t) -> check_constr_guards env b; check_constr_guards env t
      in
      Environ.push_rel d env)
    ctx env)

let push_universes env = function
  | Monomorphic -> env
  | Polymorphic auctx -> Environ.push_context ~strict:false (UVars.AbstractContext.repr auctx) env

let check_constant_guards env cb =
  let env = push_universes env cb.const_universes in
  let env = Environ.set_typing_flags cb.const_typing_flags env in
  let () = check_constr_guards env cb.const_type in
  match cb.const_body with
  | Def c -> check_constr_guards env c
  (* Opaque bodies are stored outside the kernel: [rocqchk] rechecks them. *)
  | OpaqueDef _ | Undef _ | Primitive _ | Symbol _ -> ()

let check_mind_guards env mib =
  let env = push_universes env mib.mind_universes in
  let env = Environ.set_typing_flags mib.mind_typing_flags env in
  let () = check_rel_context_guards env mib.mind_params_ctxt in
  Array.iter (fun oib ->
      check_rel_context_guards env oib.mind_arity_ctxt;
      Array.iter (check_constr_guards env) oib.mind_user_lc)
    mib.mind_packets

let rec check_signature_guards env mp = function
  | NoFunctor struc -> check_structure_guards env mp struc
  | MoreFunctor (mbid, mtb, body) ->
    let () = check_signature_guards env (MPbound mbid) (mod_type mtb) in
    let env = Modops.add_module_parameter mbid mtb env in
    check_signature_guards env mp body

and check_structure_guards env mp struc =
  (* Fields are added as we go, so that later bodies can unfold them. *)
  let check_field env (l, field) =
    let mp' = MPdot (mp, l) in
    let () = match field with
      | SFBconst cb -> check_constant_guards env cb
      | SFBmind mib -> check_mind_guards env mib
      | SFBrules rrb ->
        List.iter (fun (_, rr) ->
            let env = push_universes env (Polymorphic rr.auctx) in
            check_constr_guards env rr.rhs)
          rrb.rewrules_rules
      | SFBmodule mb -> check_signature_guards env mp' (mod_type mb)
      | SFBmodtype mtb -> check_signature_guards env mp' (mod_type mtb)
    in
    Modops.add_structure mp [l, field] env
  in
  ignore (List.fold_left check_field env struc)

let rec translate_apply_gen ustate env inl mp subst (sign, cst, changed) args = match args with
| [] ->
  let sign = subst_signature subst mp sign in
  let () = if changed then check_signature_guards env mp sign in
  (sign, cst)
| mp1 :: args ->
  let farg_id, farg_b, sign = destr_functor sign in
  let farg_b =
    if is_empty_subst subst then farg_b
    else subst_modtype subst_codom subst (MPbound farg_id) farg_b
  in
  let cst, changed' = Subtyping.check_subtypes_gen (cst, ustate) env mp1 (MPbound farg_id) farg_b in
  let mp_delta = discr_resolver mp1 (lookup_module mp1 env) in
  let mp_delta = inline_delta_resolver env inl mp1 farg_b (start_inline_delta_resolver mp_delta) in
  let nsubst = map_mbid farg_id mp1 mp_delta in
  let subst = join subst nsubst in
  translate_apply_gen ustate env inl mp subst (sign, cst, changed || changed') args

let translate_apply ustate env inl mp subst (sign, cst) args =
  translate_apply_gen ustate env inl mp subst (sign, cst, false) args

(** Translation of a module struct entry :
    - We translate to a module when a [module_path] is given,
      otherwise to a module type.
    - The first output is the expanded signature
    - The second output is the algebraic expression, kept for the extraction.
*)

let rec decompose_apply accu = function
| MEapply (f, arg) -> decompose_apply (arg :: accu) f
| (MEident _ | MEwith _) as f -> f, accu

let rec translate_mse (cst, ustate) (vm, vmstate) env mpo inl me = match me with
  | MEident mp1 ->
    let sign = match mpo with
      | Some mp ->
        let mb = strengthen_and_subst_module_body mp1 (lookup_module mp1 env) mp false in
        mod_type mb
      | None ->
        (* Keep the inlining declarations of [mp1]: they are part of the module
           type being elaborated. *)
        let mt = lookup_modtype mp1 env in
        mod_type mt
    in
    sign, cst, vm
  | MEapply _ ->
    let fe, args = decompose_apply [] me in
    let (sign, cst, vm) = translate_mse (cst, ustate) (vm, vmstate) env mpo inl fe in
    let mp = match mpo with Some mp -> mp | None -> mp_from_mexpr fe in
    let (sign, cst) = translate_apply ustate env inl mp empty_subst (sign, cst) args in
    (sign, cst, vm)
  | MEwith(me, with_decl) ->
    assert (Option.is_empty mpo); (* No 'with' syntax for modules *)
    let mp = mp_from_mexpr me in
    check_with_alg ustate vmstate env mp (translate_mse (cst, ustate) (vm, vmstate) env None inl me) with_decl

let mk_modtype = Mod_declarations.make_module_type

let rec translate_mse_funct (cst, ustate) (vm, vmstate) env ~is_mod mp inl mse = function
  | [] ->
    let sign,cst,vm = translate_mse (cst, ustate) (vm, vmstate) env (if is_mod then Some mp else None) inl mse in
    let sign =
      if is_mod then sign
      else subst_modtype_signature (mp_from_mexpr mse) mp sign in
    sign, MENoFunctor mse, cst, vm
  | (mbid, ty, ty_inl) :: params ->
    let mp_id = MPbound mbid in
    let mtb, cst, vm = translate_modtype (cst, ustate) (vm, vmstate) env mp_id ty_inl ([],ty) in
    let env' = add_module_parameter mbid mtb env in
    let sign,alg,cst,vm = translate_mse_funct (cst, ustate) (vm, vmstate) env' ~is_mod mp inl mse params in
    let alg' = MEMoreFunctor alg in
    MoreFunctor (mbid, mtb, sign), alg', cst, vm

and translate_modtype state vmstate env mp inl (params,mte) =
  let sign,alg,cst,vm = translate_mse_funct state vmstate env ~is_mod:false mp inl mte params in
  let mtb = mk_modtype sign in
  set_algebraic_type mtb alg, cst, vm

(** [finalize_module] :
    from an already-translated (or interactive) implementation and
    an (optional) signature entry, produces a final [module_body] *)

let finalize_module_alg (cst, ustate) (vm, vmstate) env mp (sign,alg) restype = match restype with
  | None ->
    let impl = match alg with Some e -> Algebraic e | None -> FullStruct in
    let mb = make_module_body sign in
    let mb = set_implementation impl mb in
    mb, cst, vm
  | Some (params_mte,inl) ->
    let res_mtb, cst, vm = translate_modtype (cst, ustate) (vm, vmstate) env mp inl params_mte in
    let auto_mtb =
      Mod_declarations.make_module_body sign
    in
    (* This function is supposed to be called in a state where the current module
       is about to be closed, so all subcomponents of the module are already
       part of the environment. We only need to add the toplevel module entry. *)
    let env = Environ.shallow_add_module mp auto_mtb env in
    let cst = Subtyping.check_subtypes (cst, ustate) env mp mp res_mtb in
    let impl = match alg with
    | Some e -> Algebraic e
    | None ->
      let sign = match sign with
      | NoFunctor s -> s
      | MoreFunctor _ -> assert false (* All non-algebraic callers enforce this *)
      in
      Struct sign
    in
    let mb = module_body_of_type res_mtb in
    let mb = set_implementation impl mb in
    mb,
    (** constraints from module body typing + subtyping + module type. *)
    cst,
    vm

let finalize_module univs vm env mp sign typ =
  finalize_module_alg univs vm env mp (sign, None) typ

let translate_module (cst, ustate) (vm, vmstate) env mp inl = function
  | MType (params,ty) ->
    let mtb, cst, vm = translate_modtype (cst, ustate) (vm, vmstate) env mp inl (params,ty) in
    (* [Declare Module M : T] inside a module type is a specification, not an
       implementation: an enclosing module type inherits the inlining
       declarations of [T], which the module body itself cannot hold. *)
    (module_body_of_type mtb), cst, vm
  | MExpr (params,mse,oty) ->
    let (sg,alg,cst,vm) = translate_mse_funct (cst, ustate) (vm, vmstate) env ~is_mod:true mp inl mse params in
    let restype = Option.map (fun ty -> ((params,ty),inl)) oty in
    (* finalize_module_alg expects the subcomponents to be part of the environment *)
    let env = match sg with
    | NoFunctor struc -> Modops.add_structure mp struc env
    | MoreFunctor _ -> env
    in
    let mb, cst, vm =
      finalize_module_alg (cst, ustate) (vm, vmstate) env mp (sg,Some alg) restype
    in
    mb, cst, vm

(** We now forbid any Include of functors with restricted signatures.
    Otherwise, we could end with the creation of undesired axioms
    (see #3746). Note that restricted non-functorized modules are ok,
    thanks to strengthening. *)

let rec unfunct env = function
| NoFunctor me -> env, me
| MoreFunctor (mbid, mtb, me) ->
  let env = Modops.add_module_parameter mbid mtb env in
  unfunct env me

let rec forbid_incl_signed_functor env = function
  | MEapply(fe,_) -> forbid_incl_signed_functor env fe
  | MEwith _ -> assert false (* No 'with' syntax for modules *)
  | MEident mp1 ->
    let mb = lookup_module mp1 env in
    match mod_type mb, mod_type_alg mb, Mod_declarations.mod_expr mb with
    | MoreFunctor _, Some _, _ ->
      (* functor + restricted signature = error *)
      error_include_restricted_functor mp1
    | MoreFunctor _ as sign, None, Algebraic me ->
      (* functor, no signature yet, a definition which may be restricted *)
      let me = annotate_module_expression me sign in
      let env, me = unfunct env me in
      forbid_incl_signed_functor env me
    | _ -> ()

(* An [Include] must never make the includer the key of a delta-equivalence,
   it is not the module it includes. *)
let translate_mse_include_module (cst, ustate) (vm, _vmstate) env mp inl = function
  | MEident mp1 ->
    let mb = lookup_module mp1 env in
    begin match mod_type mb with
    | NoFunctor _ ->
      (* A module of the environment: strengthen it and copy its fields. *)
      let mb = strengthen_and_subst_module_body mp1 mb mp true in
      let sign = clean_bounded_mod_expr (mod_type mb) in
      sign, None, cst, vm
    | MoreFunctor _ ->
      (* [Include Self]: the parameters of [mp1] are instantiated with the
         module being built, which only that module's own declaration can do.
         We let the caller copy the fields once it has instantiated them. *)
      let sign = clean_bounded_mod_expr (mod_type mb) in
      sign, Some mp1, cst, vm
    end
  | MEapply _ as me ->
    let fe, args = decompose_apply [] me in
    let mp_f = mp_from_mexpr fe in
    let mb_f = lookup_module mp_f env in
    let (sign, cst) =
      translate_apply ustate env inl mp_f empty_subst (mod_type mb_f, cst) args
    in
    (* The application stays at [mp_f]. *)
    let sign = clean_bounded_mod_expr sign in
    sign, Some mp_f, cst, vm
  | MEwith _ -> assert false (* No 'with' syntax for modules *)

let translate_mse_include is_mod (cst, ustate) (vm, vmstate) env mp self inl me =
  let sign, origin, cst, vm =
    if is_mod then
      let () = forbid_incl_signed_functor env me in
      translate_mse_include_module (cst, ustate) (vm, vmstate) env mp inl me
    else
      let mtb, cst, vm = translate_modtype (cst, ustate) (vm, vmstate) env mp inl ([],me) in
      let sign = clean_bounded_mod_expr (mod_type mtb) in
      sign, None, cst, vm
  in
  (* The fields of [self] are already in [env], only [mp] itself is missing. *)
  let env_self = Environ.shallow_add_module mp self env in
  let self_reso = discr_resolver mp self in
  let rec instantiate sign reso cst changed = match sign with
  | MoreFunctor (mbid, mtb, str) ->
    let cst, changed' = Subtyping.check_subtypes_gen (cst, ustate) env_self mp (MPbound mbid) mtb in
    let delta = inline_delta_resolver env inl mp mtb (start_inline_delta_resolver self_reso) in
    let subst = map_mbid mbid mp delta in
    let reso = subst_codom_delta_resolver subst reso in
    instantiate (subst_signature subst mp str) reso cst (changed || changed')
  | NoFunctor str ->
    let () = if changed then check_structure_guards env_self mp str in
    str, reso, cst
  in
  let str, reso, cst = instantiate sign (infer_functor_delta mp (make_module_type sign)) cst false in
  (* Copy the fields of transient functor applications *)
  let str = match origin with
  | None -> str
  | Some mp_f ->
    let str = include_applied_structure mp_f str reso mp in
    str
  in
  let () = assert (not (mp_is_alias reso mp)) in
  str, reso, cst, vm
