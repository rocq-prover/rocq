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

(* This module checks subtyping of module types *)

(*i*)
open Names
open UVars
open Util
open Constr
open Declarations
open Mod_declarations
open Declareops
open Conversion
open Inductive
open Modops
open Context
open Mod_subst
(*i*)

(* This local type is used to subtype a constant with a constructor or
   an inductive type. It can also be useful to allow reorderings in
   inductive types *)
type namedobject =
  | Constant of constant_body
  | IndType of inductive * mutual_inductive_body
  | IndConstr of constructor * mutual_inductive_body
  | Rules

type namedmodule =
  | Module of module_body
  | Modtype of module_type_body

(* adds above information about one mutual inductive: all types and
   constructors *)

let add_mib_nameobjects mp l mib map =
  let ind = MutInd.make2 mp l in
  let add_mip_nameobjects j oib map =
    let ip = (ind,j) in
    let map =
      Array.fold_right_i
      (fun i id map ->
        Id.Map.add id (IndConstr((ip,i+1), mib)) map)
      oib.mind_consnames
      map
    in
      Id.Map.add oib.mind_typename (IndType (ip, mib)) map
  in
  Array.fold_right_i add_mip_nameobjects mib.mind_packets map


(* creates (namedobject/namedmodule) map for the whole signature *)

type labmap = { objs : namedobject Id.Map.t; mods : namedmodule Id.Map.t }

let empty_labmap = { objs = Id.Map.empty; mods = Id.Map.empty }

let get_obj mp map l =
  try Id.Map.find l map.objs
  with Not_found -> error_no_such_label_sub l (ModPath.to_string mp)

let get_mod mp map l =
  try Id.Map.find l map.mods
  with Not_found -> error_no_such_label_sub l (ModPath.to_string mp)

let make_labmap mp list =
  let add_one (l,e) map =
   match e with
    | SFBconst cb -> { map with objs = Id.Map.add l (Constant cb) map.objs }
    | SFBrules _ -> { map with objs = Id.Map.add l Rules map.objs }
    | SFBmind mib -> { map with objs = add_mib_nameobjects mp l mib map.objs }
    | SFBmodule mb -> { map with mods = Id.Map.add l (Module mb) map.mods }
    | SFBmodtype mtb -> { map with mods = Id.Map.add l (Modtype mtb) map.mods }
  in
  CList.fold_right add_one list empty_labmap

let check_conv_error error why state poly pb env a1 a2 =
  if poly then match Conversion.default_conv pb env a1 a2 with
  | Result.Ok () -> fst state
  | Result.Error () ->  error (IncompatiblePolymorphism (env, a1, a2))
  else match Conversion.generic_conv pb ~l2r:false TransparentState.full env state a1 a2 with
  | Result.Ok state -> state
  | Result.Error None -> error why
  | Result.Error (Some (Univ e)) -> error (IncompatibleUniverses { err = e; env; t1 = a1; t2 = a2 })
  | Result.Error (Some (Qual e)) -> error (IncompatibleQualities { err = e; env; t1 = a1; t2 = a2 })

let clear_term_variances vs =
  let open VarianceOccurrence in
  UVars.Variances.(make (Array.map (fun vocc -> { vocc with in_term = None }) (repr vs)))
let clear_type_variances vs =
  let open Variance in
  let open VariancePair in
  let open VarianceOccurrence in
  let clear_typing vopt = Option.map (fun v -> { v with typing_variance = Irrelevant }) vopt in
  let clear_binders_typing (vopt, occ) = clear_typing vopt, occ in
  UVars.Variances.(make (Array.map (fun vocc -> { vocc with
    in_binders = clear_binders_typing vocc.in_binders;
    in_topfix_binders = clear_binders_typing vocc.in_topfix_binders;
    in_term = clear_typing vocc.in_term; in_type = None }) (repr vs)))

let check_variance error env ~term_variances v1 v2 =
  match v1, v2 with
  | None, None -> env
  | Some v1, Some v2 ->
    let v1 = if term_variances then v1 else clear_term_variances v1 in
    (* We do not care about variances in the type, used only for type inference purposes *)
    let v1 = clear_type_variances v1 and v2 = clear_type_variances v2 in
    if not (Variances.le v1 v2) then
      error (IncompatibleVariance { got = v1; expect = v2 })
    else env
  | None, Some _ -> error (CumulativeStatusExpected true)
  | Some _, None -> env (* A cumulative definition can implement a non-cumulative definition *)

(** Subtyping of polymorphic contexts *)

let check_polymorphic_universes env ctxT ctx =
  if not @@ eq_sizes (AbstractContext.size ctxT) (AbstractContext.size ctx) then false
  else
    let uctxT = AbstractContext.repr ctxT in
    let () = Environ.check_ucontext uctxT env in
    let env = Environ.push_context ~strict:false uctxT env in
    let qcst, ucst = UContext.constraints (AbstractContext.repr ctx) in
    UGraph.check_constraints ucst (Environ.universes env) &&
    QGraph.check_constraints qcst (Environ.qualities env)

let check_universes error env ~term_variances u1 u2 =
  match u1, u2 with
  | (auctx1, variances1), (auctx2, variances2) ->
    if not (check_polymorphic_universes env auctx2 auctx1) then
      error (IncompatibleUnivConstraints { env; got = auctx1; expect = auctx2; } )
    else
      let () = Environ.check_ucontext (UVars.AbstractContext.repr auctx2) env in
      let env = check_variance error env ~term_variances variances1 variances2 in
      let env = Environ.push_context ~strict:false (UVars.AbstractContext.repr auctx2) env in
      env

let check_ind_universes error env ~term_variances u1 u2 =
  match u1, u2 with
  | Template _u1, Template _u2 -> (* !!!! FIXME !!!! *) env
  | Polymorphic u1, Polymorphic u2 -> check_universes error env ~term_variances u1 u2
  | Template _, Polymorphic _ -> error (PolymorphicStatusExpected true)
  | Polymorphic _, Template _ -> error (PolymorphicStatusExpected false)

let _check_template error _env t1 t2 = match t1, t2 with
| None, None | Some _, Some _ -> ()
| None, Some _ -> error (TemplateStatusExpected true)
| Some _, None -> error (TemplateStatusExpected false)

(* let check_variance error v1 v2 =
  match v1, v2 with
  | None, None -> ()
  | Some v1, Some v2 ->
    if not (Array.for_all2 Variance.check_subtype v2 v1) then
      error IncompatibleVariance
  | None, Some _ -> error (CumulativeStatusExpected true)
  | Some _, None -> error (CumulativeStatusExpected false) *)

let check_recursivity r1 r2 = match r1, r2 with
| Finite, Finite | BiFinite, BiFinite | CoFinite, CoFinite -> true
| (Finite | BiFinite | CoFinite), _ -> false

let check_private error p1 p2 =
  if Option.equal Bool.equal p1 p2 then ()
  else error (PrivateStatusExpected p2)

let check_primitive error p1 p2 = match p1, p2 with
| (NotRecord | FakeRecord), (NotRecord | FakeRecord) -> ()
| PrimRecord _, PrimRecord _ -> ()
| PrimRecord _, (NotRecord | FakeRecord) -> error (RecordFieldExpected false)
| (NotRecord | FakeRecord), PrimRecord _ -> error (RecordFieldExpected true)

let squash_info_equal s1 s2 = match s1, s2 with
  | AlwaysSquashed, AlwaysSquashed -> true
  | SometimesSquashed s1, SometimesSquashed s2 -> Sorts.Quality.Set.equal s1 s2
  | (AlwaysSquashed | SometimesSquashed _), _ -> false

(* for now we do not allow reorderings *)

let check_inductive (cst, ustate) trace env mp1 l info1 mp2 mib2 subst1 subst2 =
  let kn1 = KerName.make mp1 l in
  let kn2 = KerName.make mp2 l in
  let error why = error_signature_mismatch trace l why in
  let mib1 =
    match info1 with
      | IndType ((_,0), mib) -> Declareops.subst_mind_body subst1 mib
      | _ -> error (InductiveFieldExpected mib2)
  in
  let poly = inductive_is_polymorphic mib1 in
  let check_conv why cst pb = check_conv_error error why (cst, ustate) poly pb in

  let check_rel_ctx err env cst ctx1 ctx2 =
    let () = if not (List.same_length ctx1 ctx2) then error err in
    List.fold_right2 (fun d1 d2 (env, cst) ->
        let open Context.Rel.Declaration in
        match d1, d2 with
        | LocalAssum (_, t1), LocalAssum (_, t2) ->
          let cst = check_conv err cst CONV env t1 t2 in
          Environ.push_rel d1 env, cst
        | LocalDef (_, b1, t1), LocalDef (_, b2, t2) ->
          let cst = check_conv err cst CONV env t1 t2 in
          let cst = check_conv err cst CONV env b1 b2 in
          Environ.push_rel d1 env, cst
        | (LocalAssum _ | LocalDef _), _ -> error err)
      ctx1 ctx2 (env, cst)
  in

  let () = check_private error mib1.mind_private mib2.mind_private in
  let env = check_ind_universes error env ~term_variances:true mib1.mind_universes mib2.mind_universes in
  let inst = make_abstract_instance (Declareops.inductive_polymorphic_context mib1) in
  let mib2 =  Declareops.subst_mind_body subst2 mib2 in
  let check_inductive_type ~is_ctor cst name t1 t2 =
    let err = if is_ctor then NotConvertibleConstructorField (name, Some (env, t1, t2))
      else NotConvertibleInductiveField (name, Some (env, t1, t2))
    in
    let ctx1, o1 = Term.decompose_prod_decls t1 in
    let ctx2, o2 = Term.decompose_prod_decls t2 in
    let env, cst = check_rel_ctx err env cst ctx1 ctx2 in
    let pb = if is_ctor then CONV else CUMUL in
    check_conv err cst pb env o1 o2
  in

  let check_packet cst p1 p2 =
    let check f test why = let fp2 = f p2 in if not (test (f p1) fp2) then error (why fp2) in
      if not (Array.equal Id.equal p1.mind_consnames p2.mind_consnames) then
        error (NotSameConstructorNamesField (p1.mind_consnames, p2.mind_consnames));
      if not (Id.equal p1.mind_typename p2.mind_typename) then
        error (NotSameInductiveNameInBlockField (p1.mind_typename, p2.mind_typename));
      check (fun p -> p.mind_squashed) (Option.equal squash_info_equal)
        (fun _ -> NotConvertibleInductiveField (p2.mind_typename, None));
      (* nf_lc later *)
      (* nf_arity later *)
      (* user_lc ignored *)
      (* user_arity ignored *)
      check (fun p -> p.mind_nrealargs) Int.equal (fun _ -> NotConvertibleInductiveField (p2.mind_typename, None)); (* How can it fail since the type of inductive are checked below? [HH] *)
      (* listrec ignored *)
      (* finite done *)
      (* nparams done *)
      (* params_ctxt done because part of the inductive types *)
      let ty1 = type_of_inductive ((mib1, p1), inst) in
      let ty2 = type_of_inductive ((mib2, p2), inst) in
      let cst = check_inductive_type ~is_ctor:false cst p2.mind_typename ty1 ty2 in
      (* we check that records and their field names are preserved. *)
      let () = check_primitive error p1.mind_record p2.mind_record in
      if p1.mind_record <> NotRecord then begin
        let rec names_prod_letin t = match kind t with
          | Prod(n,_,t) -> n.binder_name::(names_prod_letin t)
          | LetIn(n,_,_,t) -> n.binder_name::(names_prod_letin t)
          | Cast(t,_,_) -> names_prod_letin t
          | _ -> []
        in
        assert (Int.equal (Array.length p1.mind_user_lc) 1);
        assert (Int.equal (Array.length p2.mind_user_lc) 1);
        let get_proj_names p =
          (* can nparamdecls depend on which mib we look at? *)
          let nparamdecls = List.length mib1.mind_params_ctxt in
          let names = names_prod_letin (p.mind_user_lc.(0)) in
          snd (List.chop nparamdecls names)
        in
        (* p1 is implementation, p2 is signature (expected) *)
        let expected = get_proj_names p2 in
        let got = get_proj_names p1 in
        if not (List.equal Name.equal expected got) then
          error (RecordProjectionsExpected { expected; got });
      end;
      cst
  in
  let mind = MutInd.make1 kn1 in
  let check_cons_types i cst p1 p2 =
    Array.fold_left3 (check_inductive_type ~is_ctor:true)
      cst
      p2.mind_consnames
      (arities_of_constructors ((mind,i), inst) (mib1, p1))
      (arities_of_constructors ((mind,i), inst) (mib2, p2))
  in
  let check f test why = if not (test (f mib1) (f mib2)) then error (why (f mib2)) in
  check (fun mib -> mib.mind_finite) check_recursivity (fun x -> FiniteInductiveFieldExpected x);
  if not (Int.equal (Declareops.mind_ntypes mib1) (Declareops.mind_ntypes mib2)) then
    error (InductiveNumbersFieldExpected { got = Declareops.mind_ntypes mib1; expected = Declareops.mind_ntypes mib2 });
  assert (List.is_empty mib1.mind_hyps && List.is_empty mib2.mind_hyps);
  assert (Array.length mib1.mind_packets >= 1
            && Array.length mib2.mind_packets >= 1);

  (* Check that the parameters are the same (ignoring names).
     It seems like we could accept differences in localdef params, but
     because they can be accessed through a localdef constructor
     argument it would lead to inconsistency. *)
  let cst =
    let ctx1 = mib1.mind_params_ctxt in
    let ctx2 = mib2.mind_params_ctxt in
    let _env, cst = check_rel_ctx
        (InductiveParams { env; got = ctx1; expected = ctx2; })
        env cst ctx1 ctx2
    in
    cst
  in

  let () =
    if not (mib1.mind_nparams_rec >= mib2.mind_nparams_rec) then
      error (InductiveUniformParams { got = mib1.mind_nparams_rec; expected = mib2.mind_nparams_rec })
  in

  let () = match mib2.mind_aliasing with
    | None -> ()
    | Some kn2' ->
      let kn1' = Option.default kn1 mib1.mind_aliasing in
      if not (KerName.equal kn1' kn2') then
        error (NotEqualInductiveAliases
                 (MutInd.make kn1 kn1', MutInd.make (subst_kn subst2 kn2) kn2'))
  in
  (* we first check simple things *)
  let cst =
    Array.fold_left2 check_packet cst mib1.mind_packets mib2.mind_packets
  in
  (* and constructor types in the end *)
  let cst =
    Array.fold_left2_i check_cons_types cst mib1.mind_packets mib2.mind_packets
  in
    cst

let is_def = function Def _ -> true | _ -> false

let check_constant (cst, ustate) trace env l info1 cb2 subst1 subst2 =
  let error why = error_signature_mismatch trace l why in
  let check_conv why cst poly pb = check_conv_error error why (cst, ustate) poly pb in
  let check_type poly cst env t1 t2 =
    let err = NotConvertibleTypeField (env, t1, t2) in
    check_conv err cst poly CUMUL env t1 t2
  in
  match info1 with
    | IndType _ | IndConstr _ | Rules -> error DefinitionFieldExpected
    | Constant cb1 ->
      let () = assert (List.is_empty cb1.const_hyps && List.is_empty cb2.const_hyps) in
      let cb1 = Declareops.subst_const_body subst1 cb1 in
      let cb2 = Declareops.subst_const_body subst2 cb2 in
      (* Start by checking universes *)
      let env = check_universes error env ~term_variances:(is_def cb2.const_body) cb1.const_universes cb2.const_universes in
      let poly = not @@ is_empty_universes cb1.const_universes in
      (* Now check types *)
      let typ1 = cb1.const_type in
      let typ2 = cb2.const_type in
      let cst = check_type poly cst env typ1 typ2 in
      (* Now we check the bodies:
         - A transparent constant can only be implemented by a compatible
           transparent constant.
         - A primitive cannot be implemented.
           (We could try to allow implementing with the same primitive,
            but for some reason we get cb1.const_body = Def,
            without some use case there is no motivation to solve this.)
         - A symbol can be implemented just as a parameter, by any term
           of the right type; rewrite rules are then checked for conversion.
         - In the signature, an opaque is handled just as a parameter:
           anything of the right type can implement it, even if bodies differ.
      *)
      (match cb2.const_body with
       | Undef _ | OpaqueDef _ | Symbol _ -> cst
       | Primitive _ -> error (NotConvertibleBodyField None)
       | Def c2 ->
         (match cb1.const_body with
          | Primitive _ | Undef _ | OpaqueDef _ | Symbol _ -> error (NotConvertibleBodyField None)
          | Def c1 ->
            (* NB: cb1 might have been strengthened and appear as transparent.
               Anyway [check_conv] will handle that afterwards. *)
            check_conv (NotConvertibleBodyField (Some (env, c1, c2))) cst poly CONV env c1 c2))

(* Aliases relate only names with the same label:
   [Mod_subst.add_kn_delta_resolver] asserts it when building resolvers from
   declarations, and substitutions keep it. *)
let same_label user canonical =
  Id.equal (KerName.label user) (KerName.label canonical)

let check_constant_alias env kn cb =
  match cb.const_aliasing with
  | None -> ()
  | Some canonical ->
    let refuse () =
      error_signature_mismatch [] (KerName.label kn) (NotConvertibleBodyField None)
    in
    let () = if not (same_label kn canonical) then refuse () in
    (* Every constant alias that coqc records is on a field that is a [Def]
       after strengthening ([Modops.strengthen_const]), and the copies made
       without strengthening keep that body. *)
    let () = match cb.const_body with
      | Def _ -> ()
      | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ -> refuse ()
    in
    let target = Constant.make1 canonical in
    (* A forged .vo can name a target that is not, or not yet, in the
       environment (including [kn] itself), or a target that is itself an
       alias, not canonical: refuse it instead of failing on an anomaly. *)
    let target_body = match Environ.lookup_constant_opt target env with
      | Some target_body when Option.is_empty target_body.const_aliasing -> target_body
      | Some _ | None -> refuse ()
    in
    (* Strengthening makes the copy of a field that is not a [Def] (an axiom,
       an opaque, a primitive or a symbol) a [Def] of the field's canonical
       constant: check such a target as that [Def]. A [Def] target is checked
       by the conversion of the two bodies. *)
    let target_body =
      match target_body.const_body with
      | Undef _ | OpaqueDef _ | Primitive _ | Symbol _ ->
        let instance =
          make_abstract_instance (constant_polymorphic_context target_body)
        in
        { target_body with const_body = Def (mkConstU (target, instance)) }
      | Def _ -> target_body
    in
    let state = Environ.universes env, Conversion.checked_universes in
    let _ =
      check_constant state [] env (KerName.label kn) (Constant target_body) cb
        empty_subst empty_subst
    in
    ()

let check_inductive_alias env kn mib =
  match mib.mind_aliasing with
  | None -> ()
  | Some canonical ->
    let target = MutInd.make1 canonical in
    let refuse () =
      error_signature_mismatch [] (KerName.label kn)
        (NotEqualInductiveAliases (MutInd.make kn canonical, target))
    in
    let () =
      if not (same_label kn canonical && Environ.mem_mind target env) then refuse ()
    in
    let target_body = Environ.lookup_mind target env in
    (* As for constants, refuse a target that is itself an alias. *)
    let () = if not (Option.is_empty target_body.mind_aliasing) then refuse () in
    let target_mp, target_label = KerName.repr canonical in
    let user_mp = KerName.modpath kn in
    let state = Environ.universes env, Conversion.checked_universes in
    let _ =
      check_inductive state [] env target_mp target_label
        (IndType ((target, 0), target_body))
        user_mp { mib with mind_aliasing = None }
        empty_subst empty_subst
    in
    ()

let check_rewrite_rules (cst, ustate) trace env l rrb subst2 =
  let rrb = Declareops.subst_rewrite_rules subst2 rrb in
  let error why = error_signature_mismatch trace l why in
  let check_conv_rr cst (_, rrb) =
    let ctx, t1, t2 = rrb.test in
    let () = Environ.check_ucontext (UVars.AbstractContext.repr rrb.auctx) env in
    let env = Environ.push_context ~strict:false (UVars.AbstractContext.repr rrb.auctx) env in
    let env = Environ.push_named_context (List.map (fun d -> Environ.ProofVar, d) ctx) env in
    check_conv_error error (NotConvertibleRewriteRule (env, t1, t2)) (cst, ustate) true CONV env t1 t2
  in
  List.fold_left check_conv_rr cst rrb.rewrules_rules

let infer_delta0 mp (mtb:module_type_body) =
  match infer_delta mp mtb with
  | Some d -> d
  | None -> empty_delta_resolver mp

let rec check_modules state trace env mp1 msb1 mp2 msb2 subst1 subst2 =
  let mty1 = module_type_of_module msb1 in
  let mty2 = module_type_of_module msb2 in
  check_modtypes state trace env mp1 mty1 mp2 mty2 subst1 subst2

and check_signatures (cst, ustate) trace env mp1 sig1 mp2 sig2 subst1 subst2 =
  let map1 = make_labmap mp1 sig1 in
  let check_one_body cst (l,spec2) =
    match spec2 with
        | SFBconst cb2 ->
            check_constant (cst, ustate) trace env l (get_obj mp1 map1 l)
              cb2 subst1 subst2
        | SFBmind mib2 ->
            check_inductive (cst, ustate) trace env mp1 l (get_obj mp1 map1 l)
              mp2 mib2 subst1 subst2
        | SFBrules rrb ->
            check_rewrite_rules (cst, ustate) trace env l rrb subst2
        | SFBmodule msb2 ->
            let mp1' = MPdot (mp1, l) in
            let mp2' = MPdot (mp2, l) in
            begin match get_mod mp1 map1 l with
              | Module msb1 -> check_modules (cst, ustate) (Submodule l :: trace) env mp1' msb1 mp2' msb2 subst1 subst2
              | _ -> error_signature_mismatch trace l ModuleFieldExpected
            end
        | SFBmodtype mtb2 ->
            let mtb1 = match get_mod mp1 map1 l with
              | Modtype mtb -> mtb
              | _ -> error_signature_mismatch trace l ModuleTypeFieldExpected
            in
            let mp1' = MPdot (mp1, l) in
            let mp2' = MPdot (mp2, l) in
            (* Check for equivalence via subtyping in both directions *)
            let cst =
              let env = add_module mp1' (module_body_of_type mtb1) env in
              check_modtypes (cst, ustate) (Submodule l :: trace) env mp1' mtb1 mp2' mtb2 subst1 subst2
            in
            let env = add_module mp2' (module_body_of_type mtb2) env in
            check_modtypes (cst, ustate) (Submodule l :: trace) env mp2' mtb2 mp1' mtb1 subst2 subst1
  in
    List.fold_left check_one_body cst sig2

and check_modtypes (cst, ustate) trace env mp1 mtb1 mp2 mtb2 subst1 subst2 =
  if mtb1==mtb2 || mod_type mtb1 == mod_type mtb2 then cst
  else
    (* Invariant: [delta1] is [mod_delta mtb1] transported into the name space
       of [env], and [subst2] sends [mp2] to [mp1] with [delta1] as resolver.
       As we descend into a functor, [subst1] renames the implementation's
       parameters into the signature's ones, so [delta1] must follow, and the
       resolver carried by [subst2] must be kept in sync with it. Otherwise the
       canonical names computed through [subst2] live in a different name space
       than the ones computed through [subst1] and can never be recognised as
       equal. Note that re-adding the binding for [mp2] also matters when [mp2]
       is a submodule of the module the enclosing [subst2] talks about: for a
       functor field the enclosing resolver carries no information at all,
       since [mod_global_delta] is [None] on functors. *)
    let rec check_structure cst ~nargs env struc1 struc2 subst1 subst2 delta1 =
      match struc1,struc2 with
      | NoFunctor list1,
        NoFunctor list2 ->
        let env =
          if Int.equal nargs 0 then
            (* Not a functor, so the body and all its subcomponents should
               already be in the environment *)
            env
          else
            (* We only add the subcomponents, the functor per se is already
               part of the environment but the subtyping check will never access
               it directly *)
            Modops.add_structure mp1 (subst_structure subst1 mp1 list1) env
        in
        check_signatures (cst, ustate) trace env
          mp1 list1 mp2 list2 subst1 subst2
      | MoreFunctor (arg_id1,arg_t1,body_t1),
        MoreFunctor (arg_id2,arg_t2,body_t2) ->
        let mparg1 = MPbound arg_id1 in
        let mparg2 = MPbound arg_id2 in
        let nsubst =
          map_mbid arg_id1 mparg2 (infer_delta0 mparg2 arg_t2)
        in
        let subst1 = join nsubst subst1 in
        let delta1 = subst_codom_delta_resolver nsubst delta1 in
        let subst2 = add_mp mp2 mp1 delta1 subst2 in
        let env = add_module_parameter arg_id2 arg_t2 env in
        let cst = check_modtypes (cst, ustate) (FunctorArgument (nargs+1) :: trace) env mparg2 arg_t2 mparg1 arg_t1 subst2 subst1 in
        (* contravariant *)
        check_structure cst ~nargs:(nargs + 1) env body_t1 body_t2 subst1 subst2 delta1
      | _ , _ -> error_incompatible_modtypes mtb1 mtb2
    in
    check_structure cst ~nargs:0 env (mod_type mtb1) (mod_type mtb2) subst1 subst2
      (subst_codom_delta_resolver subst1 (infer_functor_delta mp1 mtb1))

let check_subtypes state env mp_sup mp_super super =
  let sup = match Environ.lookup_module mp_sup env with
  | mb -> module_type_of_module mb
  | exception Not_found -> assert false
  in
  check_modtypes state [] env
    mp_sup (strengthen sup mp_sup) mp_super super empty_subst
    (map_mp mp_super mp_sup (infer_delta0 mp_sup sup))
