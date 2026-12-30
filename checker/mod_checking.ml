open Pp
open Util
open Names
open Conversion
open Declarations
open Mod_declarations
open Environ

(** {6 Checking constants } *)

type axioms = {
  undef : KerName.Set.t;
  unsafe_flags : CheckFlags.unsafe_flags KerName.Map.t;
}

let empty_axioms = {
  undef = KerName.Set.empty;
  unsafe_flags = KerName.Map.empty;
}

let axioms_add_undef c ax = {ax with undef=KerName.Set.add c ax.undef}

let check_flags ~isind axioms kn flags =
  match CheckFlags.flags_are_safe ~isind flags with
  | None -> axioms
  | Some flags ->
    if !CheckFlags.axiom_free then CErrors.user_err Pp.(str "Axioms or unsafe features found (-axiom-free).")
    else {axioms with unsafe_flags = KerName.Map.add kn flags axioms.unsafe_flags}

let is_axiom_free env axioms =
  let primitive c = Environ.is_primitive_type env (Names.Constant.make1 c) in
  not (Environ.rewrite_rules_allowed env) &&
  KerName.Set.for_all primitive axioms.undef &&
  KerName.Map.is_empty axioms.unsafe_flags

type check_state = {
  st_retro : (MutInd.t * int * CPrimitives.prim_ind_ex) Mindmap.t * CPrimitives.prim_type_ex Cmap.t;
}

let empty_state = {
  st_retro = (Mindmap.empty, Cmap.empty);
}

let indirect_accessor : (Opaqueproof.opaque -> Opaqueproof.opaque_proofterm) ref =
  ref (fun _ -> assert false)

let set_indirect_accessor f = indirect_accessor := f

exception BadConstant of KerName.t * Pp.t

(* coqc types a primitive at the instance of a universe context that has the
   primitive's size and no constraints
   ([Constant_typing.adjust_primitive_univ_entry]), and gives it the type of
   the primitive ([Constant_typing.infer_primitive]). [refuse why] raises the
   caller's error for the reason [why]; the reason for a type that is not the
   primitive's is [mismatch]. *)
let check_primitive env cb (p : CPrimitives.op_or_type) refuse mismatch =
  let auctx = Declareops.constant_polymorphic_context cb in
  let () =
    if not (PConstraints.is_empty (UVars.AbstractContext.constraints auctx))
    then refuse (str "its universe context has constraints")
  in
  let () =
    if not (UVars.eq_sizes (UVars.AbstractContext.size auctx)
              (UVars.AbstractContext.size (CPrimitives.op_or_type_univs p)))
    then refuse (str "its universe instance has the wrong length")
  in
  let u = UVars.make_abstract_instance auctx in
  match conv env (Typeops.type_of_prim_or_type env u p) cb.const_type with
  | Result.Ok () -> ()
  | Result.Error () -> refuse mismatch

let bad_registration (type a) kn (prm : a CPrimitives.prim_type) why =
  BadConstant (kn, str "is registered as the primitive type " ++
                   str (CPrimitives.prim_type_to_string prm) ++ str ", but " ++
                   why ++ str ".")

(* coqc registers a primitive type only for the parameter that [Primitive]
   declares, whose type is the primitive type's
   ([Constant_typing.infer_primitive]). *)
let check_register_type (type a) env kn cb (prm : a CPrimitives.prim_type) =
  let refuse why = raise (bad_registration kn prm why) in
  let () = match cb.const_body with
    | Undef None -> ()
    | Undef (Some _) -> refuse (str "it is marked for inlining")
    | Def _ | OpaqueDef _ | Primitive _ | Symbol _ -> refuse (str "it is not a parameter")
  in
  check_primitive env cb (CPrimitives.OT_type prm) refuse
    (str "its type is not the primitive type's")

let check_primitive_operator env kn cb op =
  let refuse why =
    raise (BadConstant (kn, str "is the primitive operator " ++
                            str (CPrimitives.to_string op) ++ str ", but " ++
                            why ++ str "."))
  in
  check_primitive env cb (CPrimitives.OT_op op) refuse
    (str "its type is not the operator's")

(* [f st] without the constant registrations of [st]: coqc registers only in
   module bodies outside functors ([Safe_typing.add_retroknowledge]), and a
   module type can declare a parameter that the body defines. *)
let without_constant_registrations f st =
  let (ind_retro, cst_retro) = st.st_retro in
  let r, st = f { st_retro = (ind_retro, Cmap.empty) } in
  let (ind_retro, _) = st.st_retro in
  r, { st_retro = (ind_retro, cst_retro) }

let check_constant_declaration env st kn cb =
  Flags.if_verbose Feedback.msg_notice (str "  checking cst:" ++ KerName.print kn);
  let env = CheckFlags.set_local_flags cb.const_typing_flags env in
  let poly, env =
    match cb.const_universes with
    | Monomorphic ->
      (* Monomorphic universes are stored at the library level, the
         ones in const_universes should not be needed *)
      false, env
    | Polymorphic auctx ->
      let ctx = UVars.AbstractContext.repr auctx in
      (* [env] contains De Bruijn universe variables *)
      let () = check_ucontext ctx env in
      let env = push_context ~strict:false ctx env in
      true, env
  in
  let ty = cb.const_type in
  let jty = Typeops.infer_type env ty in
  if not (Sorts.relevance_equal cb.const_relevance (Sorts.relevance_of_sort jty.utj_type))
  then raise Pp.(BadConstant (kn, str "incorrect const_relevance"));
  let body, env = match cb.const_body with
    | Primitive op ->
      let () = check_primitive_operator env kn cb op in
      None, env
    | Undef _ | Symbol _ -> None, env
    | Def c -> Some c, env
    | OpaqueDef o ->
      let c, u = !indirect_accessor o in
      let env = match u, cb.const_universes with
        | Opaqueproof.PrivateMonomorphic (), Monomorphic -> env
        | Opaqueproof.PrivatePolymorphic local, Polymorphic _ ->
          push_subgraph local env
        | _ -> assert false
      in
      Some c, env
  in
  let () =
    match body with
    | Some bd ->
      let j = Typeops.infer env bd in
      begin match conv_leq env j.uj_type ty with
      | Result.Ok () -> ()
      | Result.Error () -> Type_errors.error_actual_type env j ty
      end
    | None -> ()
  in

  let retro, st =
    let cst = Constant.make1 kn in
    match Cmap.find_opt cst (snd st.st_retro) with
    | None -> None, st
    | Some (CPrimitives.PTE prm as retro) ->
      let () = check_register_type env kn cb prm in
      let (ind_retro, cst_retro) = st.st_retro in
      let st = { st_retro = (ind_retro, Cmap.remove cst cst_retro) } in
      Some retro, st
  in
  retro, st

let check_constant_declaration env st kn cb =
  let retro, st = NewProfile.profile "check_constant" ~args:(fun () ->
      [("name", `String (KerName.to_string kn))])
      (fun () -> check_constant_declaration env st kn cb)
      ()
  in
  let () = Subtyping.check_constant_alias env kn cb in
  let kn = Declareops.constant_of_decl kn cb in
  let env = Environ.add_constant kn cb env in
  let env = match retro with
  | None -> env
  | Some (CPrimitives.PTE prm) ->
    (* [check_register_type] checked the constant. *)
    Primred.add_retroknowledge env (Retroknowledge.Register_type (prm, kn))
  in
  env, st

let check_quality_mask env qmask lincheck =
  let open Sorts.Quality in
  match qmask with
  | PQConstant QSProp -> if Environ.sprop_allowed env then lincheck else Type_errors.error_not_allowed_sprop env
  | PQConstant (QProp | QType) | PQGlobal _ -> lincheck
  | PQVar qio -> Partial_subst.maybe_add_quality qio () lincheck

let check_instance_mask env udecl umask lincheck =
  match udecl, umask with
    | Monomorphic, ([||], [||]) -> lincheck
    | Polymorphic uctx, (qmask, umask) ->
        let lincheck = Array.fold_left_i (fun i lincheck mask -> check_quality_mask env mask lincheck) lincheck qmask in
        let lincheck = Array.fold_left_i (fun i lincheck mask -> Partial_subst.maybe_add_univ mask () lincheck) lincheck umask in
        if (Array.length qmask, Array.length umask) <> UVars.AbstractContext.size uctx then CErrors.anomaly Pp.(str "Bad univ mask length.");
        lincheck
    | _ -> CErrors.anomaly Pp.(str "Bad univ mask length.")

let rec get_holes_profiles env nargs ndecls lincheck el =
  List.fold_left (get_holes_profiles_elim env nargs ndecls) lincheck el

and get_holes_profiles_elim env nargs ndecls lincheck = function
  | PEApp args -> Array.fold_left (get_holes_profiles_parg env nargs ndecls) lincheck args
  | PECase (ind, ret, brs) ->
      let mib, mip = Inductive.lookup_mind_specif env ind in
      let lincheck = get_holes_profiles_parg env (nargs + mip.mind_nrealargs + 1) (ndecls + mip.mind_nrealdecls + 1) lincheck ret in
      Array.fold_left3 (fun lincheck nargs_b ndecls_b -> get_holes_profiles_parg env (nargs + nargs_b) (ndecls + ndecls_b) lincheck) lincheck mip.mind_consnrealargs mip.mind_consnrealdecls brs
  | PEProj proj ->
      let () = lookup_projection (Projection.make proj false) env |> ignore in
      lincheck

and get_holes_profiles_headelim env nargs ndecls lincheck (h, el) =
  let lincheck = get_holes_profiles_head env nargs ndecls lincheck h in
  get_holes_profiles env nargs ndecls lincheck el

and get_holes_profiles_parg env nargs ndecls lincheck = function
  | EHoleIgnored -> lincheck
  | EHole i -> Partial_subst.add_term i nargs lincheck
  | ERigid hel ->
      get_holes_profiles_headelim env nargs ndecls lincheck hel

and get_holes_profiles_head env nargs ndecls lincheck = function
  | PHRel n -> if n <= ndecls then lincheck else Type_errors.error_unbound_rel env n
  | PHSymbol (c, u) ->
      let cb = lookup_constant c env in
      check_instance_mask env cb.const_universes u lincheck
  | PHConstr (c, u) ->
      let (mib, _) = Inductive.lookup_mind_specif env (inductive_of_constructor c) in
      check_instance_mask env mib.mind_universes u lincheck
  | PHInd (ind, u) ->
      let (mib, _) = Inductive.lookup_mind_specif env ind in
      check_instance_mask env mib.mind_universes u lincheck
  | PHInt _  | PHFloat _ | PHString _ -> lincheck
  | PHSort PSSProp -> if Environ.sprop_allowed env then lincheck else Type_errors.error_not_allowed_sprop env
  | PHSort PSGlobal (_, io)
  | PHSort PSType io -> Partial_subst.maybe_add_univ io () lincheck
  | PHSort PSQSort (qio, uio) ->
      lincheck
      |> Partial_subst.maybe_add_quality qio ()
      |> Partial_subst.maybe_add_univ uio ()
  | PHSort _ -> lincheck
  | PHLambda (tys, bod) ->
      let lincheck = Array.fold_left_i (fun i -> get_holes_profiles_parg env (nargs + i) (ndecls + i)) lincheck tys in
      let lincheck = get_holes_profiles_headelim env (nargs + Array.length tys) (ndecls + Array.length tys) lincheck bod in
      lincheck
  | PHProd (tys, bod) ->
      let lincheck = Array.fold_left_i (fun i -> get_holes_profiles_parg env (nargs + i) (ndecls + i)) lincheck tys in
      let lincheck = get_holes_profiles_parg env (nargs + Array.length tys) (ndecls + Array.length tys) lincheck bod in
      lincheck

let check_rhs env holes_profile rhs =
  let rec check i c = match Constr.kind c with
    | App (f, args) when Constr.isRel f ->
        let n = Constr.destRel f in
        if n <= i then () else
          if n - i > Array.length holes_profile then CErrors.anomaly Pp.(str "Malformed right-hand-side substitution site");
          let d = holes_profile.(n-i-1) in
          if Array.length args >= d then () else CErrors.anomaly Pp.(str "Malformed right-hand-side substitution site")
    | Rel n when n > i ->
        if n - i > Array.length holes_profile then CErrors.anomaly Pp.(str "Malformed right-hand-side substitution site");
        let d = holes_profile.(n-i-1) in
        if d = 0 then () else CErrors.anomaly Pp.(str "Malformed right-hand-side substitution site")
    | _ -> Constr.iter_with_binders succ check i c
  in
  check 0 rhs

let check_rewrite_rule env lab i (symb, rule) =
  Flags.if_verbose Feedback.msg_notice (str "  checking rule:" ++ Id.print lab ++ str"#" ++ Pp.int i);
  let { nvars; lhs_pat; rhs } = rule in
  let symb_cb = Environ.lookup_constant symb env in
  let () =
    match symb_cb.const_body with Symbol _ -> ()
    | _ -> ignore @@ invalid_arg "Rule defined on non-symbol"
  in
  let lincheck = Partial_subst.make nvars in
  let lincheck = check_instance_mask env symb_cb.const_universes (fst lhs_pat) lincheck in
  let lincheck = get_holes_profiles env 0 0 lincheck (snd lhs_pat) in
  let holes_profile, _, _ = Partial_subst.to_arrays lincheck in
  let () = check_rhs env holes_profile rhs in
  ()

let check_rewrite_rules_body env lab rrb =
  List.iteri (check_rewrite_rule env lab) rrb.rewrules_rules

(** {6 Checking modules } *)

(** We currently ignore the [mod_type_alg] and [typ_expr_alg] fields.
    The only delicate part is when [mod_expr] is an algebraic expression :
    we need to expand it before checking it is indeed a subtype of [mod_type].
    Fortunately, [mod_expr] cannot contain any [MEwith]. *)

let lookup_module mp env =
  try Environ.lookup_module mp env
  with Not_found ->
    failwith ("Unknown module: "^ModPath.to_string mp)

let mk_mtb sign = Mod_declarations.make_module_type sign

let rec check_mexpr env mse mp_mse = match mse with
  | MEident mp ->
    let mb = lookup_module mp env in
    let mb = Modops.strengthen_and_subst_module_body mp mb mp_mse false in
    mod_type mb
  | MEapply (f,mp) ->
    let sign = check_mexpr env f mp_mse in
    let farg_id, farg_b, fbody_b = Modops.destr_functor sign in
    let state = (Environ.universes env, Conversion.checked_universes) in
    let _ : UGraph.t = Subtyping.check_subtypes state env mp (MPbound farg_id) farg_b in
    let mp_delta =
      let mb = lookup_module mp env in
      match infer_delta mp mb with
      | Some d -> d
      | None -> Mod_subst.empty_delta_resolver mp
    in
    let subst =
      Mod_subst.map_mbid farg_id mp (Mod_subst.of_body_delta_resolver mp_delta)
    in
    Modops.subst_signature subst mp_mse fbody_b
  | MEwith _ -> CErrors.user_err Pp.(str "Unsupported 'with' constraint in module implementation")

let rec check_mexpression env sign mbtyp mp_mse = match sign with
  | MEMoreFunctor body ->
    let arg_id, mtb, mbtyp = Modops.destr_functor mbtyp in
    let env' = Modops.add_module_parameter arg_id mtb env in
    let body = check_mexpression env' body mbtyp mp_mse in
    MoreFunctor(arg_id,mtb,body)
  | MENoFunctor me -> check_mexpr env me mp_mse

(* coqc gives a label to at most one field of a structure in each of two
   namespaces, the objects and the modules ([Safe_typing.add_field]), and
   labels an inductive block with the name of its first type
   ([Safe_typing.check_mind]). *)
let check_labels mp struc =
  let refuse l kinds =
    CErrors.user_err
      (ModPath.print mp ++ str " declares the label " ++ Id.print l ++
       str " twice among its " ++ str kinds ++ str ".")
  in
  let add_object l objects =
    if Id.Set.mem l objects then
      refuse l "constants, inductive types, constructors and rewrite rules"
    else Id.Set.add l objects
  in
  let fold (objects, modules) (l, field) = match field with
    | SFBconst _ | SFBrules _ -> add_object l objects, modules
    | SFBmind mib ->
      let is_first_type =
        not (Array.is_empty mib.mind_packets) &&
        Id.equal l mib.mind_packets.(0).mind_typename
      in
      if not is_first_type then
        CErrors.user_err
          (ModPath.print mp ++ str " declares an inductive block with the label " ++
           Id.print l ++ str ", which is not the name of its first type.");
      (* So the label, which names the block in the environment, is one of
         [labels_of_mib]. *)
      Id.Set.fold add_object (Declareops.labels_of_mib mib) objects, modules
    | SFBmodule _ | SFBmodtype _ ->
      if Id.Set.mem l modules then refuse l "modules and module types";
      objects, Id.Set.add l modules
  in
  let (_ : Id.Set.t * Id.Set.t) =
    List.fold_left fold (Id.Set.empty, Id.Set.empty) struc
  in
  ()

(* Also returns the registrations in force after the module, which coqc
   keeps ([Safe_typing.end_module]). *)
let rec check_module env st mp (mb : Mod_declarations.module_body) =
  Flags.if_verbose Feedback.msg_notice (str "  checking module: " ++ str (ModPath.to_string mp));
  let check_type st = check_signature env st (mod_type mb) mp in
  let optsign, retro, st = match Mod_declarations.mod_expr mb with
    | FullStruct ->
      let retro, st = check_type st in
      None, retro, st
    | Abstract ->
      let retro, st = without_constant_registrations check_type st in
      None, retro, st
    | Algebraic me ->
      let retro, st = without_constant_registrations check_type st in
      Some (check_mexpression env me (mod_type mb) mp), retro, st
    | Struct sign_struct ->
      let retro, st = without_constant_registrations check_type st in
      let env = Environ.set_retroknowledge env retro in
      (* TODO: a bit wasteful, we recheck the types of parameters twice *)
      let sign_struct = Modops.annotate_struct_body sign_struct (mod_type mb) in
      (* The implementation is checked in its own right, hence its bytecode is
         compiled too; it is local to this check and never exported. With the VM
         disabled the bytecode is never run, so we skip the recompilation. *)
      let env, sign_struct =
        if !CheckFlags.enable_vm then
          let vmtab, sign_struct =
            Modops.compile_signature env (Environ.vm_library env) mp sign_struct in
          Environ.set_vm_library vmtab env, sign_struct
        else env, sign_struct
      in
      let retro, st = check_signature env st sign_struct mp in
      Some sign_struct, retro, st
  in
  let () = match optsign with
  | None -> ()
  | Some sign ->
    let mtb1 = mk_mtb sign
    and mtb2 = mk_mtb (mod_type mb) in
    let state = (Environ.universes env, Conversion.checked_universes) in
    let env = Environ.set_retroknowledge env retro in
    let env = Modops.add_module mp (module_body_of_type mtb1) env in
    let _ : UGraph.t = Subtyping.check_subtypes state env mp mp mtb2 in
    ()
  in
  retro, st

and check_module_type env mp (mty : Mod_declarations.module_type_body) =
  Flags.if_verbose Feedback.msg_notice (str "  checking module type: " ++ str (ModPath.to_string @@ mp));
  let (_ : Retroknowledge.retroknowledge), (_ : check_state) =
    check_signature env empty_state (mod_type mty) mp in
  ()

and check_structure_field env st mp lab = function
  | SFBconst cb ->
      let kn = KerName.make mp lab in
      let env', st = check_constant_declaration env st kn cb in
      env', st
  | SFBmind mib ->
      let kn = KerName.make mp lab in
      let mind = Declareops.mind_of_decl kn mib in
      let retro = match Mindmap.find_opt mind (fst st.st_retro) with
      | Some (ind, i, prm) when MutInd.CanOrd.equal ind mind -> Some (i, prm)
      | Some _ | None -> None
      in
      let env' = CheckInductive.check_inductive env kn mib retro in
      (* Operator types may name the registration [check_inductive] checked. *)
      let env', st = match retro with
      | None -> env', st
      | Some (i, CPrimitives.PIE prm) ->
        let (ind_retro, cst_retro) = st.st_retro in
        let st = { st_retro = (Mindmap.remove mind ind_retro, cst_retro) } in
        Primred.add_retroknowledge env' (Retroknowledge.Register_ind (prm, (mind, i))), st
      in
      env', st
  | SFBmodule msb ->
      let mp = MPdot(mp, lab) in
      let retro, st = check_module env st mp msb in
      let env = Modops.add_module mp msb env in
      Environ.set_retroknowledge env retro, st
  | SFBmodtype mty ->
      let mp = MPdot (mp, lab) in
      let () = check_module_type env mp mty in
      add_modtype mp mty env, st
  | SFBrules rrb ->
      check_rewrite_rules_body env lab rrb;
      Environ.add_rewrite_rules rrb.rewrules_rules env, st

(* Also returns the registrations in force after the signature. *)
and check_signature env st sign mp_mse = match sign with
  | MoreFunctor (arg_id, mtb, body) ->
      let () = check_module_type env (MPbound arg_id) mtb in
      let env' = Modops.add_module_parameter arg_id mtb env in
      let (_ : Retroknowledge.retroknowledge), st =
        without_constant_registrations (fun st -> check_signature env' st body mp_mse) st
      in
      Environ.retroknowledge env, st
  | NoFunctor struc ->
      let () = check_labels mp_mse struc in
      let env, st = List.fold_left (fun (env, st) (lab,mb) ->
        check_structure_field env st mp_mse lab mb) (env, st) struc
      in
      Environ.retroknowledge env, st

let rec collect_module_axioms axioms mp mb =
  match mod_expr mb with
  | Struct struc ->
    (* Module with implementation separate from its type: don't produce axioms from the type *)
    let struc = Modops.annotate_struct_body struc (mod_type mb) in
    collect_signature_axioms axioms struc mp
  | Algebraic _ ->
    (* any axioms are already declared from the modules and functors
       involved in the application (this means an axiom in a functor
       is reported as coming from the functor rather than from the
       application) *)
    axioms
  | Abstract | FullStruct ->
    collect_signature_axioms axioms (mod_type mb) mp

and collect_signature_axioms axioms sign mp =
  match sign with
  | MoreFunctor (arg_id, mtb, body) ->
    collect_signature_axioms axioms body mp
  | NoFunctor struc ->
    let fold axioms (lab, field) = match field with
    | SFBconst cb ->
      let kn = KerName.make mp lab in
      let axioms = check_flags ~isind:None axioms kn cb.const_typing_flags in
      let axioms =
        match cb.const_body with
        | Def _ | OpaqueDef _ | Primitive _ -> axioms
        | Undef _ | Symbol _ -> axioms_add_undef kn axioms
      in
      axioms
    | SFBmodule mb ->
      let mp = MPdot (mp, lab) in
      let axioms = collect_module_axioms axioms mp mb in
      axioms
    | SFBmodtype _ -> axioms
    | SFBmind mib ->
      let kn = KerName.make mp lab in
      check_flags ~isind:(Some mib) axioms kn mib.mind_typing_flags
    | SFBrules _ -> axioms
    in
    List.fold_left fold axioms struc

let collect_library_axioms axioms lib =
  collect_module_axioms axioms
    (MPfile (Safe_typing.dirpath_of_library lib))
    (Safe_typing.module_of_library lib)

let eq_prim_ind (type a b) (p : a CPrimitives.prim_ind) (q : b CPrimitives.prim_ind) =
  String.equal (CPrimitives.prim_ind_to_string p) (CPrimitives.prim_ind_to_string q)

(* Also puts in force in [env] this library's registrations of inductive
   types of earlier libraries, as coqc has them when it declares primitive
   operators. *)
let get_retroknowlege env retro =
  let fold (env', imap, cmap, extind) = function
  | Retroknowledge.Register_ind (prm, (ind, i)) ->
    (* Tolerate redeclarations because the kernel allows it somehow *)
    let check_prm map = match Mindmap.find_opt ind map with
    | None -> ()
    | Some (ind', i', CPrimitives.PIE prm') ->
      if not (eq_prim_ind prm prm' && Int.equal i i' && MutInd.CanOrd.equal ind ind') then
        CErrors.user_err Pp.(str "Inconsistent primitive registration for inductive " ++ MutInd.print ind ++ str ".")
    in
    let () = check_prm imap in
    let () = check_prm extind in
    (* It is allowed to register inductives coming from another library, so we have
       to account for that. *)
    if Environ.mem_mind ind env then
      let spec = Inductive.lookup_mind_specif env (ind, i) in
      let () = Safe_typing.check_register_ind (ind, i) prm spec in
      let env' = Primred.add_retroknowledge env' (Retroknowledge.Register_ind (prm, (ind, i))) in
      (env', imap, cmap, Mindmap.add ind (ind, i, CPrimitives.PIE prm) extind)
    else
      (env', Mindmap.add ind (ind, i, CPrimitives.PIE prm) imap, cmap, extind)
  | Retroknowledge.Register_type (prm, cst) ->
    let () =
      if Cmap.mem cst cmap then
        raise (BadConstant (Constant.user cst, str "is registered twice as a primitive type."))
    in
    (* coqc registers a constant of this library, under its own name
       ([Safe_typing.add_constant]). *)
    let () =
      if Environ.mem_constant cst env then
        raise (bad_registration (Constant.user cst) prm (str "an earlier library declares it"))
    in
    let () =
      let canonical = Constant.canonical cst in
      if not (KerName.equal (Constant.user cst) canonical) then
        raise (bad_registration (Constant.user cst) prm
                 (str "the registration gives it another canonical name, " ++
                  KerName.print canonical))
    in
    (env', imap, Cmap.add cst (CPrimitives.PTE prm) cmap, extind)
  in
  let (env, imap, cmap, _) =
    List.fold_left fold (env, Mindmap.empty, Cmap.empty, Mindmap.empty) retro
  in
  env, (imap, cmap)

let check_module env retro mp mb =
  let env, retro = get_retroknowlege env retro in
  let st = { st_retro = retro } in
  let (_ : Retroknowledge.retroknowledge), { st_retro = (imap, cmap) } = check_module env st mp mb in
  let () = match Mindmap.choose_opt imap, Cmap.choose_opt cmap with
  | None, None -> ()
  | Some (ind, _), (None | Some _) ->
    CErrors.user_err Pp.(str "Retroknowledge registration for unknown inductive " ++ MutInd.print ind ++ str ".")
  | None, Some (cst, _) ->
    CErrors.user_err Pp.(str "Retroknowledge registration for unknown constant " ++ Constant.print cst ++ str ".")
  in
  ()

let check_module env retro mp mb =
  NewProfile.profile "check_module"
    ~args:(fun () -> [("name", `String (ModPath.to_string mp))])
    (fun () -> check_module env retro mp mb)
    ()
