(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* The following definitions are used by the function
   [assumptions] which gives as an output the set of all
   axioms and sections variables on which a given term depends
   in a context (expectingly the Global context) *)

(* Initial author: Arnaud Spiwack
   Module-traversing code: Pierre Letouzey *)

open Util
open Names
open Declarations
open Mod_declarations

module NamedDecl = Context.Named.Declaration

(** For a constant c in a module sealed by an interface (M:T and
    not M<:T), [Global.lookup_constant] may return a [constant_body]
    without body. We fix this by looking in the implementation
    of the module *)

let modcache = ref (ModPath.Map.empty : structure_body ModPath.Map.t)

let rec search_mod_label lab = function
  | [] -> raise Not_found
  | (l, SFBmodule mb) :: _ when Id.equal l lab -> mb
  | _ :: fields -> search_mod_label lab fields

let rec search_cst_label lab = function
  | [] -> raise Not_found
  | (l, SFBconst cb) :: _ when Id.equal l lab -> cb
  | _ :: fields -> search_cst_label lab fields

let rec search_mind_label lab = function
  | [] -> raise Not_found
  | (l, SFBmind mind) :: _ when Id.equal l lab -> mind
  | _ :: fields -> search_mind_label lab fields

(* TODO: using [empty_delta_resolver] below is probably slightly incorrect. But:
    a) I don't see currently what should be used instead
    b) this shouldn't be critical for Print Assumption. At worse some
       constants will have a canonical name which is non-canonical,
       leading to failures in [Global.lookup_constant], but our own
       [lookup_constant] should work.
*)

let rec fields_of_functor f subs mp0 args = function
  | NoFunctor a -> f subs mp0 args a
  | MoreFunctor (mbid,_,e) ->
    let open Mod_subst in
    match args with
    | [] -> assert false (* we should only encounter applied functors *)
    | mpa :: args ->
      let subs = join (map_mbid mbid mpa (empty_delta_resolver mpa) (*TODO*)) subs in
      fields_of_functor f subs mp0 args e

let rec lookup_module_in_impl mp =
    match mp with
    | MPfile _ -> Global.lookup_module mp
    | MPbound _ -> Global.lookup_module mp
    | MPdot (mp',lab') ->
      match memoize_fields_of_mp mp' with
      | fields ->
        search_mod_label lab' fields
      | exception Not_found -> Global.lookup_module mp

and memoize_fields_of_mp mp =
  try ModPath.Map.find mp !modcache
  with Not_found ->
    let l = fields_of_mp mp in
    modcache := ModPath.Map.add mp l !modcache;
    l

and fields_of_mp mp =
  let open Mod_subst in
  let mb = lookup_module_in_impl mp in
  let fields,inner_mp,subs = fields_of_mb empty_subst mp mb [] in
  let delta_mb = mod_delta mb in
  let subs =
    (* XXX this code makes little sense, adding a delta_mb to subs if the root
       does not coincide with mp used to be equivalent to a no-op and now fails
       with an assertion failure. More likely than not, this means that we have
       no idea about what we are doing. *)
    if ModPath.equal inner_mp mp then subs
    else if has_root_delta_resolver mp delta_mb then
      add_mp inner_mp mp (of_body_delta_resolver delta_mb) subs
    else
      add_mp inner_mp mp (empty_delta_resolver mp) subs
  in
  Modops.subst_structure subs mp fields

and fields_of_mb subs mp mb args = match Mod_declarations.mod_expr mb with
  | Algebraic expr -> fields_of_expression subs mp args (mod_type mb) expr
  | Struct (_, sign) ->
    let sign = Modops.annotate_struct_body sign (mod_type mb) in
    fields_of_signature subs mp args sign
  | Abstract|FullStruct -> fields_of_signature subs mp args (mod_type mb)

(** The Abstract case above corresponds to [Declare Module] *)

and fields_of_signature x =
  fields_of_functor
    (fun subs mp0 args struc ->
      assert (List.is_empty args);
      (struc, mp0, subs)) x

and fields_of_expr subs mp0 args = function
  | MEident mp ->
    let mp = Mod_subst.subst_mp subs mp in
    let mb = lookup_module_in_impl mp in
    fields_of_mb subs mp mb args
  | MEapply (me1,mp2) -> fields_of_expr subs mp0 (mp2::args) me1
  | MEwith _ -> assert false (* no 'with' in [mod_expr] *)

and fields_of_expression subs mp args mty me =
  let me = Modops.annotate_module_expression me mty in
  fields_of_functor fields_of_expr subs mp args me

let lookup_constant_in_impl cst fallback =
  try
    let mp,lab = KerName.repr (Constant.canonical cst) in
    let fields = memoize_fields_of_mp mp in
    (* A module found this way is necessarily closed, in particular
       our constant cannot be in an opened section : *)
    search_cst_label lab fields
  with Not_found ->
    (* Either:
       - The module part of the constant isn't registered yet :
         we're still in it, so the [constant_body] found earlier
         (if any) was a true axiom.
       - The label has not been found in the structure. This is an error *)
    match fallback with
      | Some cb -> cb
      | None ->
        CErrors.anomaly
          Pp.(str "Print Assumption: unknown constant "
            ++ Constant.print cst ++ str ".")

let lookup_constant cst =
  let env = Global.env() in
  if not (Environ.mem_constant cst env)
  then lookup_constant_in_impl cst None
  else
    let cb = Environ.lookup_constant cst env in
    if Declareops.constant_has_body cb then cb
    else lookup_constant_in_impl cst (Some cb)

let lookup_mind_in_impl mind =
  try
    let mp,lab = KerName.repr (MutInd.canonical mind) in
    let fields = memoize_fields_of_mp mp in
      search_mind_label lab fields
  with Not_found ->
    CErrors.anomaly
      Pp.(str "Print Assumption: unknown inductive "
        ++ MutInd.print mind ++ str ".")

let lookup_mind mind =
  let env = Global.env() in
  if Environ.mem_mind mind env then Environ.lookup_mind mind env
  else lookup_mind_in_impl mind

(** Graph traversal of an object, collecting on the way the dependencies of
    traversed objects *)

let fold_with_full_binders g f n acc c =
  let open Context.Rel.Declaration in
  let open Constr in
  match kind c with
  | Rel _ | Meta _ | Var _   | Sort _ | Const _ | Ind _ | Construct _  | Int _ | Float _ | String _ -> acc
  | Cast (c,_, t) -> f n (f n acc c) t
  | Prod (na,t,c) -> f (g (LocalAssum (na,t)) n) (f n acc t) c
  | Lambda (na,t,c) -> f (g (LocalAssum (na,t)) n) (f n acc t) c
  | LetIn (na,b,t,c) -> f (g (LocalDef (na,b,t)) n) (f n (f n acc b) t) c
  | App (c,l) -> Array.fold_left (f n) (f n acc c) l
  | Proj (_,_,c) -> f n acc c
  | Evar _ -> assert false
  | Case (ci, u, pms, p, iv, c, bl) ->
    let mib = lookup_mind (fst ci.ci_ind) in
    let (ci, (p,_), iv, c, bl) = Inductive.expand_case_specif mib (ci, u, pms, p, iv, c, bl) in
    Array.fold_left (f n) (f n (fold_invert (f n) (f n acc p) iv) c) bl
  | Fix (_,(lna,tl,bl)) ->
      let n' = CArray.fold_left2_i (fun i c n t -> g (LocalAssum (n,lift i t)) c) n lna tl in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | CoFix (_,(lna,tl,bl)) ->
      let n' = CArray.fold_left2_i (fun i c n t -> g (LocalAssum (n,lift i t)) c) n lna tl in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | Array(_u,t,def,ty) -> f n (f n (Array.fold_left (f n) acc t) def) ty

let warn_unreachable_opaque_body =
  CWarnings.create ~name:"unreachable-opaque-body" ~category:CWarnings.CoreCategories.vernacular
    Pp.(fun kn -> str "Cannot access the opaque body of "
                  ++ Nametab.pr_global_env Id.Set.empty (GlobRef.ConstRef kn)
                  ++ str ", its assumptions are unknown.")

(** A body to walk: a term, plus what the section discharge would have done to
    it if we had paid for it (nothing, for a body that comes out of the
    environment already discharged). *)

let no_discharge c =
  { Global.uncooked_body = c;
    Global.uncooked_bound = Id.Set.empty;
    Global.uncooked_context = [] }

(* Answers [None] both for a constant which has no body and for an opaque
   constant whose body could not be read, for instance a delayed proof
   missing in vok mode. The two are told apart by [Declareops.is_opaque] in
   [assumptions] below. *)
let get_constant_body access kn =
  let cb = lookup_constant kn in
  match cb.const_body with
  | Undef _ | Primitive _ | Symbol _ -> None
  | Def c -> Some (no_discharge c)
  | OpaqueDef o ->
    match access.Global.access_uncooked_proof o with
    | Some _ as ans -> ans
    | None ->
      (* either the body could not be read -- [force_proof] then fails too and
         warns, as before -- or the discharge cannot be left undone, and we
         pay for it *)
      match Global.force_proof access o with
      | c, _ -> Some (no_discharge c)
      | exception e when CErrors.noncritical e -> warn_unreachable_opaque_body kn; None

(** The nodes already walked in the term being traversed.

    A proof term as stored in a .vo file is hash-consed, so the same subterm
    can be reachable along many paths, and walking it once per path costs
    the size of the term's TREE unfolding rather than of its DAG.

    Skipping a node already walked IN THIS TERM leaves the answer alone:
    [traverse] only ever adds to [data] and [ax2ty]; everything the node
    contains was added to [data] when it was first walked; the [contents] set
    that the second walk would have grown is read by [assumptions] only
    through [Option.has_some]; and a node that added to [ax2ty] is put back to
    unseen, below, so it is never skipped.

    A fixed-size, direct-mapped, LOSSY cache rather than a hash table: the key
    would have to be physical identity, and a hash of a term that is itself
    O(1) can only look at the term's top few layers -- of which a proof term
    has very many that agree, so they would all land in one bucket.  This
    cache has no buckets and cannot degenerate: one array read and one pointer
    comparison.  Being lossy costs nothing but time, since a miss only leads
    to the walk that would have happened anyway. *)

let cache_bits = 18
let cache_size = 1 lsl cache_bits
let cache_key = ref [||]
let cache_gen = ref [||]
let gen_count = ref 0

let cache_init () =
  cache_key := Array.make cache_size Constr.mkProp;
  cache_gen := Array.make cache_size (-1);
  gen_count := 0

let cache_clear () = cache_key := [||]; cache_gen := [||]

let fresh_gen () = incr gen_count; !gen_count

(* A bounded hash of the top of the term.  Any function of a term agrees with
   [==]; what this one has to be is O(1), where [Constr.hash] walks the whole
   term.  Every name hash it uses is a memoized field. *)
let rec hash_top n c =
  let open Hashset.Combine in
  let sub c = if n <= 1 then 0 else hash_top (n - 1) c in
  match Constr.kind c with
  | Constr.Const (kn, _) -> combinesmall 1 (Constant.UserOrd.hash kn)
  | Constr.Ind ((mi, i), _) -> combinesmall 2 (combine (MutInd.UserOrd.hash mi) i)
  | Constr.Construct (((mi, i), j), _) ->
    combinesmall 3 (combine3 (MutInd.UserOrd.hash mi) i j)
  | Constr.Var id -> combinesmall 4 (Id.hash id)
  | Constr.Rel i -> combinesmall 5 i
  | Constr.App (f, args) ->
    let k = Array.length args in
    combinesmall 6
      (combine3 (sub f) k (if Int.equal k 0 then 0 else sub args.(k - 1)))
  | Constr.Lambda (_, t, b) -> combinesmall 7 (combine (sub t) (sub b))
  | Constr.Prod (_, t, b) -> combinesmall 8 (combine (sub t) (sub b))
  | Constr.LetIn (_, b, t, c) -> combinesmall 9 (combine3 (sub b) (sub t) (sub c))
  | Constr.Proj (p, _, c) ->
    combinesmall 10 (combine (Projection.CanOrd.hash p) (sub c))
  | Constr.Case (ci, _, _, _, _, c, br) ->
    combinesmall 11 (combine3 (Ind.UserOrd.hash ci.Constr.ci_ind)
                       (Array.length br) (sub c))
  | Constr.Cast (c, _, _) -> combinesmall 12 (sub c)
  | Constr.Fix (_, (_, tl, _)) -> combinesmall 13 (Array.length tl)
  | Constr.CoFix (_, (_, tl, _)) -> combinesmall 14 (Array.length tl)
  | Constr.Array (_, t, _, _) -> combinesmall 15 (Array.length t)
  | Constr.Int i -> combinesmall 16 (Uint63.hash i)
  | Constr.Float _ -> 17
  | Constr.String _ -> 18
  | Constr.Sort _ -> 19
  | Constr.Meta i -> combinesmall 20 i
  | Constr.Evar _ -> 21

let hash_top c = hash_top 3 c

let seen gen c =
  let i = hash_top c land (cache_size - 1) in
  let keys = !cache_key and gens = !cache_gen in
  if Int.equal (Array.unsafe_get gens i) gen && Array.unsafe_get keys i == c
  then true
  else begin
    Array.unsafe_set gens i gen;
    Array.unsafe_set keys i c;
    false
  end

(* Undo a [seen]: walk the node again if it is met again. *)
let unsee gen c =
  let i = hash_top c land (cache_size - 1) in
  let keys = !cache_key and gens = !cache_gen in
  if Int.equal (Array.unsafe_get gens i) gen && Array.unsafe_get keys i == c
  then Array.unsafe_set gens i (-1)

let rec traverse access gen bound (current:GlobRef.t) ctx accu t =
  match Constr.kind t with
  | Constr.Rel _ | Constr.Meta _ | Constr.Sort _ | Constr.Int _
  | Constr.Float _ | Constr.String _ | Constr.Evar _ ->
    (* nothing to save: no subterms and no dependencies *)
    traverse_node access gen bound current ctx accu t
  | _ ->
    if seen gen t then accu
    else
      let (_, _, ax2ty) = accu in
      let ans = traverse_node access gen bound current ctx accu t in
      let (_, _, ax2ty') = ans in
      let () = if ax2ty' != ax2ty then unsee gen t in
      ans

and traverse_node access gen bound (current:GlobRef.t) ctx accu t =
  let open GlobRef in
  let open Constr in
  match Constr.kind t with
| Var id when Id.Set.mem id bound ->
  (* a section variable the discharge binds: not an assumption *)
  accu
| Var id ->
  let body () =
    Option.map no_discharge (id |> Global.lookup_named |> NamedDecl.get_value) in
  traverse_object access accu body (VarRef id)
| Const (kn, _) ->
  let body () = get_constant_body access kn in
  traverse_object access accu body (ConstRef kn)
| Ind ((mind, _) as ind, _) ->
  traverse_inductive access accu mind (IndRef ind)
| Construct (((mind, _), _) as cst, _) ->
  traverse_inductive access accu mind (ConstructRef cst)
| Meta _ | Evar _ -> assert false
| Case (_, _, _, (([|_|], oty),_), _, c, [||]) when Vars.noccurn 1 oty ->
    (* non dependent match on an inductive with no constructors *)
    begin match Constr.kind c with
    | Const (kn, _) when not (Declareops.constant_has_body (lookup_constant kn)) ->
      let (curr, data, ax2ty) = accu in
      let obj = ConstRef kn in
      let already_in = GlobRef.Map.mem obj data in
      let data = if not already_in then GlobRef.Map.add obj None data else data in
      let ty = (current, ctx, Vars.subst1 mkProp oty) in
      let ax2ty =
        try let l = GlobRef.Map.find obj ax2ty in GlobRef.Map.add obj (ty::l) ax2ty
        with Not_found -> GlobRef.Map.add obj [ty] ax2ty in
      (GlobRef.Set.add obj curr, data, ax2ty)
    | _ ->
        fold_with_full_binders
          Context.Rel.add (traverse access gen bound current) ctx accu t
    end
| _ -> fold_with_full_binders
          Context.Rel.add (traverse access gen bound current) ctx accu t

and traverse_object access (curr, data, ax2ty) body obj =
  let data, ax2ty =
    let already_in = GlobRef.Map.mem obj data in
    if already_in then data, ax2ty
    else match body () (* Beware: this can be very costly *) with
    | None ->
      (* This is an axiom. Always traverse its type to find dependencies *)
      let data = GlobRef.Map.add obj None data in
      begin match obj with
      | GlobRef.ConstRef kn ->
        let cb = lookup_constant kn in
        let typ = cb.Declarations.const_type in
        let _, data, ax2ty =
          traverse access (fresh_gen ()) Id.Set.empty obj Context.Rel.empty
                   (GlobRef.Set.empty, data, ax2ty) typ in
        data, ax2ty
      (* VarRef, IndRef and ConstructRef don't need recursive type traversal.
         For VarRef (section variables), the dependencies are already tracked.
         For IndRef and ConstructRef, dependencies are handled by traverse_inductive *)
      | GlobRef.VarRef _ | GlobRef.IndRef _ | GlobRef.ConstructRef _ -> data, ax2ty end
    | Some body ->
      let bound = body.Global.uncooked_bound in
      (* a fresh number for this term, so that a node is only ever skipped
         under the [bound] it was walked with *)
      let gen = fresh_gen () in
      let accu = (GlobRef.Set.empty,data,ax2ty) in
      (* the context the discharge abstracts over becomes the binders of the
         cooked term, so its declarations are dependencies too *)
      let accu =
        traverse_context access gen bound obj Context.Rel.empty accu
          body.Global.uncooked_context in
      let contents,data,ax2ty =
        traverse access gen bound obj Context.Rel.empty accu
          body.Global.uncooked_body in
      (* Also traverse the type of globals, which may mention unrelated
         references depending on axioms even if they convert to something else. *)
      let contents,data,ax2ty = match obj with
        | GlobRef.ConstRef kn ->
          let cb = lookup_constant kn in
          let typ = cb.Declarations.const_type in
          traverse access (fresh_gen ()) Id.Set.empty obj Context.Rel.empty
                   (contents,data,ax2ty) typ
        | _ -> (contents,data,ax2ty)
      in
      GlobRef.Map.add obj (Some contents) data, ax2ty
  in
  (GlobRef.Set.add obj curr, data, ax2ty)

(** Collects the references occurring in the declaration of mutual inductive
    definitions. All the constructors and names of a mutual inductive
    definition share exactly the same dependencies. Also, there is no explicit
    dependency between mutually defined inductives and constructors. *)
and traverse_inductive access (curr, data, ax2ty) mind obj =
  let firstind_ref = (GlobRef.IndRef (mind, 0)) in
  let data, ax2ty =
   (* Invariant : I_0 \in data iff I_i \in data iff c_ij \in data
      where I_0, I_1, ... are in the same mutual definition and c_ij
      are all their constructors. *)
   if
     (* recursive call: *) GlobRef.Set.mem firstind_ref curr ||
     (* already in: *) GlobRef.Map.mem firstind_ref data
   then data, ax2ty
   else
     (* Take into account potential recursivity of ind in itself *)
     let curr = GlobRef.Set.add firstind_ref GlobRef.Set.empty in
     let accu = (curr, data, ax2ty) in
     let mib = lookup_mind mind in
     (* Collects references of parameters *)
     let param_ctx = mib.mind_params_ctxt in
     let nparam = List.length param_ctx in
     let gen = fresh_gen () in
     let accu =
       traverse_context access gen Id.Set.empty obj Context.Rel.empty accu
         param_ctx in
     (* For each inductive, collects references in their arity and in the type
        of constructors*)
     let (contents, data, ax2ty) = Array.fold_left (fun accu oib ->
         let arity_wo_param =
           List.rev (List.skipn nparam (List.rev oib.mind_arity_ctxt))
         in
         let accu =
           traverse_context
             access gen Id.Set.empty obj param_ctx accu arity_wo_param
         in
         Array.fold_left (fun accu cst_typ ->
            let param_ctx, cst_typ_wo_param = Term.decompose_prod_n_decls nparam cst_typ in
            traverse access gen Id.Set.empty obj param_ctx accu cst_typ_wo_param)
          accu oib.mind_user_lc)
       accu mib.mind_packets
     in
     (* Maps all these dependencies to inductives and constructors*)
     let data =
       let contents = GlobRef.Set.remove firstind_ref contents in
       Array.fold_left_i (fun n data oib ->
       let ind = (mind, n) in
       let data = GlobRef.Map.add (GlobRef.IndRef ind) (Some contents) data in
       Array.fold_left_i (fun k data _ ->
         GlobRef.Map.add (GlobRef.ConstructRef (ind, k+1)) (Some contents) data
       ) data oib.mind_consnames) data mib.mind_packets
     in
     (data, ax2ty)
  in
  (GlobRef.Set.add obj curr, data, ax2ty)

(** Collects references in a rel_context. *)
and traverse_context access gen bound current ctx accu ctxt =
  snd (Context.Rel.fold_outside (fun decl (ctx, accu) ->
    match decl with
     | Context.Rel.Declaration.LocalDef (_,c,t) ->
          let accu = traverse access gen bound current ctx
              (traverse access gen bound current ctx accu t) c in
          let ctx = Context.Rel.add decl ctx in
          ctx, accu
     | Context.Rel.Declaration.LocalAssum (_,t) ->
          let accu = traverse access gen bound current ctx accu t in
          let ctx = Context.Rel.add decl ctx in
           ctx, accu) ctxt ~init:(ctx, accu))

let traverse access grs =
  let () = modcache := ModPath.Map.empty in
  let () = cache_init () in
  let env = Global.env () in
  let ans = List.fold_left (fun accu gr ->
    let _, (t, _) = UnivGen.fresh_global_instance UnivGen.Supply.empty env gr in
    traverse access (fresh_gen ()) Id.Set.empty gr Context.Rel.empty accu t
  ) (GlobRef.Set.empty, GlobRef.Map.empty, GlobRef.Map.empty) grs in
  let () = cache_clear () in
  ans

(** Hopefully bullet-proof function to recover the type of a constant. It just
    ignores all the universe stuff. There are many issues that can arise when
    considering terms out of any valid environment, so use with caution. *)
let type_of_constant cb = cb.Declarations.const_type

let uses_uip mib =
  Array.exists (fun mip ->
      Option.is_empty mip.mind_squashed
      && mip.mind_relevance == Sorts.Irrelevant
      && Array.length mip.mind_nf_lc = 1
      && List.length (fst mip.mind_nf_lc.(0)) = List.length mib.mind_params_ctxt)
    mib.mind_packets

let assumptions ?(add_opaque=false) ?(add_transparent=false) access st grs =
  let open Printer in
  (* Only keep the transitive dependencies *)
  let (_, graph, ax2ty) = traverse access grs in
  let open GlobRef in
  let has_impredicative_set = ref false in
  let has_rewrite_rules = ref false in
  let has_type_in_type = ref false in
  let has_unchecked_eliminations = ref false in
  let collect_theory_flags (tf : Declarations.typing_flags) =
    if tf.impredicative_set then has_impredicative_set := true;
    if not tf.check_universes then has_type_in_type := true;
    if not tf.check_eliminations then has_unchecked_eliminations := true
  in
  let fold obj contents accu = match obj with
  | VarRef id ->
    let decl = Global.lookup_named id in
    if Context.Named.Declaration.is_local_assum decl then
      let t = Context.Named.Declaration.get_type decl in
      ContextObjectMap.add (Variable id) t accu
    else accu
  | ConstRef kn ->
      let cb = lookup_constant kn in
      collect_theory_flags cb.const_typing_flags;
      begin match cb.const_body with
        | Symbol _ -> has_rewrite_rules := true
        | _ -> ()
      end;
      let accu =
        if cb.const_typing_flags.check_guarded then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Guarded obj, l)) Constr.mkProp accu
      in
      let accu =
        if cb.const_typing_flags.check_universes then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (TypeInType obj, l)) Constr.mkProp accu
      in
      let accu =
        if cb.const_typing_flags.check_eliminations then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UncheckedEliminations obj, l)) Constr.mkProp accu
      in
      let accu =
        if not cb.const_typing_flags.impredicative_set then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (ImpredicativeSet obj, l)) Constr.mkProp accu
      in
      let accu = match cb.const_body with
        | OpaqueDef o when Option.has_some contents && access.Global.access_unchecked o ->
          (* The body was read above, so its table is available. *)
          ContextObjectMap.add (Axiom (UncheckedOpaque kn, [])) Constr.mkProp accu
        | _ -> accu
      in
    if not (Option.has_some contents) then
      let t = type_of_constant cb in
      (* An opaque constant reaches this point only when its body could not
         be read. It is not an axiom, we just do not know what it assumes. *)
      if Declareops.is_opaque cb then
        ContextObjectMap.add (UnreachableOpaque kn) t accu
      else
        let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
        ContextObjectMap.add (Axiom (Constant kn,l)) t accu
    else if add_opaque && (Declareops.is_opaque cb || not (Structures.PrimitiveProjections.is_transparent_constant st kn)) then
      let t = type_of_constant cb in
      ContextObjectMap.add (Opaque kn) t accu
    else if add_transparent then
      let t = type_of_constant cb in
      ContextObjectMap.add (Transparent kn) t accu
    else
      accu
  | IndRef (m,_) | ConstructRef ((m,_),_) ->
      let mind = lookup_mind m in
      collect_theory_flags mind.mind_typing_flags;
      let accu =
        if mind.mind_typing_flags.check_positive then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Positive m, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_guarded then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (Guarded obj, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_universes then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (TypeInType obj, l)) Constr.mkProp accu
      in
      let accu =
        if mind.mind_typing_flags.check_eliminations then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UncheckedEliminations obj, l)) Constr.mkProp accu
      in
      let accu =
        if not (uses_uip mind) then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (UIP m, l)) Constr.mkProp accu
      in
      let accu =
        if not (Array.exists (fun mip -> mip.mind_relies_on_indices_not_mattering) mind.mind_packets) then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (IndicesNotMattering m, l)) Constr.mkProp accu
      in
      let accu =
        if not mind.mind_typing_flags.impredicative_set then accu
        else
          let l = try GlobRef.Map.find obj ax2ty with Not_found -> [] in
          ContextObjectMap.add (Axiom (ImpredicativeSet obj, l)) Constr.mkProp accu
      in
      accu
  in
  let map = GlobRef.Map.fold fold graph ContextObjectMap.empty in
  let theory = {
    has_impredicative_set = !has_impredicative_set;
    has_rewrite_rules = !has_rewrite_rules;
    has_type_in_type = !has_type_in_type;
    has_unchecked_eliminations = !has_unchecked_eliminations;
  } in
  (theory, map)
