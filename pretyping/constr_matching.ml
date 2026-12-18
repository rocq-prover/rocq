(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(*i*)
open Pp
open CErrors
open Util
open Names
open Constr
open Context
open Termops
open EConstr
open Vars
open Pattern
open Patternops
open Context.Rel.Declaration
open Ltac_pretype
(*i*)

(* Given a term with second-order variables in it,
   represented by Meta's, and possibly applied using [SOAPP] to
   terms, this function will perform second-order, binding-preserving,
   matching, in the case where the pattern is a pattern in the sense
   of Dale Miller.

   ALGORITHM:

   Given a pattern, we decompose it, flattening Cast's and apply's,
   recursing on all operators, and pushing the name of the binder each
   time we descend a binder.

   When we reach a first-order variable, we ask that the corresponding
   term's free-rels all be higher than the depth of the current stack.

   When we reach a second-order application, we ask that the
   intersection of the free-rels of the term and the current stack be
   contained in the arguments of the application, and in that case, we
   construct a LAMBDA with the names on the stack.

 *)

type binding_bound_vars = Id.Set.t
type bound_ident_map = Id.t Id.Map.t

exception PatternMatchingFailure

let warn_meta_collision =
  CWarnings.create ~name:"meta-collision" ~category:CWarnings.CoreCategories.ltac
         (fun name ->
          strbrk "Collision between bound variable " ++ Id.print name ++
            strbrk " and a metavariable of same name.")


let constrain sigma n (ids, m) ((names,seen as names_seen), terms as subst) =
  let open EConstr in
  try
    let (ids', m') = Id.Map.find n terms in
    if List.equal Id.equal ids ids' && eq_constr sigma m m' then subst
    else raise PatternMatchingFailure
  with Not_found ->
    let () = if Id.Map.mem n names then warn_meta_collision n in
    (names_seen, Id.Map.add n (ids, m) terms)

let add_binders na1 na2 binding_vars ((names,seen), terms as subst) =
  match na1, na2.binder_name with
  | Name id1, Name id2 when Id.Set.mem id1 binding_vars ->
    if Id.Map.mem id1 names then
      let () = Glob_ops.warn_variable_collision id1 in
      subst
    else
      let id2 = Namegen.next_ident_away id2 seen in
      let names = Id.Map.add id1 id2 names in
      let seen = Id.Set.add id2 seen in
      let () = if Id.Map.mem id1 terms then
        warn_meta_collision id1 in
      ((names,seen), terms)
  | _ -> subst

let rec build_lambda sigma vars ctx m = match vars with
| [] ->
  if Vars.closed0 sigma m then m else raise PatternMatchingFailure
| n :: vars ->
  (* change [ x1 ... xn y z1 ... zm |- t ] into
     [ x1 ... xn z1 ... zm |- lam y. t ] *)
  let pre, suf = List.chop (pred n) ctx in
  let (na, t, suf) = match suf with
  | [] -> assert false
  | (_, id, t) :: suf ->
     (map_annot Name.mk_name id, t, suf)
  in
  (* Check that the abstraction is legal by generating a transitive closure of
     its dependencies. *)
  let is_nondep t clear = match clear with
  | [] -> true
  | _ ->
    let rels = free_rels sigma t in
    let check i b = b || not (Int.Set.mem i rels) in
    List.for_all_i check 1 clear
  in
  let fold (_, _, t) clear = is_nondep t clear :: clear in
  (* Produce a list of booleans: true iff we keep the hypothesis *)
  let clear = List.fold_right fold pre [false] in
  let clear = List.drop_last clear in
  (* If the conclusion depends on a variable we cleared, failure *)
  let () = if not (is_nondep m clear) then raise PatternMatchingFailure in
  (* Create the abstracted term *)
  let fold (k, accu) keep =
    if keep then
      let k = succ k in
      (k, Some k :: accu)
    else (k, None :: accu)
  in
  let keep, shift = List.fold_left fold (0, []) clear in
  let shift = List.rev shift in
  let map = function
  | None -> mkProp (* dummy term *)
  | Some i -> mkRel (i + 1)
  in
  (* [x1 ... xn y z1 ... zm] -> [x1 ... xn f(z1) ... f(zm) y] *)
  let subst =
    List.map map shift @
    mkRel 1 ::
    List.mapi (fun i _ -> mkRel (i + keep + 2)) suf
  in
  let map i (na, id, c) =
    let i = succ i in
    let subst = List.skipn i subst in
    let subst = List.map (fun c -> Vars.lift (- i) c) subst in
    (na, id, substl subst c)
  in
  let pre = List.mapi map pre in
  let pre = List.filter_with clear pre in
  let m = substl subst m in
  let map i =
    if i > n then i - n + keep
    else match List.nth shift (i - 1) with
    | None ->
      (* We cleared a variable that we wanted to abstract! *)
      raise PatternMatchingFailure
    | Some k -> k
  in
  let vars = List.map map vars in
  (* Create the abstraction *)
  let m = mkLambda (na, Vars.lift keep t, m) in
  build_lambda sigma vars (pre @ suf) m

let rec extract_bound_aux k accu frels ctx = match ctx with
| [] -> accu
| (na, _, _) :: ctx ->
  if Int.Set.mem k frels then
    begin match na with
    | Name id ->
      let () = if Id.Set.mem id accu then raise PatternMatchingFailure in
      extract_bound_aux (k + 1) (Id.Set.add id accu) frels ctx
    | Anonymous -> raise PatternMatchingFailure
    end
  else extract_bound_aux (k + 1) accu frels ctx

let extract_bound_vars frels ctx =
  extract_bound_aux 1 Id.Set.empty frels ctx

let dummy_constr = EConstr.mkProp

let make_renaming ids = function
| (Name id, _, _) ->
  begin
    try EConstr.mkRel (List.index Id.equal id ids)
    with Not_found -> dummy_constr
  end
| _ -> dummy_constr

let push_binder na1 na2 t ctx =
  let id2 = map_annot (function
      | Name id2 -> id2
      | Anonymous ->
        let avoid = Id.Set.of_list (List.map (fun (_,id,_) -> id.binder_name) ctx) in
        Namegen.next_ident_away Namegen.default_non_dependent_ident avoid) na2
  in
  (na1, id2, t) :: ctx

(* This is an optimization of the main pattern-matching which shares
   the longest common prefix of the body and type of a fixpoint. The
   only practical effect at the time of writing is in binding variable
   names: these variable names must be bound only once since the user
   view at a fix displays only a (maximal) shared common prefix *)

let rec match_under_common_fix_binders sorec sigma binding_vars ctx ctx' env env' subst t1 t2 b1 b2 =
  match t1, EConstr.kind sigma t2, b1, EConstr.kind sigma b2 with
  | PProd(na1,c1,t1'), Prod(na2,c2,t2'), PLambda (_,c1',b1'), Lambda (na2',c2',b2') ->
     let ctx = push_binder na1 na2 c2 ctx in
     let ctx' = push_binder na1 na2' c2' ctx' in
     let env = EConstr.push_rel (LocalAssum (na2,c2)) env in
     let subst = sorec ctx env subst c1 c2 in
     let subst = sorec ctx env subst c1' c2' in
     let subst = add_binders na1 na2 binding_vars subst in
     match_under_common_fix_binders sorec sigma binding_vars
       ctx ctx' env env' subst t1' t2' b1' b2'
  | PLetIn(na1,c1,u1,t1), LetIn(na2,c2,u2,t2), PLetIn(_,c1',u1',b1), LetIn(na2',c2',u2',b2) ->
     let ctx = push_binder na1 na2 u2 ctx in
     let ctx' = push_binder na1 na2' u2' ctx' in
     let env = EConstr.push_rel (LocalDef (na2,c2,t2)) env in
     let subst = sorec ctx env subst c1 c2 in
     let subst = sorec ctx env subst c1' c2' in
     let subst = Option.fold_left (fun subst u1 -> sorec ctx env subst u1 u2) subst u1 in
     let subst = Option.fold_left (fun subst u1' -> sorec ctx env subst u1' u2') subst u1' in
     let subst = add_binders na1 na2 binding_vars subst in
     match_under_common_fix_binders sorec sigma binding_vars
       ctx ctx' env env' subst t1 t2 b1 b2
  | _ ->
     sorec ctx' env' (sorec ctx env subst t1 t2) b1 b2

let merge_binding sigma allow_bound_rels ctx n cT subst =
  let c = match ctx with
  | [] -> (* Optimization *)
    ([], cT)
  | _ ->
    let frels = free_rels sigma cT in
    if allow_bound_rels then
      let vars = extract_bound_vars frels ctx in
      let ordered_vars = Id.Set.elements vars in
      let rename binding = make_renaming ordered_vars binding in
      let renaming = List.map rename ctx in
      (ordered_vars, Vars.substl renaming cT)
    else
      let depth = List.length ctx in
      let min_elt = try Int.Set.min_elt frels with Not_found -> succ depth in
      if depth < min_elt then
        ([], Vars.lift (- depth) cT)
      else raise PatternMatchingFailure
  in
  constrain sigma n c subst

let matches_core env sigma allow_bound_rels (binding_vars, pat) c =
  let open EConstr in
  let rec sorec ctx env subst p t = match p, EConstr.repr_node sigma t with
  | _, Cast { term = t; _ } -> sorec ctx env subst p t
  | PSoApp (n, args), _ ->
    let fold (ans, seen) = function
    | PRel n ->
      let () = if Int.Set.mem n seen then user_err (str "Non linear second-order pattern") in
      (n :: ans, Int.Set.add n seen)
    | _ -> user_err (str "Only bound indices allowed in second order pattern matching.")
    in
    let relargs, relset = List.fold_left fold ([], Int.Set.empty) args in
    let frels = free_rels sigma t in
    if Int.Set.subset frels relset then
      constrain sigma n ([], build_lambda sigma relargs ctx t) subst
    else
      raise PatternMatchingFailure

  | PMeta (Some n), _ -> merge_binding sigma allow_bound_rels ctx n t subst

  | PMeta None, _ -> subst

  | PRef (GlobRef.VarRef v1), Var { id = v2; _ } ->
    if Id.equal v1 v2 then subst
    else raise PatternMatchingFailure

  | PVar v1, Var { id = v2; _ } ->
    if Id.equal v1 v2 then subst
    else raise PatternMatchingFailure

  | PRef (GlobRef.ConstRef cst1), Const { constant = (cst2, _); _ } ->
    if Environ.QConstant.equal env cst1 cst2 then subst
    else raise PatternMatchingFailure

  | PRef (GlobRef.IndRef ind1), Ind { inductive = (ind2, _); _ } ->
    if Environ.QInd.equal env ind1 ind2 then subst
    else raise PatternMatchingFailure

  | PRef (GlobRef.ConstructRef cst1), Construct { constructor = (cst2, _); _ } ->
    if Environ.QConstruct.equal env cst1 cst2 then subst
    else raise PatternMatchingFailure

  | PRel n1, Rel { index = n2; _ } ->
    if Int.equal n1 n2 then subst
    else raise PatternMatchingFailure

  | PSort ps, Sort { sort = s; _ } ->
    if UnivGen.QualityOrSet.equal ps (ESorts.quality_or_set sigma s) then subst
    else raise PatternMatchingFailure

  | PApp (p, [||]), _ -> sorec ctx env subst p t

  | PApp (PApp (h, a1), a2), _ ->
    sorec ctx env subst (PApp (h, Array.append a1 a2)) t

  | PApp (PMeta meta, args1), App { head = c2; args = args2; _ } ->
    let diff = Array.length args2 - Array.length args1 in
    if diff >= 0 then
      let args21, args22 = Array.chop diff args2 in
      let c = mkApp (c2, args21) in
      let subst = match meta with
      | None -> subst
      | Some n -> merge_binding sigma allow_bound_rels ctx n c subst
      in
      Array.fold_left2 (sorec ctx env) subst args1 args22
    else begin match EConstr.kind sigma c2 with
    (* Might be a projection on the right *)
    | Proj (pr, _, c) ->
      begin match Retyping.expand_projection env sigma pr c (Array.to_list args2) with
      | term -> sorec ctx env subst p term
      | exception Retyping.RetypeError _ -> raise PatternMatchingFailure
      end
    | _ -> raise PatternMatchingFailure
    end

  | PApp (c1, arg1), App { head = c2; args = arg2; _ } ->
    begin match c1, EConstr.kind sigma c2 with
    | PRef (GlobRef.ConstRef r), Proj (pr,_,c) when not (Environ.QConstant.equal env r (Environ.projection_repr_constant env (Projection.repr pr))) ->
      raise PatternMatchingFailure
    | PProj (pr1,c1), Proj (pr,_,c) ->
      let () = if not (Int.equal (Array.length arg1) (Array.length arg2) && Environ.QProjection.equal env pr1 pr) then raise PatternMatchingFailure in
      Array.fold_left2 (sorec ctx env) (sorec ctx env subst c1 c) arg1 arg2
    | _, Proj (pr,_,c) ->
      begin match Retyping.expand_projection env sigma pr c (Array.to_list arg2) with
      | term -> sorec ctx env subst p term
      | exception Retyping.RetypeError _ -> raise PatternMatchingFailure
      end
    | _ ->
      let () = if not (Int.equal (Array.length arg1) (Array.length arg2)) then raise PatternMatchingFailure in
      Array.fold_left2 (sorec ctx env) (sorec ctx env subst c1 c2) arg1 arg2
    end

  | PApp (c, args), Proj { proj = pr; term = c2; _ } ->
    begin match c with
    | PRef (GlobRef.ConstRef c1) when not (Environ.QConstant.equal env c1 (Environ.projection_repr_constant env (Projection.repr pr))) ->
      raise PatternMatchingFailure
    | _ ->
      begin match Retyping.expand_projection env sigma pr c2 [] with
      | term -> sorec ctx env subst p term
      | exception Retyping.RetypeError _ -> raise PatternMatchingFailure
      end
    end

  | PProj (p1, c1), Proj { proj = p2; term = c2; _ } ->
    if Environ.QProjection.equal env p1 p2 then sorec ctx env subst c1 c2
    else raise PatternMatchingFailure

  | PProd (na1, c1, d1), Prod { binder = na2; typ = c2; body = d2; _ } ->
    sorec (push_binder na1 na2 c2 ctx) (EConstr.push_rel (LocalAssum (na2,c2)) env)
      (add_binders na1 na2 binding_vars (sorec ctx env subst c1 c2)) d1 d2

  | PLambda (na1, c1, d1), Lambda { binder = na2; typ = c2; body = d2; _ } ->
    sorec (push_binder na1 na2 c2 ctx) (EConstr.push_rel (LocalAssum (na2,c2)) env)
      (add_binders na1 na2 binding_vars (sorec ctx env subst c1 c2)) d1 d2

  | PLetIn (na1, c1, Some t1, d1), LetIn { binder = na2; value = c2; typ = t2; body = d2; _ } ->
    sorec (push_binder na1 na2 t2 ctx) (EConstr.push_rel (LocalDef (na2,c2,t2)) env)
      (add_binders na1 na2 binding_vars (sorec ctx env (sorec ctx env subst c1 c2) t1 t2)) d1 d2

  | PLetIn (na1, c1, None, d1), LetIn { binder = na2; value = c2; typ = t2; body = d2; _ } ->
    sorec (push_binder na1 na2 t2 ctx) (EConstr.push_rel (LocalDef (na2,c2,t2)) env)
      (add_binders na1 na2 binding_vars (sorec ctx env subst c1 c2)) d1 d2

  | PIf (a1, b1, b1'), Case { info = ci; instance = u2; params = pms2; predicate = p2;
      invert = iv; scrutinee = a2; branches = ([|_; _|] as br2); _ } ->
    let (_, _, _, p2, _, _, br2) = EConstr.annotate_case env sigma (ci, u2, pms2, p2, iv, a2, br2) in
    let ctx_b2,b2 = br2.(0) in
    let ctx_b2',b2' = br2.(1) in
    let n = Context.Rel.length ctx_b2 in
    let n' = Context.Rel.length ctx_b2' in
    if Vars.noccur_between sigma 1 n b2 && Vars.noccur_between sigma 1 n' b2' then
      let f l (LocalAssum (na,t) | LocalDef (na,_,t)) = push_binder Anonymous na t l in
      let ctx_br = List.fold_left f ctx ctx_b2 in
      let ctx_br' = List.fold_left f ctx ctx_b2' in
      let b1 = lift_pattern n b1 and b1' = lift_pattern n' b1' in
      sorec ctx_br' (push_rel_context ctx_b2' env)
        (sorec ctx_br (push_rel_context ctx_b2 env)
            (sorec ctx env subst a1 a2) b1 b2) b1' b2'
    else
      raise PatternMatchingFailure

  | PCase (ci1, p1, a1, br1), Case { info = ci2; instance = u2; params = pms2; predicate = p2;
      invert = iv; scrutinee = a2; branches = br2; _ } ->
    let (_, _, _, (p2,_), _, _, br2) = EConstr.annotate_case env sigma (ci2, u2, pms2, p2, iv, a2, br2) in
    let n2 = Array.length br2 in
    let () = match ci1.cip_ind with
    | None -> ()
    | Some ind1 ->
      (* ppedrot: Something spooky going here. The comparison used to be
          the generic one, so I may have broken something. *)
      if not (Environ.QInd.equal env ind1 ci2.ci_ind) then raise PatternMatchingFailure
    in
    let () =
      if not ci1.cip_extensible && not (Int.equal (List.length br1) n2)
      then raise PatternMatchingFailure
    in
    let sorec_under_ctx subst (n, c1) (decls, c2) =
      let env = push_rel_context decls env in
      let rec fold (ctx, subst) nas decls = match nas, decls with
      | [], _ ->
        (* Historical corner case: less bound variables are allowed in
          destructuring let-bindings. See #13735. *)
          (ctx, subst)
      | na1 :: nas, d :: decls ->
        let na2 = Context.Rel.Declaration.get_annot d in
        let t = Context.Rel.Declaration.get_type d in
        let ctx = push_binder na1 na2 t ctx in
        let subst = add_binders na1 na2 binding_vars subst in
        fold (ctx, subst) nas decls
      | _, [] ->
        assert false
      in
      let ctx, subst = fold (ctx, subst) (Array.to_list n) (List.rev decls) in
      sorec ctx env subst c1 c2
    in
    let chk_branch subst (j,n,c) =
      (* (ind,j+1) is normally known to be a correct constructor
          and br2 a correct match over the same inductive *)
      assert (j < n2);
      sorec_under_ctx subst (n, c) br2.(j)
    in
    let subst = sorec ctx env subst a1 a2 in
    let subst = match p1 with
    | None -> subst
    | Some p1 -> sorec_under_ctx subst p1 p2
    in
    List.fold_left chk_branch subst br1

  | PFix ((ln1, i1),(lna1, tl1, bl1)), Fix { fix = ((ln2, i2),(lna2, tl2, bl2)); _ } ->
    let () = if not (Array.equal Int.equal ln1 ln2 && Int.equal i1 i2) then raise PatternMatchingFailure in
    let ctx' = Array.fold_left3 (fun ctx na1 na2 t2 -> push_binder na1 na2 t2 ctx) ctx lna1 lna2 tl2 in
    let env' = Array.fold_left2 (fun env na2 c2 -> EConstr.push_rel (LocalAssum (na2,c2)) env) env lna2 tl2 in
    let subst = Array.fold_left4 (match_under_common_fix_binders sorec sigma binding_vars ctx ctx' env env') subst tl1 tl2 bl1 bl2 in
    Array.fold_left2 (fun subst na1 na2 -> add_binders na1 na2 binding_vars subst) subst lna1 lna2

  | PCoFix (i1, (lna1, tl1, bl1)), CoFix { cofix = (i2, (lna2, tl2, bl2)); _ } ->
    let () = if not (Int.equal i1 i2) then raise PatternMatchingFailure in
    let ctx' = Array.fold_left3 (fun ctx na1 na2 t2 -> push_binder na1 na2 t2 ctx) ctx lna1 lna2 tl2 in
    let env' = Array.fold_left2 (fun env na2 c2 -> EConstr.push_rel (LocalAssum (na2,c2)) env) env lna2 tl2 in
    let subst = Array.fold_left4 (match_under_common_fix_binders sorec sigma binding_vars ctx ctx' env env') subst tl1 tl2 bl1 bl2 in
    Array.fold_left2 (fun subst na1 na2 -> add_binders na1 na2 binding_vars subst) subst lna1 lna2

  | PEvar (c1, args1), Evar { evar = (c2, args2); _ } ->
    let () = if not (Evar.equal c1 c2) then raise PatternMatchingFailure in
    let args2 = Evd.expand_existential sigma (c2, args2) in
    List.fold_left2 (sorec ctx env) subst args1 args2

  | PInt i1, Int { value = i2; _ } ->
    if Uint63.equal i1 i2 then subst
    else raise PatternMatchingFailure

  | PFloat f1, Float { value = f2; _ } ->
    if Float64.equal f1 f2 then subst
    else raise PatternMatchingFailure

  | PString s1, String { value = s2; _ } ->
    if Pstring.equal s1 s2 then subst
    else raise PatternMatchingFailure

  | PArray (pt, pdef, pty), Array { instance = _u; values = t; default = def; typ = ty; _ } ->
    let () = if not (Int.equal (Array.length pt) (Array.length t)) then raise PatternMatchingFailure in
    sorec ctx env (sorec ctx env (Array.fold_left2 (sorec ctx env) subst pt t) pdef def) pty ty

  | (PRef _ | PVar _ | PRel _ | PApp _ | PProj _ | PLambda _
      | PProd _ | PLetIn _ | PSort _ | PIf _ | PCase _
      | PFix _ | PCoFix _| PEvar _ | PInt _ | PFloat _
      | PString _ | PArray _), _ -> raise PatternMatchingFailure

  | PExtra e, _ -> Util.Empty.abort e

  in
  sorec [] env ((Id.Map.empty, Id.Set.empty), Id.Map.empty) pat c

let matches_core_closed env sigma pat c =
  let names, subst = matches_core env sigma false pat c in
  (fst names, Id.Map.map snd subst)

let extended_matches env sigma pat c =
  let (names,_), subst = matches_core env sigma true pat c in
  names, subst

let matches env sigma pat c =
  snd (matches_core_closed env sigma (Id.Set.empty,pat) c)

type context = constr Lazy.t

let special_meta = (-1)

let empty_context = Lazy.from_val (mkMeta special_meta)
let repr_context c = Lazy.force c
let instantiate_context ctxt c =
  let ctxt = EConstr.Unsafe.to_constr (Lazy.force ctxt) in
  let c = EConstr.Unsafe.to_constr c in
  EConstr.of_constr (subst_meta [special_meta, c] ctxt)

type matching_result =
    { m_sub : bound_ident_map * patvar_map;
      m_ctx : context; }

let mkresult s c n = IStream.Cons ( { m_sub=s; m_ctx=c; } , (IStream.thunk n) )

let isPMeta = function PMeta _ -> true | _ -> false

let matches_head env sigma pat c =
  let open EConstr in
  let head =
    match pat, EConstr.kind sigma c with
    | PApp (c1,arg1), App (c2,arg2) ->
        if isPMeta c1 then c else
        let n1 = Array.length arg1 in
        if n1 < Array.length arg2 then mkApp (c2,Array.sub arg2 0 n1) else c
    | c1, App (c2,arg2) when not (isPMeta c1) -> c2
    | _ -> c in
  matches env sigma pat head

(* What every term matching a pattern must contain, as far as the summary
   stored in terms can tell. Matching is syntactic, so each global constant,
   variable or projection of the pattern has to face a node of the same kind in
   the term, up to two expansions done on the term side: a [Proj] node is
   expanded to the application of its constant to parameters found by retyping
   (which may contain anything), and the instance of an evar is completed and
   its body looked through. Hence a term with neither [Proj] nor [Evar] and
   without any [Const] (resp. [Var]) has no subterm matching a pattern that
   mentions a constant (resp. a variable). *)
let cannot_match_subterm_of (_, pat) =
  let ind = ref false and cstr = ref false in
  let rec scan ((cst, var, prj) as acc) = function
  | PRef (GlobRef.ConstRef c) -> (cst lor Constr.const_bucket c, var, prj)
  | PRef (GlobRef.VarRef _) | PVar _ -> (cst, true, prj)
  | PRef (GlobRef.IndRef _) -> ind := true; acc
  | PRef (GlobRef.ConstructRef _) -> cstr := true; acc
  | PRel _ | PSort _ | PMeta _
  | PInt _ | PFloat _ | PString _ -> acc
  | PEvar (_, l) | PSoApp (_, l) -> List.fold_left scan acc l
  | PApp (h, args) -> Array.fold_left scan (scan acc h) args
  | PProj (_, c) -> scan (cst, var, true) c
  | PLambda (_, a, b) | PProd (_, a, b) | PLetIn (_, a, None, b) -> scan (scan acc a) b
  | PLetIn (_, a, Some t, b) -> scan (scan (scan acc a) t) b
  | PIf (a, b, c) -> scan (scan (scan acc a) b) c
  | PCase (_, p, a, brs) ->
    let acc = match p with None -> acc | Some (_, p) -> scan acc p in
    List.fold_left (fun acc (_, _, b) -> scan acc b) (scan acc a) brs
  | PFix (_, (_, tl, bl)) | PCoFix (_, (_, tl, bl)) ->
    Array.fold_left scan (Array.fold_left scan acc tl) bl
  | PArray (t, def, ty) -> scan (scan (Array.fold_left scan acc t) def) ty
  | PExtra e -> Util.Empty.abort e
  in
  let (cst, var, prj) = scan (0, false, false) pat in
  let ind = !ind and cstr = !cstr in
  if not (cst <> 0 || var || prj || ind || cstr) then (fun _ -> false)
  else fun c ->
    let c = EConstr.Unsafe.to_constr c in
    not (Constr.may_have_evar c)
    && ((prj && not (Constr.may_have_proj c))
        || (not (Constr.may_have_proj c)
            && ((cst land Constr.const_buckets c <> cst)
                || (ind && not (Constr.may_have_ind c))
                || (cstr && not (Constr.may_have_construct c))
                || (var && not (Constr.may_have_var c)))))

(* Tells if it is an authorized occurrence and if the instance is closed *)
let authorized_occ env sigma closed pat c mk_ctx =
  try
    let subst = matches_core_closed env sigma pat c in
    if closed && Id.Map.exists (fun _ c -> not (closed0 sigma c)) (snd subst)
    then (fun next -> next ())
    else (fun next -> mkresult subst (lazy (mk_ctx (mkMeta special_meta))) next)
  with PatternMatchingFailure -> (fun next -> next ())

let subargs env v = Array.map_to_list (fun c -> (env, c)) v

(* Tries to match a subterm of [c] with [pat] *)
let sub_match ?(closed=true) env sigma pat c =
  let open EConstr in
  let hopeless = cannot_match_subterm_of pat in
  let rec aux env c mk_ctx next =
  if hopeless c then next () else
  let here = authorized_occ env sigma closed pat c mk_ctx in
  let next () = match EConstr.kind sigma c with
  | Cast (c1,k,c2) ->
      let next_mk_ctx = function
      | [c1] -> mk_ctx (mkCast (c1, k, c2))
      | _ -> assert false
      in
      try_aux [env, c1] next_mk_ctx next
  | Lambda (x,c1,c2) ->
      let next_mk_ctx = function
      | [c1; c2] -> mk_ctx (mkLambda (x, c1, c2))
      | _ -> assert false
      in
      let env' = EConstr.push_rel (LocalAssum (x,c1)) env in
      try_aux [(env, c1); (env', c2)] next_mk_ctx next
  | Prod (x,c1,c2) ->
      let next_mk_ctx = function
      | [c1; c2] -> mk_ctx (mkProd (x, c1, c2))
      | _ -> assert false
      in
      let env' = EConstr.push_rel (LocalAssum (x,c1)) env in
      try_aux [(env, c1); (env', c2)] next_mk_ctx next
  | LetIn (x,c1,t,c2) ->
      let next_mk_ctx = function
      | [c1; c2] -> mk_ctx (mkLetIn (x, c1, t, c2))
      | _ -> assert false
      in
      let env' = EConstr.push_rel (LocalDef (x,c1,t)) env in
      try_aux [(env, c1); (env', c2)] next_mk_ctx next
  | App (c1,lc) ->
     let lc1 = Array.sub lc 0 (Array.length lc - 1) in
     let app = mkApp (c1,lc1) in
     let mk_ctx = function
       | [app';c] -> mk_ctx (mkApp (app',[|c|]))
       | _ -> assert false in
     try_aux [(env, app); (env, Array.last lc)] mk_ctx next
  | Case (ci,u,pms,hd0,iv,c1,lc0) ->
      let (mib, mip) = Inductive.lookup_mind_specif env ci.ci_ind in
      let (_, (hd,hdr), _, _, br) = expand_case env sigma (ci, u, pms, hd0, iv, c1, lc0) in
      let hd =
        let (ctx, hd) = decompose_lambda_decls sigma hd in
        (push_rel_context ctx env, hd)
      in
      let map i br =
        let decls = mip.Declarations.mind_consnrealdecls.(i) in
        let (ctx, c) = decompose_lambda_n_decls sigma decls br in
        (push_rel_context ctx env, c)
      in
      let lc = Array.to_list (Array.mapi map br) in
      let next_mk_ctx = function
      | c1 :: rem ->
        let pms, rem = List.chop (Array.length pms) rem in
        let pms = Array.of_list pms in
        let hd, lc = match rem with [] -> assert false | x :: l -> (x, l) in
        let hd = (fst (fst hd0), hd) in
        let map_br (nas, _) br = (nas, br) in
        mk_ctx (mkCase (ci,u,pms,(hd,hdr),iv,c1,Array.map2 map_br lc0 (Array.of_list lc)))
      | _ -> assert false
      in
      let sub = (env, c1) :: Array.fold_right (fun c accu -> (env, c) :: accu) pms (hd :: lc) in
      try_aux sub next_mk_ctx next
  | Fix (indx,(names,types,bodies as recdefs)) ->
    let nb_fix = Array.length types in
    let next_mk_ctx le =
      let (ntypes,nbodies) = CList.chop nb_fix le in
      mk_ctx (mkFix (indx,(names, Array.of_list ntypes, Array.of_list nbodies))) in
    let env' = push_rec_types recdefs env in
    let sub = subargs env types @ subargs env' bodies in
    try_aux sub next_mk_ctx next
  | CoFix (i,(names,types,bodies as recdefs)) ->
    let nb_fix = Array.length types in
    let next_mk_ctx le =
      let (ntypes,nbodies) = CList.chop nb_fix le in
      mk_ctx (mkCoFix (i,(names, Array.of_list ntypes, Array.of_list nbodies))) in
    let env' = push_rec_types recdefs env in
    let sub = subargs env types @ subargs env' bodies in
    try_aux sub next_mk_ctx next
  | Proj (p,_,c') ->
    begin match Retyping.expand_projection env sigma p c' [] with
    | term -> aux env term mk_ctx next
    | exception Retyping.RetypeError _ -> next ()
    end
  | Array(u, t, def, ty) ->
    let next_mk_ctx = function
    | def :: ty :: l -> mk_ctx (mkArray(u, Array.of_list l, def, ty))
    | _ -> assert false
    in
    let sub = (env,def) :: (env,ty) :: subargs env t in
    try_aux sub next_mk_ctx next
  | Construct _|Ind _|Evar _|Const _|Rel _|Meta _|Var _|Sort _|Int _|Float _|String _ ->
    next ()
  in
  here next

  (* Tries [sub_match] for all terms in the list *)
  and try_aux lc mk_ctx next =
    let rec try_sub_match_rec lacc lc =
      match lc with
      | [] -> next ()
      | (env, c) :: tl ->
        let mk_ctx ce = mk_ctx (List.rev_append lacc (ce :: List.map snd tl)) in
        let next () = try_sub_match_rec (c :: lacc) tl in
        aux env c mk_ctx next
    in
    try_sub_match_rec [] lc in
  let lempty () = IStream.Nil in
  let result () = aux env c (fun x -> x) lempty in
  IStream.thunk result

let match_subterm env sigma pat c = sub_match env sigma pat c

let is_matching env sigma pat c =
  try let _ = matches env sigma pat c in true
  with PatternMatchingFailure -> false

let is_matching_head env sigma pat c =
  try let _ = matches_head env sigma pat c in true
  with PatternMatchingFailure -> false

let is_matching_appsubterm ?(closed=true) env sigma pat c =
  let pat = (Id.Set.empty,pat) in
  let results = sub_match ~closed env sigma pat c in
  not (IStream.is_empty results)

let cache_size = 1 lsl 18

type subterm_cache_entry =
| Missing
| Found of { term: Evd.econstr; result: bool; }

type subterm_cache = subterm_cache_entry array ref

let make_subterm_cache () = ref (Array.make cache_size Missing)

(* A bounded hash of the top of the term.  Any function of a term agrees with
   [==]; what this one has to be is O(1), where [Constr.hash] walks the whole
   term.  Every name hash it uses is a memoized field. *)
let rec hash_top n sigma c =
  let open Hashset.Combine in
  let open EConstr in
  let sub c = if n <= 1 then 0 else hash_top (n - 1) sigma c in
  match kind sigma c with
  | Const (kn, _) -> combinesmall 1 (Constant.UserOrd.hash kn)
  | Ind ((mi, i), _) -> combinesmall 2 (combine (MutInd.UserOrd.hash mi) i)
  | Construct (((mi, i), j), _) ->
    combinesmall 3 (combine3 (MutInd.UserOrd.hash mi) i j)
  | Var id -> combinesmall 4 (Id.hash id)
  | Rel i -> combinesmall 5 i
  | App (f, args) ->
    let k = Array.length args in
    combinesmall 6
      (combine3 (sub f) k (if Int.equal k 0 then 0 else sub args.(k - 1)))
  | Lambda (_, t, b) -> combinesmall 7 (combine (sub t) (sub b))
  | Prod (_, t, b) -> combinesmall 8 (combine (sub t) (sub b))
  | LetIn (_, b, t, c) -> combinesmall 9 (combine3 (sub b) (sub t) (sub c))
  | Proj (p, _, c) ->
    combinesmall 10 (combine (Projection.UserOrd.hash p) (sub c))
  | Case (ci, _, _, _, _, c, br) ->
    combinesmall 11 (combine3 (Ind.UserOrd.hash ci.Constr.ci_ind)
                       (Array.length br) (sub c))
  | Cast (c, _, _) -> combinesmall 12 (sub c)
  | Fix (_, (_, tl, _)) -> combinesmall 13 (Array.length tl)
  | CoFix (_, (_, tl, _)) -> combinesmall 14 (Array.length tl)
  | Array (_, t, _, _) -> combinesmall 15 (Array.length t)
  | Int i -> combinesmall 16 (Uint63.hash i)
  | Float _ -> 17
  | String _ -> 18
  | Sort _ -> 19
  | Meta i -> combinesmall 20 i
  | Evar _ -> 21

let hash_top sigma c = hash_top 3 sigma c

let sub_match_cached cache env sigma pat c =
  let open EConstr in
  let hopeless = cannot_match_subterm_of pat in
  let rec aux env c =
  if hopeless c then false else
  let hash = hash_top sigma c land (cache_size - 1) in
  let keys = !cache in
  let (cache_hit, cached_result) = match Array.unsafe_get keys hash with
  | Found {term; result} -> (term == c, result)
  | Missing -> (false, false)
  in
  if cache_hit then
    cached_result
  else begin
    let here = (try
      let _ = matches_core_closed env sigma pat c in true
    with PatternMatchingFailure -> false)
    in
    let next () = match EConstr.kind sigma c with
    | Cast (c1,k,c2) -> try_aux [env, c1]
    | Lambda (x,c1,c2) ->
        let env' = EConstr.push_rel (LocalAssum (x,c1)) env in
        try_aux [(env, c1); (env', c2)]
    | Prod (x,c1,c2) ->
        let env' = EConstr.push_rel (LocalAssum (x,c1)) env in
        try_aux [(env, c1); (env', c2)]
    | LetIn (x,c1,t,c2) ->
        let env' = EConstr.push_rel (LocalDef (x,c1,t)) env in
        try_aux [(env, c1); (env', c2)]
    | App (c1,lc) ->
      let lc1 = Array.sub lc 0 (Array.length lc - 1) in
      let app = mkApp (c1,lc1) in
      try_aux [(env, app); (env, Array.last lc)]
    | Case (ci,u,pms,hd0,iv,c1,lc0) ->
        let (mib, mip) = Inductive.lookup_mind_specif env ci.ci_ind in
        let (_, (hd,hdr), _, _, br) = expand_case env sigma (ci, u, pms, hd0, iv, c1, lc0) in
        let hd =
          let (ctx, hd) = decompose_lambda_decls sigma hd in
          (push_rel_context ctx env, hd)
        in
        let map i br =
          let decls = mip.Declarations.mind_consnrealdecls.(i) in
          let (ctx, c) = decompose_lambda_n_decls sigma decls br in
          (push_rel_context ctx env, c)
        in
        let lc = Array.to_list (Array.mapi map br) in
        let sub = (env, c1) :: Array.fold_right (fun c accu -> (env, c) :: accu) pms (hd :: lc) in
        try_aux sub
    | Fix (indx,(names,types,bodies as recdefs)) ->
      let env' = push_rec_types recdefs env in
      let sub = subargs env types @ subargs env' bodies in
      try_aux sub
    | CoFix (i,(names,types,bodies as recdefs)) ->
      let env' = push_rec_types recdefs env in
      let sub = subargs env types @ subargs env' bodies in
      try_aux sub
    | Proj (p,_,c') ->
      begin match Retyping.expand_projection env sigma p c' [] with
      | term -> aux env term
      | exception Retyping.RetypeError _ -> false
      end
    | Array(u, t, def, ty) ->
      let sub = (env,def) :: (env,ty) :: subargs env t in
      try_aux sub
    | Construct _|Ind _|Evar _|Const _|Rel _|Meta _|Var _|Sort _|Int _|Float _|String _ -> false
    in
    let result = here || next() in
    Array.unsafe_set keys hash (Found {term = c; result}); (* add result to the cache *)
    result
  end

  (* Tries [sub_match] for all terms in the list *)
  and try_aux lc =
    let rec try_sub_match_rec lc =
      match lc with
      | [] -> false
      | (env, c) :: tl -> aux env c || try_sub_match_rec tl
    in
    try_sub_match_rec lc in
  aux env c

let is_matching_appsubterm_cached cache env sigma pat c =
  let pat = (Id.Set.empty,pat) in
  sub_match_cached cache env sigma pat c
