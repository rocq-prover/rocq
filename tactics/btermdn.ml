(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Util
open Constr
open Names
open Pattern

let debug = CDebug.create ~name:"dnet-decomp" ()

(* Discrimination nets with bounded depth.
   See the module dn.ml for further explanations.
   Eduardo (5/8/97). *)

let dnet_depth = ref 8

type term_label =
| GRLabel of GlobRef.t
| ProjLabel of Projection.Repr.t * int
 (** [ProjLabel (p, n)] represents a possibly partially applied projection [p]
     with [n] arguments missing to be fully applied. [n] is always zero for
     labels derived from [Proj] terms but can be greater than zero for labels
     derived from compatibility constants. *)
| ProdLabel
| SortLabel
| CaseLabel
| LamLabel

let compare_term_label t1 t2 = match t1, t2 with
| GRLabel gr1, GRLabel gr2 -> GlobRef.UserOrd.compare gr1 gr2
| ProjLabel (p1, n1), ProjLabel (p2, n2) ->
  let c = Int.compare n1 n2 in
  if c <> 0 then c else
    (Projection.Repr.UserOrd.compare p1 p2)
| _ -> Stdlib.compare t1 t2 (** OK *)

let pr_term_label (l : term_label) =
  let open Pp in
  match l with
  | GRLabel gr ->
    str "GRLabel(" ++ GlobRef.print gr ++ str ")"
  | ProjLabel (proj, i) ->
    str "ProjLabel(" ++ Projection.Repr.print proj ++ str ", " ++ int i ++ str ")"
  | ProdLabel -> str "ProdLabel"
  | SortLabel -> str "SortLabel"
  | CaseLabel -> str "CaseLabel"
  | LamLabel -> str "LamLabel"

type 'res lookup_res = 'res Dn.lookup_res = Label of 'res | Nothing | Everything

let pr_lookup_res pr_res r =
  let open Pp in
  match r with
  | Label lbl ->
    str "Label(" ++ hv 2 (pr_res lbl) ++ str ")"
  | Nothing -> str "Nothing"
  | Everything -> str "Everything"


(* let eta_reduce = Reductionops.shrink_eta *)

let evaluable_constant c env ts =
  (* This is a hack to work around a broken Print Module implementation, see
     bug #2668. *)
  (if Environ.mem_constant c env then Environ.evaluable_constant c env else true) &&
  (match ts with None -> true | Some ts -> Structures.PrimitiveProjections.is_transparent_constant ts c)

let evaluable_named id env ts =
  (try Environ.evaluable_named id env with Not_found -> true) &&
  (match ts with None -> true | Some ts -> TransparentState.is_transparent_variable ts id)

let evaluable_projection p _env ts =
  (match ts with None -> true | Some ts -> TransparentState.is_transparent_projection ts p)

let decomp_constant (c : Names.Constant.t) (args : 'a list) :
  (Names.Projection.Repr.t * int) option * 'a list =
  match Structures.PrimitiveProjections.find_opt c with
  | None -> (None, args)
  | Some p ->
    let n_args_needed = Names.Projection.Repr.npars p + 1 in (* +1 for the record value itself *)
    let n_args_given = List.length args in
    let n_args_missing = max (n_args_needed - n_args_given) 0 in
    let n_args_drop = min (n_args_needed - 1) n_args_given in (* we do not drop the record value from the stack *)
    (Some (p, n_args_missing), List.skipn n_args_drop args)

let label_of_opaque_constant c stack =
  match decomp_constant c stack with
  | (None, stack) -> (GRLabel (ConstRef c), stack)
  | (Some (p, i), stack) -> (ProjLabel (p,i), stack)

type constr_res = (term_label * partial_constr list) lookup_res
and partial_constr =
  | Constr of EConstr.t
  | PartialConstr of constr_res

let rec pr_constr_res pr_constr (cr : constr_res) =
  let open Pp in
  let pr_partial_constr (pc : partial_constr) =
    match pc with
    | Constr c ->
      str "Constr(" ++ hv 2 (pr_constr c) ++ str ")"
    | PartialConstr pc ->
      str "PartialConstr([" ++ hv 2 (pr_constr_res pr_constr pc) ++ str "])"
  in
  let aux (lbl, pcs) =
    pr_term_label lbl ++
    str "," ++
    prlist_with_sep
      (fun () -> str ",")
      pr_partial_constr
      pcs
  in
  pr_lookup_res aux cr

let decomp_lambda_constr env sigma ts decomp : EConstr.t -> EConstr.t -> constr_res =
  let res ds p =
    match ds with
    | [] -> assert false
    | ty :: ds ->
      let acc = Label (LamLabel, [Constr ty; p]) in
      let fn acc ty = (Label (LamLabel, [Constr ty; PartialConstr acc])) in
      let res = List.fold_left fn acc ds in
      res
  in
  let rec decomp_app c stack =
    let k = EConstr.kind sigma c in
    match k with
    | App (f, args) -> decomp_app f (Array.to_list args @ stack)
    | Const (c, _) -> (k, decomp_constant c stack)
    | Proj (p, b, c) -> (k, (Some (Projection.repr p, 0), c :: stack))
    | _ -> (k, (None, stack))
  in
  let rec go numds ds p  : constr_res =
    match decomp_app p [] with
    | (Lambda (_, ty, c), (None, [])) ->
      let ds = ty :: ds in
      go (numds + 1) ds c
    | (_, (None, [])) ->        (* this is neither a lambda nor an application *)
      begin
        match decomp [] p with
        | _ when ds = [] -> assert false
        | Label _ ->
          (* there are left-over lambdas and the body is discriminating *)
          res ds (Constr p)
        | Nothing | Everything -> Everything
      end
    | (_ as f, (None, args)) -> (* this is an application whose head [f] is not a projection *)
      let nargs = List.length args in
      let n = min numds nargs in
      let ds = List.skipn n ds in
      let args = List.firstn (nargs - n) args in
      let p = EConstr.mkApp (EConstr.of_kind f, Array.of_list args) in
      let p = EConstr.Vars.lift (-n) p in
      begin
        match decomp [] p with
        | _ as c when ds = [] ->
          c (* no more remaining lambdas  *)
        | Label _ -> res ds (Constr p)
        | Nothing | Everything -> Everything
      end
    | (_, (Some (p, _), _)) when evaluable_projection p env ts ->
      Everything
    | (_, (Some (p, args_missing), args)) ->
      (* We have [num_params + |args| - args_missing] virtual arguments left. *)
      let params = Projection.Repr.npars p in
      let nargs = List.length args in
      let total_nargs = params + nargs - args_missing in
      let n = min numds total_nargs in
      let ds = List.skipn n ds in
      let args = List.firstn (max 0 (nargs - n)) args in
      let args = List.map (fun c -> Constr c) args in
      let args_missing = args_missing + (max 0 (n - nargs)) in
      let p = Label (ProjLabel (p, args_missing), args) in
      begin
        match ds with
        | [] -> p
        | _ -> res ds (PartialConstr p)
      end
  in
  fun ty -> go 1 [ty]

(* The pattern view functions below try to overapproximate βι-neutral terms up
   to η-conversion. Some historical design choices are still incorrect w.r.t. to
   this specification. TODO: try to make them follow the spec. *)

let unfold_flags ts =
  let ts = match ts with None -> TransparentState.full | Some ts -> ts in
  (* Only use betadeltazeta, iota and fix are computationally explosive *)
  RedFlags.red_add_transparent
    RedFlags.(mkflags [fBETA; fDELTA; fZETA]) ts

(* Head of a transparent constant body, reduced under its lambdas. Only heads
   no conversion can unfold become labels, as e.g. auto converts closed terms
   with full transparency. *)
type approx =
| SStar
(** Matches anything *)
| SRigid of term_label * approx list
(** Application of a rigid head *)
| SArg of int * int
(** SArg (k, nargs) is the neutral application of the variable Rel (n - k) bound
    under n binders to [nargs] arguments *)
| SProj of Projection.Repr.t * approx * int
(** SProj (p, c, n) is the projection of [c], applied to [n] arguments *)
| SLam of lazy_lam
(** An abstraction that is not applied in the body *)
| SCase of int * int * lazy_case
(** [SCase (k, nargs, lc)] is a case on a variable, see {!SArg}, applied to
    [nargs] arguments. *)

(** When a constant containing a match is cached we do not know which
    constructor the argument will be, so no branch is examined at first. When a
    lookup finds constructor [i + 1] in that argument, branch [i] is examined
    once and the result is stored in [lc_memo.(i)].

    Example: for [Definition sel b x := match b with true => f x | false => x end],
    the constant has [lc_n = 2] arguments. A branch can use these two arguments
    and also the arguments of its constructor. In the result for a branch,
    [SArg (j, _)] with [j < lc_n] is argument [j] of the constant, and
    [SArg (lc_n + j, _)] is argument [j] of the constructor (parameters of the
    inductive type not counted). *)
and lazy_case = {
  lc_ctx : EConstr.rel_context; (** binders of the constant body around the case *)
  lc_case : EConstr.case;
  lc_n : int; (** number of arguments of the constant *)
  lc_depth : int; (** depth that remains for the branches *)
  lc_memo : approx option array; (** results for the branches examined so far *)
}

(** An abstraction in the body of a constant, kept so that it can be examined
    when a lookup gives arguments to it. In the result, [ll_memo = Some (m, s)],
    the [m] bound variables are the arguments after the [ll_n] arguments of the
    constant, see {!lazy_case}. *)
and lazy_lam = {
  ll_ctx : EConstr.rel_context; (** binders of the constant body around the abstraction *)
  ll_lam : CClosure.fconstr; (** the abstraction, in the machine of CClosure *)
  ll_n : int; (** number of arguments of the constant *)
  ll_depth : int; (** depth that remains for the body *)
  mutable ll_memo : (int * approx) option;
}

let approx_depth = 4

(* The reduction stays in the machine of CClosure: a term is examined as a head
   and a stack, and an argument is reduced only when it is examined. The weak
   head normal form is never read back as a term, because it can be very large
   (a record with all its fields) when the approximation needs a few nodes. *)
type stack_item =
| IApp of CClosure.fconstr list
| IProj of Projection.Repr.t
| ICase of CClosure.stack_member
| IOther

let rec approximate env sigma ts n depth t =
  let infos = Evarutil.create_clos_infos env sigma (unfold_flags ts) in
  let tab = CClosure.create_tab () in
  approx_fconstr env sigma ts infos tab n depth (CClosure.inject (EConstr.Unsafe.to_constr t))

and approx_fconstr env sigma ts infos tab n depth m =
  if Int.equal depth 0 then SStar else
  match CClosure.whd_stack infos tab m [] with
  | exception e when CErrors.noncritical e -> SStar
  | (h, stk) ->
    (* From the outside to the inside. A shift applies to all that is inside. *)
    let lift l a = if Int.equal l 0 then a else CClosure.lift_fconstr l a in
    let rec items l acc = function
    | [] -> (l, acc)
    | CClosure.Zshift k :: stk -> items (l + k) acc stk
    | CClosure.Zupdate _ :: stk -> items l acc stk
    | CClosure.Zapp a :: stk -> items l (IApp (Array.map_to_list (lift l) a) :: acc) stk
    | CClosure.Zproj (p, _) :: stk -> items l (IProj (CClosure.cval p) :: acc) stk
    | (CClosure.ZcaseT _ as c) :: stk -> items l (ICase c :: acc) stk
    | (CClosure.Zfix _ | CClosure.Zprimitive _) :: stk -> items l (IOther :: acc) stk
    in
    (* [outer] has the outermost item first *)
    let l, outer = items 0 [] (List.rev stk) in
    let outer = List.rev outer in
    let rec args acc = function
    | IApp a :: rest -> args (a @ acc) rest
    | rest -> (acc, rest)
    in
    let sub d a = approx_fconstr env sigma ts infos tab n (d - 1) a in
    let rel k nargs = if k <= n then SArg (n - k, nargs) else SStar in
    let open GlobRef in
    let head d args =
      let nargs = List.length args in
      let subs l = List.map (sub d) l in
      match CClosure.fterm_of h with
      | CClosure.FRel k -> rel (k + l) nargs
      | CClosure.FFlex (RelKey k) -> rel (k + l) nargs
      | CClosure.FConstruct ((c, _), a) ->
        SRigid (GRLabel (ConstructRef (Environ.QConstruct.canonize env c)),
                subs (Array.map_to_list (lift l) a @ args))
      | CClosure.FInd (i, _) ->
        SRigid (GRLabel (IndRef (Environ.QInd.canonize env i)), subs args)
      | CClosure.FFlex (ConstKey (c, _)) when not (evaluable_constant c env ts) ->
        begin match Environ.lookup_constant_opt c env with
        | Some { Declarations.const_body = (Declarations.Undef _ | Declarations.OpaqueDef _); _ } ->
          let c = Environ.QConstant.canonize env c in
          let lbl, rest = label_of_opaque_constant c args in
          SRigid (lbl, subs rest)
        | Some _ | None -> SStar
        end
      | CClosure.FFlex (VarKey id) when not (evaluable_named id env ts) ->
        begin match Environ.lookup_named id env with
        | Context.Named.Declaration.LocalAssum _ -> SRigid (GRLabel (VarRef id), subs args)
        | Context.Named.Declaration.LocalDef _ -> SStar
        | exception Not_found -> SStar
        end
      | CClosure.FLambda _ when Int.equal nargs 0 ->
        SLam { ll_ctx = EConstr.rel_context env; ll_lam = lift l h; ll_n = n; ll_depth = d; ll_memo = None }
      | CClosure.FAtom c when Int.equal nargs 0 && Constr.isSort c -> SRigid (SortLabel, [])
      | CClosure.FProd (_, dom, _, _) when Int.equal nargs 0 ->
        SRigid (ProdLabel, [sub d (lift l dom); SStar])
      | _ -> SStar
    in
    (* [d] is the depth for the term that [outer] makes around the head *)
    let rec go d outer =
      if Int.equal d 0 then SStar else
      let a, rest = args [] outer in
      match rest with
      | [] -> head d a
      | IProj p :: rest ->
        if evaluable_projection p env ts then SProj (p, go (d - 1) rest, List.length a) else SStar
      | ICase (CClosure.ZcaseT (ci, u, pms, pr, brs, e)) :: [] ->
        let k = match CClosure.fterm_of h with
        | CClosure.FRel k | CClosure.FFlex (RelKey k) -> Some (k + l)
        | _ -> None
        in
        begin match k with
        | Some k when k <= n ->
          (* Only the case is read back, for its branches *)
          let c = CClosure.term_of_process (lift l h) [CClosure.ZcaseT (ci, u, pms, pr, brs, e)] in
          begin match EConstr.kind sigma (EConstr.of_constr c) with
          | Case (ci, u, pms, p, iv, c, bl) ->
            let lc = {
              lc_ctx = EConstr.rel_context env;
              lc_case = (ci, u, pms, p, iv, c, bl);
              lc_n = n;
              lc_depth = d - 1;
              lc_memo = Array.make (Array.length bl) None;
            } in
            SCase (n - k, List.length a, lc)
          | _ -> SStar
          end
        | Some _ | None -> SStar
        end
      | (ICase _ | IOther | IApp _) :: _ -> SStar
    in
    go depth outer

(* The number of binders of an abstraction and the approximation of its body *)
let lam_approx env sigma ts ll = match ll.ll_memo with
| Some r -> r
| None ->
  let r =
    try
      let env = Environ.reset_with_named_context (Environ.named_context_val (Global.env ())) env in
      let env = EConstr.push_rel_context ll.ll_ctx env in
      (* The types of the binders are not used by the reduction *)
      let rec strip env m b = match CClosure.fterm_of b with
      | CClosure.FLambda _ ->
        let (na, _, b) = CClosure.destFLambda b in
        strip (Environ.push_rel (Context.Rel.Declaration.LocalAssum (na, Constr.mkProp)) env) (m + 1) b
      | _ ->
        let infos = Evarutil.create_clos_infos env sigma (unfold_flags ts) in
        (m, approx_fconstr env sigma ts infos (CClosure.create_tab ()) (ll.ll_n + m) ll.ll_depth b)
      in
      strip env 0 ll.ll_lam
    with e when CErrors.noncritical e -> (0, SStar)
  in
  let () = ll.ll_memo <- Some r in
  r

(* The approximation of branch [i] of a case, for a constructor with [nargs]
   arguments *)
let branch_approx env sigma ts lc i nargs =
  let (ci, _, _, _, _, _, _) = lc.lc_case in
  if i >= Array.length lc.lc_memo || lc.lc_depth <= 0 then SStar
  else
    let m = ci.ci_cstr_nargs.(i) in
    if not (Int.equal ci.ci_cstr_ndecls.(i) m && Int.equal nargs m) then SStar
    else match lc.lc_memo.(i) with
    | Some s -> s
    | None ->
      let s =
        try
          (* As in [const_approx]: the section context only *)
          let env = Environ.reset_with_named_context (Environ.named_context_val (Global.env ())) env in
          let env = EConstr.push_rel_context lc.lc_ctx env in
          let (_, _, _, _, brs) = EConstr.expand_case env sigma lc.lc_case in
          let rec strip env k b =
            if Int.equal k m then approximate env sigma ts (lc.lc_n + m) lc.lc_depth b
            else match EConstr.kind sigma b with
            | Lambda (na, ty, b) ->
              strip (EConstr.push_rel (Context.Rel.Declaration.LocalAssum (na, ty)) env) (k + 1) b
            | _ -> SStar
          in
          strip env 0 brs.(i)
        with e when CErrors.noncritical e -> SStar
      in
      let () = lc.lc_memo.(i) <- Some s in
      s

let is_eta_constructor env = function
| GRLabel (GlobRef.ConstructRef ((mind, _), _)) when not (Environ.mem_mind mind env) -> true
| GRLabel (GlobRef.ConstructRef ((mind, i), _)) ->
  let mib = Environ.lookup_mind mind env in
  begin match mib.Declarations.mind_packets.(i).Declarations.mind_record with
  | Declarations.PrimRecord _ -> mib.Declarations.mind_finite == Declarations.BiFinite
  | Declarations.NotRecord | Declarations.FakeRecord -> false
  end
| _ -> false

(* One per hint database and transparent state. Entries are checked against
   the constant body, which closing a section changes in place. *)
type cache = (Declarations.constant_body * int * approx) Environ.QConstant.Map.t ref

let empty_cache () = ref Environ.QConstant.Map.empty

(* Heads labelled by the syntactic patterns (Hint Extern) of a dnet: goals
   keep wildcards for them, since such patterns match them rigidly. *)
type syntactic = {
  syn_consts : unit Environ.QConstant.Map.t;
  syn_projs : unit Environ.QProjection.Repr.Map.t;
}

let empty_syntactic = {
  syn_consts = Environ.QConstant.Map.empty;
  syn_projs = Environ.QProjection.Repr.Map.empty;
}

let is_syntactic_const env syn c =
  Environ.QConstant.Map.mem env c syn.syn_consts ||
  match Structures.PrimitiveProjections.find_opt c with
  | Some p -> Environ.QProjection.Repr.Map.mem env p syn.syn_projs
  | None -> false

let const_approx env sigma ts cache c =
  match Environ.lookup_constant_opt c env with
  | None -> (0, SStar)
  | Some cb ->
  match Environ.QConstant.Map.find_opt env c !cache with
  | Some (cb', n, s) when cb' == cb -> (n, s)
  | _ ->
    let (n, s) as ans = match cb.Declarations.const_body with
    | Declarations.Def b ->
      let b = EConstr.of_constr b in
      let rec strip env n b = match EConstr.kind sigma b with
      | Lambda (na, ty, b) ->
        strip (EConstr.push_rel (Context.Rel.Declaration.LocalAssum (na, ty)) env) (n + 1) b
      | _ -> (env, n, b)
      in
      (* The body refers to section variables only. The hypotheses of a goal
         can hide them, and the result stays in the cache after the goal. *)
      let env = Environ.reset_with_named_context (Environ.named_context_val (Global.env ())) env in
      let env', n, body = strip env 0 b in
      (n, approximate env' sigma ts n approx_depth body)
    | _ -> (0, SStar)
    in
    let () = cache := Environ.QConstant.Map.add env c (cb, n, s) !cache in
    ans

let constr_val_discr ~apx env sigma ts t : constr_res =
  let rec neutral t =
    let h, _ = EConstr.decompose_app sigma t in
    match EConstr.kind sigma h with
    | Rel _ -> true
    | Var id ->
      begin match Environ.lookup_named id env with
      | Context.Named.Declaration.LocalAssum _ -> true
      | Context.Named.Declaration.LocalDef _ -> false
      | exception Not_found -> false
      end
    | Const (c, _) ->
      begin match Environ.lookup_constant_opt c env with
      | Some { Declarations.const_body = (Declarations.Undef _ | Declarations.OpaqueDef _); _ } -> true
      | Some _ | None -> false
      end
    | Proj (_, _, c) -> neutral c
    | _ -> false
  in
  let stuck_proj p c stack =
    Label (ProjLabel (Environ.QProjection.Repr.canonize env p, 0), Constr c :: stack)
  in
  (* Should we perform weak βι here? *)
  let open GlobRef in
  let rec stars k = List.init k (fun _ -> PartialConstr Everything)
  and decomp_with stack pc = match pc with
  | Constr t ->
    begin match decomp stack t with
    | Nothing -> Everything (* non-indexable terms can be unlocked by reduction *)
    | (Label _ | Everything) as r -> r
    end
  | PartialConstr r -> if List.is_empty stack then r else Everything
  and child cache syn args s = match s with
  | SArg (j, 0) -> args.(j)
  | _ -> PartialConstr (eval cache syn args [] s)
  and eval cache syn args extra s = match s with
  | SLam ll ->
    (* Without arguments the abstraction has no head *)
    if List.is_empty extra then Everything
    else begin match lam_approx env sigma ts ll with
    | (_, (SStar | SLam _)) -> Everything
    | (m, s) ->
      if List.length extra < m then Everything
      else
        let args = Array.append args (Array.of_list (List.firstn m extra)) in
        eval cache syn args (List.skipn m extra) s
    end
  | SStar -> Everything
  | SRigid (l, _) when is_eta_constructor env l -> Everything
  | SRigid (l, ch) -> Label (l, List.map (fun s -> child cache syn args s) ch @ extra)
  | SArg (j, k) -> decomp_with (stars k @ extra) args.(j)
  | SProj (p, s', k) ->
    begin match field_of_approx cache syn p args s' with
    | Some f -> f (stars k @ extra)
    | None ->
      begin match s' with
      | SArg (j, 0) ->
        begin match args.(j) with
        | Constr c when neutral c -> stuck_proj p c (stars k @ extra)
        | Constr _ | PartialConstr _ -> Everything
        end
      | SRigid (GRLabel (ConstRef _ | VarRef _), _) ->
        (* Projection of a neutral head of the body: stuck, as in [stuck_proj] *)
        Label (ProjLabel (Environ.QProjection.Repr.canonize env p, 0),
               PartialConstr (eval cache syn args [] s') :: stars k @ extra)
      | SStar | SRigid _ | SArg _ | SProj _ | SCase _ | SLam _ -> Everything
      end
    end
  | SCase (j, k, lc) ->
    begin match args.(j) with
    | Constr c when neutral c ->
      let stack = stars k @ extra in
      begin match decomp stack c with
      | (Label _ | Nothing) as res -> Label (CaseLabel, PartialConstr res :: stack)
      | Everything -> Everything
      end
    | Constr c ->
      (* The argument is a constructor: take its branch *)
      begin match constructor_view cache syn c with
      | Some (i, cargs) ->
        begin match branch_approx env sigma ts lc (i - 1) (Array.length cargs) with
        | SStar -> Everything
        | s -> eval cache syn (Array.append args cargs) (stars k @ extra) s
        end
      | None -> Everything
      end
    | PartialConstr _ -> Everything
    end
  (* The constructor at the head of [c] and its arguments without the parameters *)
  and constructor_view cache syn c =
    let nparams ind = try Some (Inductiveops.inductive_nparams env ind) with e when CErrors.noncritical e -> None in
    let h, a = EConstr.decompose_app sigma c in
    match EConstr.kind sigma h with
    | Construct ((ind, i), _) ->
      begin match nparams ind with
      | Some npar when npar <= Array.length a ->
        Some (i, Array.init (Array.length a - npar) (fun x -> Constr a.(npar + x)))
      | Some _ | None -> None
      end
    | Const (d, _) when evaluable_constant d env ts && not (is_syntactic_const env syn d) ->
      let n, s = const_approx env sigma ts cache d in
      if Array.length a < n then None
      else begin match s with
      | SRigid (GRLabel (ConstructRef (ind, i)), ch) ->
        let dargs = Array.map (fun x -> Constr x) (Array.sub a 0 n) in
        let rest = Array.map (fun x -> Constr x) (Array.sub a n (Array.length a - n)) in
        let all = Array.append (Array.of_list (List.map (fun s -> child cache syn dargs s) ch)) rest in
        begin match nparams ind with
        | Some npar when npar <= Array.length all ->
          Some (i, Array.sub all npar (Array.length all - npar))
        | Some _ | None -> None
        end
      | _ -> None
      end
    | _ -> None
  and field_index p = Projection.Repr.npars p + Projection.Repr.arg p
  (* A field is a function from the pending arguments to a result *)
  and field_of_approx cache syn p args s = match s with
  | SArg (j, 0) -> field_of_partial cache syn p args.(j)
  | SRigid (GRLabel (ConstructRef _), ch) ->
    let apply s stack = match s with
    | SArg (j, 0) -> decomp_with stack args.(j)
    | _ -> eval cache syn args stack s
    in
    Option.map apply (List.nth_opt ch (field_index p))
  | _ -> None
  and field_of_partial cache syn p pc = match pc with
  | PartialConstr _ -> None
  | Constr t ->
    let h, a = EConstr.decompose_app sigma t in
    match EConstr.kind sigma h with
    | Construct _ ->
      let i = field_index p in
      if i < Array.length a then Some (fun stack -> decomp_with stack (Constr a.(i))) else None
    | Const (d, _) when evaluable_constant d env ts ->
      let n, s = const_approx env sigma ts cache d in
      if Array.length a < n then None
      else
        let dargs = Array.map (fun x -> Constr x) (Array.sub a 0 n) in
        field_of_approx cache syn p dargs s
    | _ -> None
  and approx_const apx c stack = match apx with
  | None -> Everything
  | Some (cache, syn) ->
    if is_syntactic_const env syn c then Everything
    else
      let n, s = const_approx env sigma ts cache c in
      if List.length stack < n then Everything
      else
        let args = Array.of_list (List.firstn n stack) in
        eval cache syn args (List.skipn n stack) s
  and approx_proj apx p c stack = match apx with
  | None -> Everything
  | Some (cache, syn) ->
    if Environ.QProjection.Repr.Map.mem env p syn.syn_projs then Everything
    else match field_of_partial cache syn p (Constr c) with
    | Some f -> f stack
    | None -> if neutral c then stuck_proj p c stack else Everything
  and decomp (stack : partial_constr list) (t : EConstr.t) : constr_res =
    debug Pp.(fun () -> str "constr_val_discr.decomp input: " ++ Printer.pr_leconstr_env env sigma t);
    let out = match EConstr.kind sigma t with
    | App (f,l) -> decomp (Array.fold_right (fun a l -> Constr a :: l) l stack) f
    | Proj (p,_,c) when evaluable_projection (Projection.repr p) env ts ->
      approx_proj apx (Projection.repr p) c stack
    | Proj (p,_,c) ->
      let p = Environ.QProjection.canonize env p in
      Label(ProjLabel (Projection.repr p, 0), Constr c :: stack)
    | Cast (c,_,_) -> decomp stack c
    | Const (c,_) when evaluable_constant c env ts ->
      approx_const apx c stack
    | Const (c,_) ->
      let c = Environ.QConstant.canonize env c in
      Label (label_of_opaque_constant c stack)
    | Ind (ind_sp,_) ->
      let ind_sp = Environ.QInd.canonize env ind_sp in
      Label(GRLabel (IndRef ind_sp), stack)
    | Construct ((ind, _), u)
      when Option.has_some apx && Declareops.is_record_with_eta (Inductive.lookup_mind_specif env ind) (EConstr.EInstance.kind sigma u) ->
      (* XXX we should also do that when not approximating *)
      Everything
    | Construct (cstr_sp,_) ->
      let cstr_sp = Environ.QConstruct.canonize env cstr_sp in
      Label(GRLabel (ConstructRef cstr_sp), stack)
    | Var id when evaluable_named id env ts -> Everything
    | Var id -> Label(GRLabel (VarRef id), stack)
    | Prod (n,d,c) -> Label(ProdLabel, [Constr d; Constr c])
    | Lambda (_,d,c) when List.is_empty stack ->
      decomp_lambda_constr env sigma ts decomp d c
    | Lambda _ -> Everything
    | Sort _ -> Label(SortLabel, [])
    | Evar _ -> Everything
    | Case (_, _, _, _, _, c, _) when EConstr.isMeta sigma (fst (EConstr.decompose_app sigma c)) ->
      Everything
    | Case (_, _, _, _, _, c, _) ->
      begin
        match decomp stack c with
        | Label (GRLabel (ConstructRef _), _) -> Everything (* over-approximating w.r.t. [fMATCH] *)
        | (Label _ | Nothing) as res -> Label(CaseLabel, PartialConstr res :: stack)
        | Everything -> Everything
      end
    | Rel _ | Meta _ | LetIn _ | Fix _ | CoFix _
    | Int _ | Float _ | String _ | Array _ -> Nothing
    in
    debug Pp.(fun () -> str "constr_val_discr.decomp output: " ++ pr_constr_res (Printer.pr_leconstr_env env sigma) out);
    out
  and decomp_partial (stack : partial_constr list) (t : partial_constr) : constr_res =
    match t with
    | Constr t -> decomp stack t
    | PartialConstr res -> res
  in
  decomp_partial [] t

type pat_res = (term_label * partial_pat list) option
and partial_pat =
  | Pattern of constr_pattern
  | PartialPat of pat_res

let rec pr_pat_res pr_pat (cr : pat_res) =
  let open Pp in
  let pr_partial_pat (pc : partial_pat) =
    match pc with
    | Pattern c ->
      str "Pattern(" ++ hv 2 (pr_pat c) ++ str ")"
    | PartialPat pc ->
      str "PartialPat([" ++ hv 2 (pr_pat_res pr_pat pc) ++ str "])"
  in
  let aux (lbl, pcs) =
    pr_term_label lbl ++
    str "," ++
    prlist_with_sep
      (fun () -> str ",")
      pr_partial_pat
      pcs
  in
  match cr with
  | Some x -> str "Some(" ++ hv 2 (aux x) ++ str ")"
  | None -> str "None"

let decomp_lambda_pat env ts decomp : constr_pattern -> constr_pattern -> pat_res =
  let res ds p =
    match ds with
    | [] -> assert false
    | ty :: ds ->
      let acc = Some (LamLabel, [Pattern ty; p]) in
      let fn acc ty = Some (LamLabel, [Pattern ty; PartialPat acc]) in
      let res = List.fold_left fn acc ds in
      res
  in
  let rec decomp_app p stack =
    match p with
    | PApp (f, args) -> decomp_app f (Array.to_list args @ stack)
    | PRef (ConstRef c) -> (p, decomp_constant c stack)
    | PProj (pr, c) -> (p, (Some (Projection.repr pr, 0), c :: stack))
    | _ -> (p, (None, stack))
  in
  let rec go numds ds p  : pat_res =
    match decomp_app p [] with
    | (PLambda (_, ty, c), (None, [])) ->
      let ds = ty :: ds in
      go (numds + 1) ds c
    | (_, (None, [])) ->        (* this is neither a lambda nor an application *)
      begin
        match decomp [] p with
        | _ when ds = [] -> assert false
        | Some _ ->
          (* there are left-over lambdas and the body is discriminating *)
          res ds (Pattern p)
        | None -> None
      end
    | (_ as f, (None, args)) -> (* this is an application whose head [f] is not a projection *)
      let nargs = List.length args in
      let n = min numds nargs in
      let ds = List.skipn n ds in
      let args = List.firstn (nargs - n) args in
      let p = PApp (f, Array.of_list args) in
      let p = Patternops.lift_pattern (-n) p in
      begin
        match decomp [] p with
        | _ as c when ds = [] ->
          c (* no more remaining lambdas  *)
        | Some _ ->
          (* there are left-over lambdas and the body is discriminating *)
          res ds (Pattern p)
        | None -> None
      end
    | (_, (Some (p, _), _)) when evaluable_projection p env ts ->
      None
    | (_, (Some (p, args_missing), args)) ->
      (* We have [num_params + |args| - args_missing] virtual arguments left. *)
      let params = Projection.Repr.npars p in
      let nargs = List.length args in
      let total_nargs = params + nargs - args_missing in
      let n = min numds total_nargs in
      let ds = List.skipn n ds in
      let args = List.firstn (max 0 (nargs - n)) args in
      let args = List.map (fun c -> Pattern c) args in
      let args_missing = args_missing + (max 0 (n - nargs)) in
      let p = (Some (ProjLabel (p, args_missing), args)) in
      begin
        match ds with
        | [] -> p
        | _ -> res ds (PartialPat p)
      end
  in
  fun ty -> go 1 [ty]


let constr_pat_discr env ts p : pat_res =
  let open GlobRef in
  let rec decomp (stack : partial_pat list) (p : constr_pattern) : pat_res =
    debug Pp.(fun () -> str "constr_pat_discr.decomp input: " ++ Printer.pr_lconstr_pattern_env env Evd.empty p);
    let out = match p with
    | PApp (f,args) -> decomp ((Array.map_to_list (fun p -> Pattern p) args) @ stack) f
    | PProj (p,c) when evaluable_projection (Projection.repr p) env ts -> None
    | PProj (p,c) ->
      let p = Environ.QProjection.canonize env p in
      Some (ProjLabel (Projection.repr p, 0), Pattern c :: stack)
    | PRef ((IndRef _) as ref)
    | PRef ((ConstructRef _ ) as ref) ->
      let ref = Environ.QGlobRef.canonize env ref in
      Some (GRLabel ref, stack)
    | PRef (VarRef v) when evaluable_named v env ts -> None
    | PRef ((VarRef _) as ref) -> Some (GRLabel ref, stack)
    | PRef (ConstRef c) when evaluable_constant c env ts -> None
    | PRef (ConstRef c) ->
      let c = Environ.QConstant.canonize env c in
      Some (label_of_opaque_constant c stack)
    | PVar v when evaluable_named v env ts -> None
    | PVar v -> Some (GRLabel (VarRef v), stack)
    | PProd (_,d,c) when stack = [] -> Some (ProdLabel, [Pattern d ; Pattern c])
    | PLambda (_,d,c) when List.is_empty stack ->
      decomp_lambda_pat env ts decomp d c
    | PSort s when stack = [] -> Some (SortLabel, [])
    | PCase(_,_,p,_) | PIf(p,_,_) ->
      begin
        match decomp stack p with
        | Some (GRLabel (ConstructRef _), _) -> None (* over-approximating w.r.t. [fMATCH] *)
        | Some _ as res -> Some (CaseLabel, PartialPat res :: stack)
        | None -> None
      end
    | _ -> None
    in
    debug Pp.(fun () -> str "constr_pat_discr.decomp output: " ++ pr_pat_res (Printer.pr_lconstr_pattern_env env Evd.empty) out);
    out
  and decomp_partial (stack : partial_pat list) (t : partial_pat) : pat_res =
    match t with
    | Pattern p ->
      decomp stack p
    | PartialPat res -> res
  in
  decomp_partial [] p

let constr_pat_discr_syntactic env p =
  let open GlobRef in
  let rec decomp (stack : partial_pat list) (p : constr_pattern) : pat_res =
    debug Pp.(fun () -> str "constr_pat_discr_syntactic.decomp input: " ++ Printer.pr_lconstr_pattern_env env Evd.empty p);
    let out = match p with
    | PApp (f,args) -> decomp ((Array.map_to_list (fun p -> Pattern p) args) @ stack) f
    | PProj (p,c) ->
      let p = Environ.QProjection.canonize env p in
      Some (ProjLabel (Names.Projection.repr p, 0), Pattern c :: stack)
    | PRef ((IndRef _) as ref)
    | PRef ((ConstructRef _ ) as ref) ->
      let ref = Environ.QGlobRef.canonize env ref in
      Some (GRLabel ref, stack)
    | PRef ((VarRef _) as ref) -> Some (GRLabel ref, stack)
    | PRef (ConstRef c) ->
      let c = Environ.QConstant.canonize env c in
      Some (label_of_opaque_constant c stack)
    | PVar v -> Some (GRLabel (VarRef v), stack)
    | PProd (_,d,c) when stack = [] -> Some (ProdLabel, [Pattern d ; Pattern c])
    | PLambda (_,d,c) when List.is_empty stack ->
      decomp_lambda_pat env (Some TransparentState.full) decomp d c
    | PSort s when stack = [] -> Some (SortLabel, [])
    | PCase(_,_,p,_) | PIf(p,_,_) -> Some (CaseLabel, Pattern p :: stack)
    | _ -> None
    in
    debug Pp.(fun () -> str "constr_pat_discr_syntactic.decomp output: " ++ pr_pat_res (Printer.pr_lconstr_pattern_env env Evd.empty) out);
    out
  and decomp_partial (stack : partial_pat list) (t : partial_pat) : pat_res =
    match t with
    | Pattern p -> decomp stack p
    | PartialPat res -> res
  in
  decomp_partial [] p

let bounded_constr_pat_discr env st (t,depth) =
  if Int.equal depth 0 then None
  else match constr_pat_discr env st t with
  | None -> None
  | Some (c,l) -> Some(c,List.map (fun c -> (c,depth-1)) l)

let bounded_constr_pat_discr_syntactic env (t,depth) =
  if Int.equal depth 0 then None
  else match constr_pat_discr_syntactic env t with
  | None -> None
  | Some (c,l) -> Some(c,List.map (fun c -> (c,depth-1)) l)

let bounded_constr_val_discr ~apx env st sigma (t,depth) =
  if Int.equal depth 0 then
    Nothing
  else match constr_val_discr ~apx env sigma st t with
  | Label (c,l) -> Label(c,List.map (fun c -> (c,depth-1)) l)
  | Nothing -> Nothing
  | Everything -> Everything

module Make =
  functor (Z : Map.OrderedType) ->
struct

 module Y = struct
    type t = term_label
    let compare = compare_term_label
 end

 module Dn = Dn.Make(Y)(Z)

 type t = Dn.t

  type pattern = Dn.pattern

  let pattern env st pat =
    Dn.pattern (bounded_constr_pat_discr env st) (Pattern pat, !dnet_depth)

  let pattern_syntactic env syn pat =
    let syn = ref syn in
    let record p = match bounded_constr_pat_discr_syntactic env p with
      | Some (GRLabel (GlobRef.ConstRef c), _) as r ->
        let () = syn := { !syn with syn_consts = Environ.QConstant.Map.add env c () !syn.syn_consts } in
        r
      | Some (ProjLabel (pr, _), _) as r ->
        let () = syn := { !syn with syn_projs = Environ.QProjection.Repr.Map.add env pr () !syn.syn_projs } in
        r
      | r -> r
    in
    let pat = Dn.pattern record (Pattern pat, !dnet_depth) in
    !syn, pat

  let constr_pattern ~approximate env sigma st pat =
    let apx = match approximate with
    | None -> None
    | Some cache -> Some (cache, empty_syntactic)
    in
    let mk p = match bounded_constr_val_discr ~apx env st sigma p with
    | Label l -> Some l
    | Everything | Nothing -> None
    in
    Dn.pattern mk (Constr pat, !dnet_depth)

  let empty = Dn.empty
  let add = Dn.add
  let rmv = Dn.rmv

  let lookup ~approximate env sigma st dn t =
    Dn.lookup dn (bounded_constr_val_discr ~apx:approximate env st sigma) (Constr t,!dnet_depth)

end
