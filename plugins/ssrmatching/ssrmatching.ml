(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* This file is (C) Copyright 2006-2015 Microsoft Corporation and Inria. *)

open Ltac_plugin
open Names
open Pp
open Genarg
open Context
module CoqConstr = Constr
open CoqConstr
open Libnames
open Tactics
open Termops
open Glob_term
open Util
open Evd
open Tacexpr
open Tacinterp
open Pretyping
open Ppconstr
open Printer
open Evar_kinds
open Constrexpr
open Constrexpr_ops

type ssrtermkind = | InParens | WithAt | NoFlag | Cpattern

let errorstrm = CErrors.user_err
let loc_error loc msg = CErrors.user_err ?loc (str msg)
let ppnl = Feedback.msg_info

let pp = CDebug.create ~name:"ssrmatching" ()
let pp s = pp (fun () -> Lazy.force s)

let { Goptions.get = option_LegacyFoUnif } =
  Goptions.declare_bool_option_and_ref ~key:["SsrMatching";"LegacyFoUnif"]
    ~depr:{Deprecation.since=Some "9.2";
            note=Some "Use this flag only to port scripts from 9.1 to 9.2, do not leave it in final scripts." }
    ~value:false ()

(** Utils *)(* {{{ *****************************************************************)
let env_size env = List.length (Environ.named_context env)
let safeDestApp sigma c =
  match EConstr.kind sigma c with App (f, a) -> f, a | _ -> c, [| |]
(* Toplevel constr must be globalized twice ! *)
let glob_constr ist genv sigma t = match t, ist with
  | (_, Some ce), Some ist ->
    let vars = Id.Map.fold (fun x _ accu -> Id.Set.add x accu) ist.lfun Id.Set.empty in
    let ltacvars = { Constrintern.empty_ltac_sign with Constrintern.ltac_vars = vars } in
    Constrintern.intern_gen WithoutTypeConstraint ~ltacvars:ltacvars genv sigma ce
  | (rc, None), _ -> rc
  | (_, Some _), None -> CErrors.anomaly Pp.(str"glob_constr: term with no ist")

(* Term printing utilities functions for deciding bracketing.  *)
let pr_paren prx x = hov 1 (str "(" ++ prx x ++ str ")")
(* String lexing utilities *)
let skip_wschars s =
  let rec loop i = match s.[i] with '\n'..' ' -> loop (i + 1) | _ -> i in loop
(* We also guard characters that might interfere with the ssreflect   *)
(* tactic syntax.                                                     *)
let guard_term kind s i = match s.[i] with
  | '(' -> false
  | '{' | '/' | '=' -> true
  | _ -> kind = InParens
(* The call 'guard s i' should return true if the contents of s *)
(* starting at i need bracketing to avoid ambiguities.          *)
let pr_guarded guard prc c =
  let s = Pp.string_of_ppcmds (prc c) ^ "$" in
  if guard s (skip_wschars s 0) then pr_paren prc c else prc c
(* More sensible names for constr printers *)
let with_global_env_evm f x =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  f ?flags:None env sigma x
let prl_glob_constr = with_global_env_evm pr_lglob_constr_env
let pr_glob_constr = with_global_env_evm pr_glob_constr_env
let prl_constr_expr = pr_lconstr_expr
let pr_constr_expr = pr_constr_expr
let prl_glob_constr_and_expr env sigma = function
  | _, Some c -> prl_constr_expr ~flags:(current_flags()) env sigma c
  | c, None -> prl_glob_constr c
let pr_glob_constr_and_expr env sigma = function
  | _, Some c -> pr_constr_expr ~flags:(current_flags()) env sigma c
  | c, None -> pr_glob_constr c

(** Adding a new uninterpreted generic argument type *)
let add_genarg tag pr =
  let wit = Genarg.make0 tag in
  let tag = Geninterp.Val.create tag in
  let glob ist x = (ist, x) in
  let subst _ x = x in
  let interp ist x = Ftactic.return x in
  let gen_pr env sigma _ _ _ = pr env sigma in
  let () = Genintern.register_intern0 wit glob in
  let () = Gensubst.register_subst0 wit subst in
  let () = Tacinterp.Register.register_interp0 wit interp in
  let () = Geninterp.register_val0 wit (Some (Geninterp.Val.Base tag)) in
  Pptactic.declare_extra_genarg_pprule wit gen_pr gen_pr gen_pr;
  wit

(** Constructors for constr_expr *)
let isCVar   = function { CAst.v = CRef (qid,_) } -> qualid_is_ident qid | _ -> false
let destCVar = function
  | { CAst.v = CRef (qid,_) } when qualid_is_ident qid ->
    qualid_basename qid
  | _ ->
    CErrors.anomaly (str"not a CRef.")
let isGLambda c = match DAst.get c with GLambda (Name _, _, _, _, _) -> true | _ -> false
let destGLambda c = match DAst.get c with GLambda (Name id, _, _, _, c) -> (id, c)
  | _ -> CErrors.anomaly (str "not a GLambda")
let isGHole c = match DAst.get c with GHole _ -> true | _ -> false
let mkCHole ~loc = CAst.make ?loc @@ CHole (None)
let mkCLambda ?loc name ty t = CAst.make ?loc @@
   CLambdaN ([CLocalAssum([CAst.make ?loc name], None, Default Explicit, ty)], t)
let mkCCast ?loc t ty = CAst.make ?loc @@ CCast (t, Some DEFAULTcast, ty)

(** Constructors for rawconstr *)
let mkRHole = DAst.make @@ GHole (GInternalHole)
let mkRApp f args = if args = [] then f else DAst.make @@ GApp (f, args)
let mkRCast rc rt =  DAst.make @@ GCast (rc, Some DEFAULTcast, rt)
let mkRLambda n s t = DAst.make @@ GLambda (n, None, Explicit, s, t)

(* }}} *)

exception NoProgress

(** Unification procedures.                                *)

(* To enforce the rigidity of the rooted match we always split  *)
(* top applications, so the unification procedures operate on   *)
(* arrays of patterns and terms.                                *)
(* We perform three kinds of unification:                       *)
(*  EQ: exact conversion check                                  *)
(*  FO: first-order unification of evars, without conversion    *)
(*  HO: higher-order unification with conversion                *)
(* The subterm unification strategy is to find the first FO     *)
(* match, if possible, and the first HO match otherwise, then   *)
(* compute all the occurrences that are EQ matches for the      *)
(* relevant subterm.                                            *)
(*   Additional twists:                                         *)
(*    - If FO/HO fails then we attempt to fill evars using      *)
(*      typeclasses before raising an outright error. We also   *)
(*      fill typeclasses even after a successful match, since   *)
(*      beta-reduction and canonical instances may leave        *)
(*      undefined evars.                                        *)
(*    - We do postchecks to rule out matches that are not       *)
(*      closed or that assign to a global evar; these can be    *)
(*      disabled for rewrite or dependent family matches.       *)
(*    - We do a full FO scan before turning to HO, as the FO    *)
(*      comparison can be much faster than the HO one.          *)

let unif_EQ env sigma p c =
  let env = Environ.set_universes (Evd.universes sigma) env in
  Reductionops.infer_conv env sigma p c

let unif_EQ_ref env ise p c =
  match unif_EQ env !ise p c with
  | None -> false
  | Some ise' -> ise := ise'; true

let unif_EQ_args env sigma pa a =
  let n = Array.length pa in
  let ise = ref sigma in
  let rec loop i = (i = n) || unif_EQ_ref env ise pa.(i) a.(i) && loop (i + 1) in
  if loop 0 then Some !ise else None

let unif_HO ?flags env ise p c =
  try Evarconv.unify_delay ?flags env ise p c
  with Evarconv.UnableToUnify(ise, err) ->
    raise Pretype_errors.(PretypeError(env,ise,CannotUnify(p,c,Some err)))

(* The head constant, inductive or constructor of a pattern is matched
   syntactically, as if it could not be unfolded: its universe instance is
   unified with the one of the head [f] of the subterm (equal to [p] up to
   universes) level by level, with [ULub] problems. A flexible level is
   substituted by the other one, while two rigid levels must already be
   equal, otherwise [Evd.UniversesDiffer] is raised and the pattern does not
   match. Unification would instead produce weak constraints for the
   irrelevant universes of a cumulative inductive type and for the universes
   of its constructors, leaving the universes of the pattern in the matched
   instance, and could unfold a constant whose instance differs. *)
let unif_head ise p f =
  let open EConstr in
  match EConstr.kind ise p, EConstr.kind ise f with
  | Const (_, u), Const (_, u') | Ind (_, u), Ind (_, u')
  | Construct (_, u), Construct (_, u') ->
    let u = EInstance.kind ise u and u' = EInstance.kind ise u' in
    Evd.add_constraints ise
      (UnivProblem.enforce_eq_instances_univs true u u' UnivProblem.Set.empty)
  | _ -> ise

let unif_HO_args env ise0 pa i ca =
  let n = Array.length pa in
  let rec loop ise j =
    if j = n then ise else loop (unif_HO env ise pa.(j) (ca.(i + j))) (j + 1) in
  loop ise0 0

(* FO unification should boil down to calling w_unify with no_delta, but   *)
(* alas things are not so simple: w_unify does partial type-checking,      *)
(* which breaks down when the no-delta flag is on (as the Rocq type system *)
(* requires full convertibility. The workaround here is to convert all     *)
(* evars into metas, since 8.2 does not TC metas. This means some lossage  *)
(* for HO evars, though hopefully Miller patterns can pick up some of      *)
(* those cases, and HO matching will mop up the rest.                      *)
let flags_FO env =
  let oracle = Environ.oracle env in
  let ts = Conv_oracle.get_transp_state oracle in
  let flags =
    { (Unification.default_no_delta_unify_flags ts).Unification.core_unify_flags
      with
        Unification.modulo_conv_on_closed_terms = None;
        Unification.modulo_eta = true;
        Unification.modulo_betaiota = true;
        Unification.modulo_delta_types = ts }
  in
  { Unification.core_unify_flags = flags;
    Unification.merge_unify_flags = flags;
    Unification.subterm_unify_flags = flags;
    Unification.allow_K_in_toplevel_higher_order_unification = false;
    Unification.resolve_evars =
      (Unification.default_no_delta_unify_flags ts).Unification.resolve_evars
  }
let legacy_unif_FO env ise metas p c =
  let _ : _ * Evd.evar_map = Unification.w_unify ~metas env ise Conversion.CONV ~flags:(flags_FO env) p c in
  ()

type hd_comparison =
  | CompareArgs of evar_map * Unification.Meta.t * Impargs.implicit_status list
  | CanonicalInfRequired
  | CanonicalRedRequired of Evd.evar_map * EConstr.t * int
  | Different

let implicits_for_rewrite_of gr =
  Impargs.implicits_of_global gr |> List.last |> snd

  let failure_FO () = raise (CErrors.user_err Pp.(mt ()))

(* The folded and unfolded forms of a primitive projection are the same head *)
let same_proj env p1 p2 =
  Environ.QProjection.Repr.equal env (Projection.repr p1) (Projection.repr p2)

let is_structure_proj env p =
  Structures.Structure.is_projection (Environ.projection_repr_constant env (Projection.repr p))

let rec same_hd env ise metas p c =
  match EConstr.kind ise p, EConstr.kind ise c with
  | Const(c1,_), Const(c2,_) when Environ.QConstant.equal env c1 c2 ->
    CompareArgs (ise,metas,implicits_for_rewrite_of (GlobRef.ConstRef c1))
  | Ind(c1,_), Ind(c2,_) when Environ.QInd.equal env c1 c2 ->
    CompareArgs (ise,metas,implicits_for_rewrite_of (GlobRef.IndRef c1))
  | Construct(c1,_), Construct(c2,_) when Environ.QConstruct.equal env c1 c2 ->
    CompareArgs (ise,metas,implicits_for_rewrite_of (GlobRef.ConstructRef c1))
  | Const(c1,_), _ when Structures.Structure.is_projection c1 -> CanonicalInfRequired
  | Proj(p1,_,x), Proj(p2,_,y) when same_proj env p1 p2 ->
    let metas, ise = unif_FO_skip_impl env ise metas x y in
    CompareArgs (ise,metas,[])
  | Proj(p1,_,_), _ when is_structure_proj env p1 -> CanonicalInfRequired
  | _, Const(c2,i) when Structures.Structure.is_projection c2 ->
      let b = Environ.constant_value_in env (c2,EConstr.EInstance.kind ise i) in
      CanonicalRedRequired (ise, EConstr.of_constr b, Structures.Structure.projection_nparams env c2)
  | _, Proj(p2,r,y) when not (Projection.unfolded p2) && is_structure_proj env p2 ->
      (* The unfolding of a primitive projection is its unfolded form *)
      CanonicalRedRequired (ise, EConstr.mkProj (Projection.unfold p2, r, y), -1)
  | Rel c1,Rel c2 when c1 == c2 -> CompareArgs (ise,metas,[])
  | Var c1,Var c2 when Id.equal c1 c2 ->
    CompareArgs (ise,metas,implicits_for_rewrite_of (GlobRef.VarRef c1))
  | _ -> Different
and unif_FO_skip_impl env ise metas p c =
  match EConstr.kind ise p, EConstr.kind ise c with
  | Meta i, _ when Unification.Meta.meta_opt_fvalue metas i = None ->
      let ise,metas = Unification.Meta.meta_assign i (c,TypeNotProcessed) metas ise in metas, ise
  | Meta i, _ ->
      begin match Unification.Meta.meta_opt_fvalue metas i with
      | None -> assert false
      | Some { Unification.rebus = p } -> unif_FO_skip_impl env ise metas p c
      end
  (* | App(hd,args1), _ when EConstr.isMeta ise hd -> metas, ise *)
  (* | App(hd,args1), App(f,args2) when EConstr.isMeta ise hd ->
      if Array.length args1 > Array.length args2 then failure_FO ();
      let args2, rest = CArray.chop (Array.length args2 - Array.length args1) args2 in
      let rhs = EConstr.mkApp (f,args2) in
      pp(lazy(str "HO-FO" ++ pr_econstr_env env ise hd ++ str " = " ++ pr_econstr_env env ise rhs));
      let metas, ise = unif_FO_skip_impl env ise metas hd rhs in
      unif_FO_skip_impl3 env ise metas (Array.to_list args1) (Array.to_list rest) [] *)
  | Proj(p1,_,x), Proj(p2,_,y) when same_proj env p1 p2 ->
    unif_FO_skip_impl3 env ise metas [x] [y] []
  | (App _ | Proj _), (App _ | Proj _) when not @@ EConstr.isMeta ise (fst (EConstr.decompose_app ise p)) ->
    (* A primitive projection [r.(p)] is the application of [p] to [r] *)
    let hd1, args1 = EConstr.decompose_app ise p in
    let hd2, args2 = EConstr.decompose_app ise c in
    begin match same_hd env ise metas hd1 hd2 with
    | CanonicalRedRequired(ise,proj,narg) when Array.length args2 > narg ->
        pp(lazy(str "Red in " ++ pr_econstr_env env ise c));
        let c' =
          let open Reductionops in
          let metas = { meta_value = (fun i ->
            Option.map (fun x -> x.Unification.rebus)
              (Unification.Meta.meta_opt_fvalue metas i)) } in
          Stack.zip ise @@
            whd_betaiota_deltazeta_for_iota_state
              TransparentState.full env ise ~metas
              (EConstr.mkApp (proj,args2),Stack.empty) in
        pp(lazy(str "Red out " ++ pr_econstr_env env ise c'));
        if EConstr.eq_constr ise c c' then failure_FO ()
        else unif_FO_skip_impl env ise metas p c'
    | CanonicalInfRequired ->
        pp(lazy(str "Skip"));
        metas, ise
    | CompareArgs(ise,metas,imp) ->
        pp(lazy(str "Rec"));
        unif_FO_skip_impl3 env ise metas (Array.to_list args1) (Array.to_list args2) imp
    | _ ->
        pp(lazy(str "Fail"));
        failure_FO ()
    end
  | _ ->
    let kludge v = EConstr.mkLambda (make_annot Anonymous EConstr.ERelevance.relevant, EConstr.mkProp, v) in
    Unification.w_unify ~metas env ise Conversion.CONV ~flags:(flags_FO env) (kludge p) (kludge c)
and unif_FO_skip_impl3 env ise metas args1 args2 imp =
  match args1, args2, imp with
  | a1::args1, a2::args2, Some _ :: imp ->
      pp(lazy(str"skip impl " ++ pr_econstr_env env ise a1 ++ str " = " ++ pr_econstr_env env ise a2));
      unif_FO_skip_impl3 env ise metas args1 args2 imp
  | a1::args1, a2::args2, None :: imp ->
      pp(lazy(str"do " ++ pr_econstr_env env ise a1 ++ str " = " ++ pr_econstr_env env ise a2));
      let metas, ise = unif_FO_skip_impl env ise metas a1 a2 in
      unif_FO_skip_impl3 env ise metas args1 args2 imp
  | a1::args1, a2::args2, [] ->
      pp(lazy(str"do " ++ pr_econstr_env env ise a1 ++ str " = " ++ pr_econstr_env env ise a2));
      let metas, ise = unif_FO_skip_impl env ise metas a1 a2 in
      unif_FO_skip_impl3 env ise metas args1 args2 []
  | [], [], _ ->
      pp(lazy(str"good"));
      metas, ise
  | _ ->
      pp(lazy(str"bad"));
      failure_FO ()

let new_unif_FO env ise metas p c =
  pp(lazy(str"NEW FO " ++ pr_econstr_env env ise p ++ str " = " ++ pr_econstr_env env ise c));
  let _ : _ * Evd.evar_map = unif_FO_skip_impl env ise metas p c in
  ()

let unif_FO env ise metas p c =
  if option_LegacyFoUnif () then legacy_unif_FO env ise metas p c
  else new_unif_FO env ise metas p c

(* Perform evar substitution in main term and prune substitution.
   The returned evar map extends [sigma0] with the evars of [ise] needed by
   the term, and carries the universe state of [ise], which must extend the
   one of [sigma0]. *)
let nf_open_term sigma0 ise c =
  let open EConstr in
  let s' = ref sigma0 in
  let rec nf c' = match EConstr.kind ise c' with
  | Evar ex ->
    let k, a = ex in let a' = SList.Skip.map nf a in
    if not (Evd.mem !s' k) then
      s' := Evd.add !s' k (Evarutil.nf_evar_info ise (Evd.find_undefined ise k));
    mkEvar (k, a')
  | _ -> map ise nf c' in
  let copy_def k evi0 () =
  let EvarInfo evi = Evd.find ise k in
  match Evd.evar_body evi with
  | Evar_defined c' ->
    let c' = nf c' in
    s' := Evd.define k c' !s'
  | Evar_empty ->
    let concl = Evd.evar_concl evi in
    if concl != Evd.evar_concl evi0 then
      s' := Evd.downcast k (nf concl) !s'
  in
  let c' = nf c in
  let _ = Evd.fold_undefined copy_def sigma0 () in
  let changed = sigma0 != !s' in
  changed, Evd.set_ustate !s' (Evd.ustate ise), c'

let unif_end ?flags ?(solve_TC=true) env sigma0 ise0 pt ok =
  let ise = Evarconv.solve_unif_constraints_with_heuristics ?flags env ise0 in
  let tcs = Evd.get_typeclass_evars ise in
  let c, s, t = nf_open_term sigma0 ise pt in
  let ise1 = create_evar_defs s in
  let ise1 = Evd.set_typeclass_evars ise1 (Evar.Set.filter (fun ev -> Evd.is_undefined ise1 ev) tcs) in
  let ise2 =
    if solve_TC then Typeclasses.resolve_typeclasses ~fail:true env ise1
    else ise1 in
  if not (ok ise) then raise NoProgress else
  if ise2 == ise1 then (c, s, t)
  else
    (* [ise2] is a refinement of [ise1], so its universe state extends [s]'s *)
    nf_open_term sigma0 ise2 t

let unify_HO_gen ?flags env sigma0 t1 t2 =
  let sigma = unif_HO ?flags env sigma0 t1 t2 in
  let _, sigma, _ = unif_end ?flags ~solve_TC:false env sigma0 sigma t2 (fun _ -> true) in
  sigma

let unify_HO env sigma0 t1 t2 = unify_HO_gen env sigma0 t1 t2

(* This is what the definition of iter_constr should be... *)
let iter_constr_LR sigma f c = match EConstr.kind sigma c with
  | Evar (k, a) -> SList.Skip.iter f a
  | Cast (cc, _, t) -> f cc; f t
  | Prod (_, t, b) | Lambda (_, t, b)  -> f t; f b
  | LetIn (_, v, t, b) -> f v; f t; f b
  | App (cf, a) -> f cf; Array.iter f a
  | Case (_, _, pms, ((_, p), _), iv, v, b) ->
    f v; Array.iter f pms; f p; iter_invert f iv; Array.iter (fun (_, c) -> f c) b
  | Fix (_, (_, t, b)) | CoFix (_, (_, t, b)) ->
    for i = 0 to Array.length t - 1 do f t.(i); f b.(i) done
  | Proj(_,_,a) -> f a
  | Array(_u,t,def,ty) -> Array.iter f t; f def; f ty
  | (Rel _ | Meta _ | Var _   | Sort _ | Const _ | Ind _ | Construct _
     | Int _ | Float _ | String _) -> ()

let iter_constr_LR_with_env env sigma f c =
  let open Context.Rel.Declaration in
  match EConstr.kind sigma c with
  | Evar (k, a) -> SList.Skip.iter (f env) a
  | Cast (cc, _, t) -> f env cc; f env t
  | Prod (na, t, b) | Lambda (na, t, b) ->
    f env t; f (EConstr.push_rel (LocalAssum (na, t)) env) b
  | LetIn (na, v, t, b) ->
    f env v; f env t; f (EConstr.push_rel (LocalDef (na, v, t)) env) b
  | App (cf, a) -> f env cf; Array.iter (f env) a
  | Case (ci, u, pms, p, iv, v, b) ->
    let (_, _, _, ((pctx, p), _), _, _, b) = EConstr.annotate_case env sigma (ci, u, pms, p, iv, v, b) in
    f env v; Array.iter (f env) pms; f (EConstr.push_rel_context pctx env) p;
    iter_invert (f env) iv;
    Array.iter (fun (ctx, c) -> f (EConstr.push_rel_context ctx env) c) b
  | Fix (_, (na, t, b)) | CoFix (_, (na, t, b)) ->
    let env' = EConstr.push_rec_types (na, t, b) env in
    for i = 0 to Array.length t - 1 do f env t.(i); f env' b.(i) done
  | Proj (_, _, a) -> f env a
  | Array (_u, t, def, ty) -> Array.iter (f env) t; f env def; f env ty
  | (Rel _ | Meta _ | Var _   | Sort _ | Const _ | Ind _ | Construct _
     | Int _ | Float _ | String _) -> ()

(* The comparison used to determine which subterms matches is KEYED        *)
(* CONVERSION. This looks for convertible terms that either have the same  *)
(* same head constant as pat if pat is an application (after beta-iota),   *)
(* or start with the same constr constructor (esp. for LetIn); this is     *)
(* disregarded if the head term is let x := ... in x, and casts are always *)
(* ignored and removed).                                                   *)
(* Record projections get special treatment: in addition to the projection *)
(* constant itself, ssreflect also recognizes head constants of canonical  *)
(* projections.                                                            *)

exception NoMatch
type ssrdir = L2R | R2L
let pr_dir_side = function L2R -> str "LHS" | R2L -> str "RHS"
let inv_dir = function L2R -> R2L | R2L -> L2R


type pattern_class =
  | KpatFixed
  | KpatConst
  | KpatEvar of Evar.t
  | KpatLet
  | KpatLam
  | KpatRigid
  | KpatFlex
  | KpatProj of Constant.t

(* An extension of a universe state: new sort variables, universes (rigid,
   flexible or flexible algebraic) and constraints. *)
type univ_extension = {
  ext_sorts : Sorts.QContextSet.t;
  ext_rigid : Univ.Level.Set.t;
  ext_flexible : Univ.Level.Set.t;
  ext_algebraic : Univ.Level.Set.t;
  ext_constraints : Univ.UnivConstraints.t;
}

(* Normalization of evars and universes which, unlike [Evarutil.nf_evar],
   does not go through the contexts of the evars: its cost does not depend on
   the size of the goal's context. *)
let nf_evars_univs sigma c =
  let uctx = Evd.ustate sigma in
  let univ = UnivFlex.normalize_univ_variable (Evd.universe_subst sigma) in
  let qual q = UState.nf_qvar uctx q in
  let rel r = UState.nf_relevance uctx r in
  let rec self () c = match Constr.kind c with
    | Constr.Evar (evk, args) ->
      let args' = SList.Smart.map (self ()) args in
      begin match Evd.existential_opt_value0 sigma (evk, args') with
      | None -> if args == args' then c else Constr.mkEvar (evk, args')
      | Some v -> self () v
      end
    | _ -> UnivSubst.map_universes_opt_subst_with_binders ignore self rel qual univ () c
  in
  EConstr.of_constr (self () (EConstr.Unsafe.to_constr c))

(* The universes of a normalized term, not counting the ones of the types of
   its evars. Unlike [EConstr.universes_of_constr], this does not expand the
   instances of evars. *)
let universes_of_nf acc c = Vars.sort_and_universes_of_constr ~init:acc (EConstr.Unsafe.to_constr c)

(* [sigma] extends [base], so the only constraints of [sigma] which matter
   for an extension of [base] are the ones it adds: any constraint on a new
   universe is among them, and so is any path between universes of the
   extension going through a new universe which is not part of it. We hence
   only restrict this delta, which is computed once for all the terms whose
   extension is computed (by partially applying [univ_extension ~base sigma]),
   instead of the whole local universe context of [sigma].
   When [sigma] has the universe state of [base], the extension is empty: we
   then avoid computing the context sets, which is costly. *)
let univ_extension ~base sigma =
  if Evd.ustate base == Evd.ustate sigma then fun _ ->
    { ext_sorts = Sorts.QContextSet.empty;
      ext_rigid = Univ.Level.Set.empty; ext_flexible = Univ.Level.Set.empty;
      ext_algebraic = Univ.Level.Set.empty;
      ext_constraints = Univ.UnivConstraints.empty }
  else
  let base_graph = Evd.universes base in
  let (base_qvars, base_levels), (base_qcst, base_ucst) = Evd.sort_context_set base in
  let (_, levels), (qcst, ucst) = Evd.sort_context_set sigma in
  let delta_levels = Univ.Level.Set.diff levels base_levels in
  let delta_ucst = Univ.UnivConstraints.diff ucst base_ucst in
  let delta_qcst = Sorts.ElimConstraints.diff qcst base_qcst in
  let flex = Evd.universe_subst sigma in
  fun (qs, us) ->
  let new_levels = match UGraph.check_declared_universes base_graph us with
    | Ok () -> Univ.Level.Set.empty
    | Error undeclared -> undeclared
  in
  let new_qvars = Sorts.Quality.Set.fold (fun q acc -> match q with
      | Sorts.Quality.QVar q when not (Sorts.QVar.Set.mem q base_qvars) -> Sorts.QVar.Set.add q acc
      | _ -> acc) qs Sorts.QVar.Set.empty
  in
  (* The new universes not in [new_levels] are removed, keeping the
     transitive constraints between the remaining ones *)
  let _, ucst = UState.restrict_universe_context (delta_levels, delta_ucst) new_levels in
  let is_new l = Univ.Level.Set.mem l new_levels in
  let needed (l, _, r as c) =
    is_new l || is_new r ||
    try not (UGraph.check_constraint base_graph c) with e when CErrors.noncritical e -> true
  in
  let is_new_q = function
    | Sorts.Quality.QVar q -> Sorts.QVar.Set.mem q new_qvars
    | _ -> false
  in
  let qcst = Sorts.ElimConstraints.filter (fun (q, _, q') -> is_new_q q || is_new_q q') delta_qcst in
  let flexible, rigid = Univ.Level.Set.partition (fun l -> UnivFlex.mem l flex) new_levels in
  let algebraic, flexible = Univ.Level.Set.partition (fun l -> UnivFlex.is_algebraic l flex) flexible in
  { ext_sorts = (new_qvars, qcst);
    ext_rigid = rigid; ext_flexible = flexible; ext_algebraic = algebraic;
    ext_constraints = Univ.UnivConstraints.filter needed ucst }

let extend_universes sigma ext =
  let open Univ in
  let sigma =
    if Sorts.QContextSet.is_empty ext.ext_sorts then sigma
    else
      let qvars, qcst = ext.ext_sorts in
      Evd.merge_sort_context_set UState.UnivRigid sigma
        ((qvars, Level.Set.empty), (qcst, UnivConstraints.empty))
  in
  let declare rigid levels sigma =
    if Level.Set.is_empty levels then sigma
    else Evd.merge_universe_context_set rigid sigma (levels, UnivConstraints.empty)
  in
  let sigma = declare UState.UnivRigid ext.ext_rigid sigma in
  let sigma = declare (UState.UnivFlexible false) ext.ext_flexible sigma in
  let sigma = declare (UState.UnivFlexible true) ext.ext_algebraic sigma in
  if UnivConstraints.is_empty ext.ext_constraints then sigma
  else Evd.merge_universe_context_set UState.UnivRigid sigma (Level.Set.empty, ext.ext_constraints)

(* An extension of an evar map: new undefined evars (normalized), the ones
   among them which are typeclass candidates, the postponed unification
   problems on them (normalized) and a universe extension. *)
type evar_map_extension = {
  ext_evars : (Evar.t * Evd.undefined Evd.evar_info) list;
  ext_typeclass_evars : Evar.Set.t;
  ext_conv_pbs : Evd.evar_constraint list;
  ext_univs : univ_extension;
}

let extension_counter = ref 0

(* The terms whose extensions are built are interpreted in their own namespace:
   the extensions can then be added to evar maps which have created fresh
   universes since their base, without identifying them (see [UState.merge]) *)
let in_extension_namespace sigma =
  let () = incr extension_counter in
  Evd.set_supply_namespace sigma ("ext" ^ string_of_int !extension_counter)

let evar_map_extension ~env ~base sigma =
  let goal_hyps = Environ.named_context_val env in
  let univ_extension = univ_extension ~base sigma in
  (* The unification problems postponed during the interpretation of the
     terms, e.g. [?P 0 == true] for [bigD1 0 isT]: they constrain the
     instances of the evars of the terms. *)
  let base_pbs = Evd.conv_pbs base in
  let new_pbs =
    List.filter_map (fun (pb, penv, t1, t2 as c) ->
        if List.memq c base_pbs then None
        else
          let t1 = nf_evars_univs sigma t1 and t2 = nf_evars_univs sigma t2 in
          let evs = Evar.Set.union
              (Evarutil.undefined_evars_of_term sigma t1)
              (Evarutil.undefined_evars_of_term sigma t2) in
          Some ((pb, penv, t1, t2), evs))
      (Evd.conv_pbs sigma)
  in
  fun cs ->
  let rec reach c acc =
    Evar.Set.fold (fun ev acc ->
        if Evar.Set.mem ev acc || Evd.mem base ev then acc
        else reach (Evd.evar_concl (Evd.find_undefined sigma ev)) (Evar.Set.add ev acc))
      (Evarutil.undefined_evars_of_term sigma c) acc
  in
  let evs = List.fold_left (fun acc c -> reach c acc) Evar.Set.empty cs in
  (* The problems on the evars of the terms, whose evars are then needed too *)
  let rec add_pbs evs pbs = function
    | [] -> evs, pbs
    | (((_, _, t1, t2) as pb), pb_evs) :: rest ->
      if Evar.Set.exists (fun ev -> Evar.Set.mem ev evs) pb_evs then
        let evs' = reach t2 (reach t1 evs) in
        (* New evars may make previously skipped problems relevant *)
        if Evar.Set.equal evs evs' then add_pbs evs (pb :: pbs) rest
        else add_pbs evs' [] new_pbs
      else add_pbs evs pbs rest
  in
  let evs, pbs = add_pbs evs [] new_pbs in
  let pbs = List.rev pbs in
  (* The evars whose context is the one of the goal (the common case) only
     need their type to be normalized, as their context lives in [base].
     Normalizing their whole information would cost the size of the goal's
     context for each evar of each rule. Evars created under binders have a
     larger context, which may mention evars of [sigma] defined during the
     interpretation of the terms: these are normalized entirely. *)
  let nf_concl evi =
    if Evd.evar_hyps evi != goal_hyps then Evarutil.nf_evar_info sigma evi
    else
      let concl = Evd.evar_concl evi in
      let concl' = nf_evars_univs sigma concl in
      if concl' == concl then evi
      else Evd.map_evar_info (fun c -> if c == concl then concl' else c) evi
  in
  let evars = Evar.Set.fold (fun ev acc ->
      (ev, nf_concl (Evd.find_undefined sigma ev)) :: acc) evs []
  in
  let univs = List.fold_left universes_of_nf (Sorts.Quality.Set.empty, Univ.Level.Set.empty) cs in
  let univs = List.fold_left (fun acc (_, evi) -> universes_of_nf acc (Evd.evar_concl evi)) univs evars in
  let univs = List.fold_left (fun acc (_, _, t1, t2) -> universes_of_nf (universes_of_nf acc t1) t2) univs pbs in
  { ext_evars = evars;
    ext_typeclass_evars = Evar.Set.inter evs (Evd.get_typeclass_evars sigma);
    ext_conv_pbs = pbs;
    ext_univs = univ_extension univs }

let extend_evar_map sigma ext =
  let add sigma (ev, evi) =
    if Evd.mem sigma ev then
      CErrors.anomaly Pp.(str "extend_evar_map: evar " ++ Evar.print ev ++ str " already present.");
    Evd.add sigma ev evi
  in
  let sigma = List.fold_left add sigma ext.ext_evars in
  let sigma =
    if Evar.Set.is_empty ext.ext_typeclass_evars then sigma
    else
      Evd.set_typeclass_evars sigma
        (Evar.Set.union ext.ext_typeclass_evars (Evd.get_typeclass_evars sigma))
  in
  let sigma = List.fold_left (fun sigma pb -> Evd.add_conv_pb pb sigma) sigma ext.ext_conv_pbs in
  extend_universes sigma ext.ext_univs

type tpattern = {
  up_k : pattern_class;
  up_FO : Unification.Meta.t * EConstr.t;
  up_f : EConstr.t;
  up_a : EConstr.t array;
  up_t : EConstr.t;                      (* equation proof term or matched term *)
  up_dir : ssrdir;                    (* direction of the rule *)
  up_ok : EConstr.t -> evar_map -> bool; (* progress test for rewrite *)
  up_ext : evar_map_extension option;  (* evars and universes specific to this pattern *)
  }

type tpatterns = {
  tpat_sigma : Evd.evar_map;
  tpat_pats : tpattern list;
}

let empty_tpatterns sigma = { tpat_sigma = sigma; tpat_pats = [] }
(* Technically we only care about the metas of [sigma] in the [tpatterns] type.
   Should we [create_evar_defs] here? *)

let all_ok _ _ = true

let proj_nparams env c =
  try 1 + Structures.Structure.projection_nparams env c
  with Not_found -> 0

let isRigid sigma c = match EConstr.kind sigma c with
  | (Prod _ | Sort _ | Lambda _ | Case _ | Fix _ | CoFix _| Int _
    | Float _ | String _ | Array _) -> true
  | (Rel _ | Var _ | Meta _ | Evar (_, _) | Cast (_, _, _) | LetIn (_, _, _, _)
    | App (_, _) | Const (_, _) | Ind ((_, _), _) | Construct (((_, _), _), _)
    | Proj _) -> false


let hole_var = mkVar (Id.of_string "_")
let pr_constr_pat env sigma c0 =
  let rec wipe_evar c =
    if isEvar c then hole_var else map wipe_evar c in
  pr_constr_env env sigma (wipe_evar c0)

let ehole_var = EConstr.mkVar (Id.of_string "_")
let pr_econstr_pat env sigma c0 =
  let rec wipe_evar c = let open EConstr in
    if isEvar sigma c then ehole_var else map sigma wipe_evar c in
  let dummy_decl =
    let dummy_prod = mkProd (make_annot Anonymous Sorts.Relevant,mkProp,mkProp) in
    let na = make_annot (EConstr.destVar sigma ehole_var) Sorts.Relevant in
    Context.Named.Declaration.(LocalAssum (na, dummy_prod)) in
  let env = Environ.push_named ProofVar dummy_decl env in
  pr_econstr_env env sigma (wipe_evar c0)

(* Turn (new) evars into metas *)
let evars_for_FO ~hack ~rigid env (ise0:evar_map) c0 =
  let open EConstr in
  let metas = ref Unification.Meta.empty in
  let sigma = ref ise0 in
  let nenv = env_size env + if hack then 1 else 0 in
  let rec put c = match EConstr.kind !sigma c with
  | Evar (k, a) ->
    if rigid k then map !sigma put c else
    let evi = Evd.find_undefined !sigma k in
    let dc = List.firstn (max 0 (SList.length a - nenv)) (evar_filtered_context evi) in
    let abs_dc (d, c) = function
    | Context.Named.Declaration.LocalDef (x, b, t) ->
        d, mkNamedLetIn !sigma x (put b) (put t) c
    | Context.Named.Declaration.LocalAssum (x, t) ->
        mkVar x.binder_name :: d, mkNamedProd !sigma x (put t) c in
    let a, t =
      Context.Named.fold_inside abs_dc ~init:([], put (Evd.evar_concl evi)) dc
    in
    let m = Evarutil.new_meta () in
    let () = metas := Unification.Meta.meta_declare m t !metas in
    sigma := Evd.define k (applistc (mkMeta m) a) !sigma;
    put c
  | _ -> map !sigma put c in
  let c1 = put c0 in !metas, c1

(* Compile a match pattern from a term; t is the term to fill. *)
(* p_origin can be passed to obtain a better error message     *)
let mk_tpattern ?p_origin ?(hack=false) ?(ok = all_ok) ?ext ~rigid env t dir p { tpat_sigma; tpat_pats = pats } =
  let open EConstr in
  let ise = match ext with
    | None -> tpat_sigma
    | Some ext -> extend_evar_map tpat_sigma ext
  in
  let k, f, a =
    let f, a = Reductionops.whd_betaiota_stack env ise p in
    match EConstr.kind ise f with
    | Const (p,_) ->
      let np = proj_nparams env p in
      if np = 0 || np > List.length a then KpatConst, f, a else
      let a1, a2 = List.chop np a in KpatProj p, (applistc f a1), a2
    | Proj (p,_,arg) -> KpatProj ((Environ.projection_repr_constant env (Projection.repr p))), f, a
    | Var _ | Ind _ | Construct _ -> KpatFixed, f, a
    | Evar (k, _) ->
      if rigid k then KpatEvar k, f, a else
      if a <> [] then KpatFlex, f, a else
      (match p_origin with None -> CErrors.user_err Pp.(str "indeterminate pattern")
      | Some (dir, rule) ->
        errorstrm (str "indeterminate " ++ pr_dir_side dir
          ++ str " in " ++ pr_econstr_pat env ise rule))
    | LetIn (_, v, _, b) ->
      if b <> mkRel 1 then KpatLet, f, a else KpatFlex, v, a
    | Lambda _ -> KpatLam, f, a
    | _ -> KpatRigid, f, a in
  let aa = Array.of_list a in
  let p' = evars_for_FO ~hack ~rigid env ise (mkApp (f, aa)) in
  let pat = { up_k = k; up_FO = p'; up_f = f; up_a = aa; up_ok = ok; up_dir = dir; up_t = t; up_ext = ext } in
  { tpat_sigma; tpat_pats = pats @ [pat] }

(* Specialize a pattern after a successful match: assign a precise head *)
(* kind and arity for Proj and Flex patterns.                           *)
let ungen_upat lhs (c, sigma, t) u =
  let f, a = safeDestApp sigma lhs in
  let k = match kind (EConstr.Unsafe.to_constr f) with
  | Var _ | Ind _ | Construct _ -> KpatFixed
  | Const _ -> KpatConst
  | Evar (k, _) -> if is_defined sigma k then raise NoMatch else KpatEvar k
    (* FIXME: why do we observe defined evars here? *)
  | LetIn _ -> KpatLet
  | Lambda _ -> KpatLam
  | _ -> KpatRigid in
  c, sigma, {u with up_k = k; up_FO = (Unification.Meta.empty, lhs); up_f = f; up_a = a; up_t = t}

let nb_cs_proj_args env ise pc f u =
  let open EConstr in
  let open Structures in
  let open ValuePattern in
  let na k =
    let open CanonicalSolution in
    let _, { constant; body; cvalue_arguments } = find env ise (GlobRef.ConstRef pc, k) in
    let n = List.length cvalue_arguments in
    let () =
      debug_canonical_structures (fun () ->
        let field label pp = hov 2 (str label ++ str ":" ++ spc () ++ pp) in
        v 0 (str "ssrmatching canonical projection arity" ++
          fnl () ++ field "projection" (Nametab.pr_global_env Id.Set.empty (GlobRef.ConstRef pc)) ++
          fnl () ++ field "key" (ValuePattern.print k) ++
          fnl () ++ field "instance" (hov 1 (Termops.Internal.print_constr_env env ise constant)) ++
          fnl () ++ field "registered body" (hov 1 (Termops.Internal.print_constr_env env ise body)) ++
          fnl () ++ field "stored key arg count" (int n)))
    in
    n in
  try match EConstr.kind ise f with
  | Prod _ -> na Prod_cs
  | Sort s -> na (Sort_cs (ESorts.quality_or_set ise s))
  (* The projection itself: its parameters and the record are arguments of
     the constant but not of the primitive projection *)
  | Const (c',_) when Environ.QConstant.equal env c' pc -> proj_nparams env pc
  | Proj (c',_,_) when Environ.QConstant.equal env ((Environ.projection_repr_constant env (Projection.repr c'))) pc -> 0
  (* A value which is a primitive projection: the first argument of the key
     is the record, which is not an argument of [f] ... *)
  | Proj (c',_,_) -> na (Proj_cs (Names.Projection.repr c')) - 1
  (* ... unless [f] is the compatibility constant of the projection, which is
     also applied to the parameters of the record *)
  | Const (c',_) when PrimitiveProjections.mem c' ->
    let p = Option.get (PrimitiveProjections.find_opt c') in
    na (Proj_cs p) + Names.Projection.Repr.npars p
  | Var _ | Ind _ | Construct _ | Const _ -> na (Const_cs (fst @@ destRef ise f))
  | _ -> -1
  with Not_found -> -1

let isEvar_k ise k f =
  match EConstr.kind ise f with Evar (k', _) -> k = k' | _ -> false

let nb_args sigma c =
  match EConstr.kind sigma c with App (_, a) -> Array.length a | _ -> 0

let mkSubArg i a =
  if i = Array.length a then a else Array.sub a 0 i
let mkSubApp f i a =
  let open EConstr in
  if i = 0 then f else mkApp (f, mkSubArg i a)

let splay_app ise =
  let rec loop c a = match EConstr.kind ise c with
  | App (f, a') -> loop f (Array.append a' a)
  | Cast (c', _, _) -> loop c' a
  | _ -> c, a in
  fun c -> match EConstr.kind ise c with
  | App (f, a) -> loop f a
  | Cast _ | Evar _ -> loop c [| |]
  | _ -> c, [| |]

let filter_upat env sigma i0 f n u fpats =
  let open EConstr in
  let na = Array.length u.up_a in
  if n < na then fpats else
  let np = match u.up_k with
  | KpatConst when eq_constr_nounivs sigma u.up_f f -> na
  | KpatFixed when eq_constr_nounivs sigma u.up_f f -> na
  | KpatEvar k when isEvar_k sigma k f -> na
  | KpatLet when isLetIn sigma f -> na
  | KpatLam when isLambda sigma f -> na
  | KpatRigid when isRigid sigma f -> na
  | KpatFlex -> na
  | KpatProj pc ->
    let np = na + nb_cs_proj_args env sigma pc f u in if n < np then -1 else np
  | _ -> -1 in
  if np < na then fpats else
  let () = if !i0 < np then i0 := n in (u, np) :: fpats

let eq_prim_proj env sigma c t = match EConstr.kind sigma t with
  | Proj(p,_,_) -> Environ.QConstant.equal env ((Environ.projection_repr_constant env (Projection.repr p))) c
  | _ -> false

(* The parameters and the record of a projection are arguments of its constant
   but not of the primitive projection: [proj_nargs env sigma pc f] is the
   number of such arguments of the head [f] of an application of [pc] *)
let proj_nargs env sigma pc f = match EConstr.kind sigma f with
  | Proj _ -> 0
  | _ -> proj_nparams env pc

let filter_upat_FO env sigma i0 f n u fpats =
  let open EConstr in
  let np = nb_args sigma (snd u.up_FO) in
  let np = match u.up_k with
  | KpatProj pc when isRefX env sigma (ConstRef pc) f || eq_prim_proj env sigma pc f ->
    (* The pattern and [f] may be different forms of the projection *)
    let fp, _ = decompose_app sigma u.up_f in
    np - proj_nargs env sigma pc fp + proj_nargs env sigma pc f
  | _ -> np in
  if n < np then fpats else
  let ok = match u.up_k with
  | KpatConst -> eq_constr_nounivs sigma u.up_f f
  | KpatFixed -> eq_constr_nounivs sigma u.up_f f
  | KpatEvar k -> isEvar_k sigma k f
  | KpatLet -> isLetIn sigma f
  | KpatLam -> isLambda sigma f
  | KpatRigid -> isRigid sigma f
  | KpatProj pc -> isRefX env sigma (ConstRef pc) f || eq_prim_proj env sigma pc f
  | KpatFlex -> i0 := n; true in
  if ok then begin if !i0 < np then i0 := np; (u, np) :: fpats end else fpats

(* The evar map carries the universe state obtained by the match *)
exception FoundUnif of (bool * evar_map * tpattern)
(* Note: we don't update env as we descend into the term, as the primitive *)
(* unification procedure always rejects subterms with bound variables.     *)

let dont_impact_evars_in sigma0 cl =
  let evs_in_cl = Evd.evars_of_term sigma0 cl in
  fun sigma -> Evar.Set.for_all (fun k ->
    try let _ = Evd.find_undefined sigma k in true
    with Not_found -> false) evs_in_cl

(* The evars and universes specific to a pattern are only added to the evar
   map when this pattern is considered. [None] if its universes are not
   compatible with the current universe state: the pattern cannot match. *)
let upat_ise ise =
  let cache = ref [] in
  fun u ->
    match u.up_ext with
    | None -> Some ise
    | Some ext ->
      match List.assq_opt u !cache with
      | Some ise -> ise
      | None ->
        let ise_u =
          try Some (extend_evar_map ise ext)
          with e when CErrors.noncritical e -> None
        in
        cache := (u, ise_u) :: !cache; ise_u

let filter_upats upat_ise filter upats =
  List.fold_right (fun u fpats -> match upat_ise u with
      | None -> fpats
      | Some ise -> filter ise u fpats) upats []

(* We are forced to duplicate code between the FO/HO matching because we    *)
(* have to work around several kludges in unify.ml:                         *)
(*  - w_unify drops into second-order unification when the pattern is an    *)
(*    application whose head is a meta.                                     *)
(*  - w_unify tries to unify types without subsumption when the pattern     *)
(*    head is an evar or meta (e.g., it fails on ?1 = nat when ?1 : Type).  *)
(*  - w_unify expands let-in (zeta conversion) eagerly, whereas we want to  *)
(*    match a head let rigidly.                                             *)
let match_upats_FO upats env sigma0 ise orig_c =
  let dont_impact_evars = dont_impact_evars_in sigma0 orig_c in
  let upat_ise = upat_ise ise in
  let rec loop c =
    let f, a = splay_app ise c in let i0 = ref (-1) in
    let fpats =
      filter_upats upat_ise (fun ise -> filter_upat_FO env ise i0 f (Array.length a)) upats in
    while !i0 >= 0 do
      let i = !i0 in i0 := -1;
      let c' = mkSubApp f i a in
      let one_match (u, np) =
        let open EConstr in
         let skip =
           if i <= np then i < np else
           if u.up_k == KpatFlex then begin i0 := i - 1; false end else
           begin if !i0 < np then i0 := np; true end in
         if skip || not (EConstr.Vars.closed0 ise c') then () else try
           let ise = Option.get (upat_ise u) in
           let () = match u.up_k with
           | KpatFlex ->
             let kludge v = mkLambda (make_annot Anonymous ERelevance.relevant, mkProp, v) in
             let (metas, p_FO) = u.up_FO in
             unif_FO env ise metas (kludge p_FO) (kludge c')
           | KpatLet ->
             let kludge vla =
               let vl, a = safeDestApp ise vla in
               let x, v, t, b = destLetIn ise vl in
               mkApp (mkLambda (x, t, b), Array.cons v a)
             in
             let (metas, p_FO) = u.up_FO in
             unif_FO env ise metas (kludge p_FO) (kludge c')
           | _ ->
             let (metas, p_FO) = u.up_FO in
             unif_FO env ise metas p_FO c'
           in
           let ise' = (* Unify again using HO to assign evars *)
             if u.up_k = KpatConst || u.up_k = KpatFixed then
              try
                let ise = unif_head ise u.up_f f in
                unif_HO_args env ise u.up_a (i - Array.length u.up_a) a
              with e when CErrors.noncritical e -> raise NoMatch
             else
              let p = mkApp (u.up_f, u.up_a) in
              try unif_HO env ise p c'
              with e when CErrors.noncritical e -> raise NoMatch in
           let lhs = mkSubApp f i a in
           let pt' = unif_end env sigma0 ise' u.up_t (u.up_ok lhs) in
           if option_LegacyFoUnif () || Evar.Set.equal
                (Evd.evars_of_term ise' (mkApp (u.up_f, u.up_a)))
                (Evd.evars_of_term ise' lhs)
           then raise (FoundUnif (ungen_upat lhs pt' u))
           else (pp(lazy(str "not ground" ++ pr_econstr_pat env ise' (mkApp (u.up_f, u.up_a))));raise NoMatch)
       with FoundUnif (_, s, _) as sig_u when dont_impact_evars s -> raise sig_u
       | Not_found -> CErrors.anomaly (str"incomplete ise in match_upats_FO.")
       | e when CErrors.noncritical e -> pp(lazy(str"FO fail: " ++ CErrors.print_no_report e)); () in
    List.iter one_match fpats
  done;
  iter_constr_LR ise loop f; Array.iter loop a in
  try loop orig_c with Invalid_argument _ -> CErrors.anomaly (str"IN FO.")


let match_upats_HO ~on_instance upats env sigma0 ise c =
 let dont_impact_evars = dont_impact_evars_in sigma0 c in
 let upat_ise = upat_ise ise in
 let it_did_match = ref false in
 let failed_because_of_TC = ref false in
 let nrels = Environ.nb_rel env in
 let rec aux upats env sigma0 ise c =
  let f, a = splay_app ise c in let i0 = ref (-1) in
  let fpats =
    filter_upats upat_ise (fun ise -> filter_upat env ise i0 f (Array.length a)) upats
  in
  while !i0 >= 0 do
    let i = !i0 in i0 := -1;
    let one_match (u, np) =
      let skip =
        if i <= np then i < np else
        if u.up_k == KpatFlex then begin i0 := i - 1; false end else
        begin if !i0 < np then i0 := np; true end in
      if skip then () else try
        let ise = Option.get (upat_ise u) in
        let depth = Environ.nb_rel env - nrels in
        let u =
          if Int.equal depth 0 then u
          else { u with up_f = EConstr.Vars.lift depth u.up_f; up_a = Array.map (EConstr.Vars.lift depth) u.up_a }
        in
        let ise' = match u.up_k with
        | KpatFixed
        | KpatConst -> (* Ensure universe instances are unified *)
          unif_head ise u.up_f f
        | KpatEvar _ ->
          let open EConstr in
          let pka = Evd.expand_existential ise @@ destEvar ise u.up_f in
          let ka = Evd.expand_existential ise @@ destEvar ise f in
          let fold ise pk k = unif_HO env ise pk k in
          List.fold_left2 fold ise pka ka
        | KpatLet ->
          let open EConstr in
          let x, v, t, b = destLetIn ise f in
          let _, pv, _, pb = destLetIn ise u.up_f in
          let ise' = unif_HO env ise pv v in
          unif_HO
            (EConstr.push_rel (Context.Rel.Declaration.LocalAssum(x, t)) env)
            ise' pb b
        | KpatFlex | KpatProj _ ->
          let fa = mkSubApp f (i - Array.length u.up_a) a in
          pp(lazy(str"FLEX " ++ pr_econstr_env env ise u.up_f ++ str" = " ++ pr_econstr_env env ise fa));
          begin match EConstr.kind ise f, EConstr.kind ise u.up_f with
          | Proj _, _ | _, Proj _ ->
            (* with primitive projections we "lose" parameters so we unify
             * the type of the arguments to retrieve that information. The
             * terms are tried first: canonical structure inference may be
             * what determines the parameters. *)
            let unif_types ise =
              let tuf = Retyping.get_type_of ~lax:true env ise u.up_f in
              let tfa = Retyping.get_type_of ~lax:true env ise fa in
              unif_HO env ise tuf tfa in
            begin
              try unif_types (unif_HO env ise u.up_f fa)
              with e when CErrors.noncritical e ->
                unif_HO env (unif_types ise) u.up_f fa
            end
          | _ -> unif_HO env ise u.up_f fa
          end
        | _ -> unif_HO env ise u.up_f f in
        let ise'' = unif_HO_args env ise' u.up_a (i - Array.length u.up_a) a in
        let lhs = mkSubApp f i a in
        let pt' = unif_end env sigma0 ise'' u.up_t (u.up_ok lhs) in
        on_instance (ungen_upat lhs pt' u)
      with FoundUnif (_, s, _) as sig_u when dont_impact_evars s -> raise sig_u
      | NoProgress -> it_did_match := true
      | Pretype_errors.PretypeError
         (_,_,Pretype_errors.UnsatisfiableConstraints _) ->
          failed_because_of_TC:=true
      | e when CErrors.noncritical e -> () in
    List.iter one_match fpats
  done;
  iter_constr_LR_with_env env ise (fun env -> aux upats env sigma0 ise) f;
  Array.iter (aux upats env sigma0 ise) a
 in
 aux upats env sigma0 ise c;
 if !it_did_match then raise NoProgress;
 !failed_because_of_TC


let fixed_upat evd = function
| {up_k = KpatFlex | KpatEvar _ | KpatProj _} -> false
| {up_t = t} -> not (occur_existential evd t)

let do_once r f = match !r with Some _ -> () | None -> r := Some (f ())

let assert_done r =
  match !r with Some x -> x | None -> CErrors.anomaly (str"do_once never called.")

type subst = Environ.env -> UState.t -> EConstr.t -> EConstr.t -> int -> EConstr.t * UState.t
type 'a find_P =
  Environ.env -> UState.t -> EConstr.t -> int ->
  k:subst -> 'a * UState.t

type conclude = unit ->
  EConstr.t * ssrdir * (bool * Evd.evar_map * EConstr.t)

let rec uniquize = function
  | [] -> []
  | (_, sigma, { up_f = f; up_a = a; up_t = t } as x) :: xs ->
    let nf_evar sigma c = EConstr.Unsafe.to_constr (Evarutil.nf_evar sigma c) in
    let equal sigma1 sigma2 c1 c2 = Constr.equal (nf_evar sigma1 c1) (nf_evar sigma2 c2) in
    let neq (_, sigma1, { up_f = f1; up_a = a1; up_t = t1 }) =
      not (equal sigma sigma1 t t1 &&
           equal sigma sigma1 f f1 && CArray.for_all2 (equal sigma sigma1) a a1) in
    x :: uniquize (List.filter neq xs)

type occ_state = {
  max_occ : int;
  nocc : int;
  occ_set : bool array; (* immutable after creation *)
  use_occ : bool;
  skip_occ : bool;
}

let create_occ_state occ =
  let use_occ, occ_list = match occ with
  | Some (true, ol) -> ol = [], ol
  | Some (false, ol) -> ol <> [], ol
  | None -> false, [] in
  let max_occ = List.fold_right max occ_list 0 in
  let occ_set = Array.make max_occ (not use_occ) in
  let _ = List.iter (fun i -> occ_set.(i - 1) <- use_occ) occ_list in
  let skip_occ = if max_occ = 0 then use_occ else false in
  { max_occ; nocc = 0; occ_set; skip_occ; use_occ }

let subst_occ occ_ref =
  let occ = !occ_ref in
  let { nocc; max_occ; occ_set; use_occ } = occ in
  let nocc = nocc + 1 in
  let () = occ_ref := { !occ_ref with nocc } in
  let () = if Int.equal nocc max_occ then occ_ref := { !occ_ref with skip_occ = use_occ } in
  if nocc <= max_occ then occ_set.(nocc - 1) else not use_occ

let match_EQ env sigma (ise, u) =
  let open EConstr in
  match u.up_k with
  | KpatLet ->
    let x, pv, t, pb = destLetIn sigma u.up_f in
    let env' =
      EConstr.push_rel (Context.Rel.Declaration.LocalAssum(x, t)) env in
    let match_let f = match EConstr.kind ise f with
    | LetIn (_, v, _, b) ->
      begin match unif_EQ env sigma pv v with
      | Some sigma' -> unif_EQ env' sigma' pb b
      | None -> None end
    | _ -> None in match_let
  | KpatFixed | KpatConst -> fun c ->
    if not (eq_constr_nounivs sigma u.up_f c) then None
    else
      (try Some (unif_head sigma u.up_f c)
       with UGraph.UniverseInconsistency _ | Evd.UniversesDiffer
          | QGraph.EliminationError _ -> None)
  | KpatLam -> fun c ->
      (match EConstr.kind sigma c with
      | Lambda _ -> unif_EQ env sigma u.up_f c
      | _ -> None)
  | _ -> unif_EQ env sigma u.up_f

let p2t p = EConstr.mkApp(p.up_f,p.up_a)

let source env ise upats_origin upats = match upats_origin, upats with
  | None, [p] ->
      (if fixed_upat ise p then str"term " else str"partial term ") ++
      pr_econstr_pat env ise (p2t p) ++ spc()
  | Some (dir,rule), [p] -> str"The " ++ pr_dir_side dir ++ str" of " ++
      pr_econstr_pat env ise rule ++ fnl() ++ ws 4 ++ pr_econstr_pat env ise (p2t p) ++ fnl()
  | Some (dir,rule), _ -> str"The " ++ pr_dir_side dir ++ str" of " ++
      pr_econstr_pat env ise rule ++ spc()
  | _, [] | None, _::_::_ ->
      CErrors.anomaly (str"mk_tpattern_matcher with no upats_origin.")

type ssrmatching_failure =
| SsrTCFail
| SsrMatchFail
| SsrProgressFail
| SsrOccMissing of int * int * EConstr.t

let pr_ssrmatching_failure env sigma upats_origin upats = function
| SsrTCFail ->
  source env sigma upats_origin upats ++ strbrk"matches but type classes inference fails"
| SsrMatchFail ->
  source env sigma upats_origin upats ++ str "does not match any subterm of the goal"
| SsrProgressFail ->
  let dir = match upats_origin with Some (d,_) -> d | _ ->
    CErrors.anomaly (str"mk_tpattern_matcher with no upats_origin.")
  in
  str"all matches of "++ source env sigma upats_origin upats ++ str"are equal to the " ++ pr_dir_side (inv_dir dir)
| SsrOccMissing (nocc, max_occ, p') ->
  str"Only " ++ int nocc ++ str" < " ++ int max_occ ++
  str(String.plural nocc " occurrence") ++ match upats_origin with
  | None -> str" of" ++ spc() ++ pr_econstr_pat env sigma p'
  | Some (dir,rule) -> str" of the " ++ pr_dir_side dir ++ fnl() ++
      ws 4 ++ pr_econstr_pat env sigma p' ++ fnl () ++
      str"of " ++ pr_econstr_pat env sigma rule

exception SsrMatchingFailure of
  Environ.env * Evd.evar_map * (ssrdir * EConstr.t) option * tpattern list * ssrmatching_failure

let _ = CErrors.register_handler begin function
| SsrMatchingFailure (env, sigma, upats_origin, upats, e) ->
  Some (pr_ssrmatching_failure env sigma upats_origin upats  e)
| _ -> None
end

let ssrfail env sigma upats_origin upats e =
  raise (SsrMatchingFailure (env, sigma, upats_origin, upats, e))

exception NoMatchTC

(* [sigma] carries the current universe state, which is threaded through the
   matches and calls to [k]. *)
let subst_tpattern env sigma ise u occ_state c h k =
  let {up_f = pf; up_a = pa} = u in
  let evd = ref sigma in
  let match_EQ f = match_EQ env !evd (ise, u) f in
  let pn = Array.length pa in
  let rec subst_loop (env,h as acc) c' =
    if !occ_state.skip_occ then c' else
    let f, a = splay_app sigma c' in
    let test () = match match_EQ f with
      | Some sigma ->
        (match unif_EQ_args env sigma pa a with
         | Some sigma -> evd := sigma; true
         | None -> false)
      | None -> false
    in
    if Array.length a >= pn && test () then
      let open EConstr in
      let a1, a2 = Array.chop (Array.length pa) a in
      let fa1 = mkApp (f, a1) in
      let f' =
        if subst_occ occ_state then
          let f', us = k env (Evd.ustate !evd) u.up_t fa1 h in
          evd := Evd.set_ustate !evd us; f'
        else fa1 in
      mkApp (f', Array.map_left (subst_loop acc) a2)
    else
      let open EConstr in
      (* TASSI: clear letin values to avoid unfolding *)
      let inc_h rd (env,h') =
        let ctx_item =
          match rd with
          | Context.Rel.Declaration.LocalAssum _ as x -> x
          | Context.Rel.Declaration.LocalDef (x,_,y) ->
              Context.Rel.Declaration.LocalAssum(x,y) in
        EConstr.push_rel ctx_item env, h' + 1 in
      let self acc c = subst_loop acc c in
      let f' = map_constr_with_binders_left_to_right env sigma inc_h self acc f in
      mkApp (f', Array.map_left (subst_loop acc) a) in
  let c = subst_loop (env, h) c in
  !evd, c

let find_all_instances sigma0 { tpat_sigma = ise; tpat_pats = upats } : unit find_P =
  let occ_state = ref (create_occ_state None) in
  fun env us c h ~k ->
  let ise = Evd.set_ustate ise us in
  let instances = ref [] in
  let on_instance x = instances := !instances @ [x] in
  let () = match match_upats_HO ~on_instance upats env sigma0 ise c with
  | (_ : bool) -> ()
  | exception (NoMatch | NoProgress) -> ()
  in
  let ans = uniquize !instances in
  (* Instances are independent, the universe state is not threaded *)
  let iter (expl, sigma, u) =
    let _, _ = subst_tpattern env sigma ise u occ_state c h k in
    ()
  in
  List.iter iter ans, us

let find_tpattern ~disable_FO ~raise_NoMatch ~upat_that_matched ~upats_origin ~upats sigma0 ise occ_state : EConstr.t find_P =
  fun env us c h ~k ->
  let upat_that_matched_ref = upat_that_matched in
  let upat_that_matched = match !upat_that_matched_ref with
  | None ->
    let ise = Evd.set_ustate ise us in
    let on_instance x = raise (FoundUnif x) in
    let ans =
      try
        let () = if not disable_FO then match_upats_FO upats env sigma0 ise c in
        if match_upats_HO ~on_instance upats env sigma0 ise c then raise NoMatchTC else raise NoMatch
      with
      | FoundUnif sigma_u -> sigma_u
      | NoMatch ->
        if raise_NoMatch then raise NoMatch
        else ssrfail env ise upats_origin upats SsrMatchFail
      | NoMatchTC ->
        if raise_NoMatch then raise NoMatch
        else ssrfail env ise upats_origin upats SsrTCFail
      | NoProgress ->
        if raise_NoMatch then raise NoMatch
        else ssrfail env ise upats_origin upats SsrProgressFail
    in
    env, ans
  | Some (env, (expl, sigma, u)) ->
    (* The current universe state [us] extends the one of the previous match *)
    env, (expl, Evd.set_ustate sigma us, u)
  in
  let expl, sigma, u = snd upat_that_matched in
(*   pp(lazy(str"sigma@tmatch=" ++ pr_evar_map None sigma)); *)
  if !occ_state.skip_occ then ((*ignore(k env u.up_t 0);*) c, Evd.ustate sigma)
  else
    let sigma, c = subst_tpattern env sigma ise u occ_state c h k in
    (* Record universe unifications for followup EQ matches in later occurrences of a pattern *)
    let () =
      let (env, _) = upat_that_matched in
      upat_that_matched_ref := Some (env, (expl, sigma, u))
    in
    c, Evd.ustate sigma

let conclude_tpattern ~raise_NoMatch ~upat_that_matched ~upats_origin ~upats occ : conclude = fun () ->
  let { max_occ; nocc } = !occ in
  let env, (c, sigma, ({up_f = pf; up_a = pa} as u)) =
    match !upat_that_matched with
    | Some (env, x) -> env, x | None when raise_NoMatch -> raise NoMatch
    | None -> CErrors.anomaly (str"companion function never called.") in
  let p' = EConstr.mkApp (pf, pa) in
  if max_occ <= nocc then p', u.up_dir, (c, sigma, u.up_t)
  else ssrfail env sigma upats_origin upats (SsrOccMissing (nocc, max_occ, p'))

(* upats_origin makes a better error message only            *)
let mk_tpattern_matcher
  ?(raise_NoMatch=false) ?upats_origin sigma0 occ { tpat_sigma = ise; tpat_pats = upats }
=
  let occ_state = ref (create_occ_state occ) in
  let upat_that_matched = ref None in
  let disable_FO = occ = Some(true,[1]) in
  find_tpattern ~disable_FO ~raise_NoMatch ~upat_that_matched ~upats_origin ~upats sigma0 ise occ_state,
  conclude_tpattern ~raise_NoMatch ~upat_that_matched ~upats_origin ~upats occ_state

type ('inpat, 'term) ssrpattern =
  | T of 'term
  | In_T of 'term
  | X_In_T of 'inpat
  | In_X_In_T of 'inpat
  | E_In_X_In_T of 'term * 'inpat
  | E_As_X_In_T of 'term * 'inpat

let pr_in_pattern pr_ident pr_term (x, t) =
  pr_ident x ++ str " in " ++ pr_term t

let pr_pattern pr_ident pr_term = function
  | T t -> pr_term t
  | In_T t -> str "in " ++ pr_term t
  | X_In_T p -> pr_in_pattern pr_ident pr_term p
  | In_X_In_T p -> str "in " ++ pr_in_pattern pr_ident pr_term p
  | E_In_X_In_T (e, p) ->
      pr_term e ++ str " in " ++ pr_in_pattern pr_ident pr_term p
  | E_As_X_In_T (e, p) ->
      pr_term e ++ str " as " ++ pr_in_pattern pr_ident pr_term p

let pr_hole pr_constr e = pr_constr (EConstr.mkEvar e)

type in_pattern = {
  in_hole : EConstr.existential;
  in_func : EConstr.t;
  in_patt : EConstr.t; (* in_patt := in_func{#1 := in_hole} *)
}

let pr_in_pattern_aux pr_constr { in_hole = x; in_patt = t} =
  pr_hole pr_constr x ++ str " in " ++ pr_constr t

let pr_pattern_aux pr_constr = function
  | T t -> pr_constr t
  | In_T t -> str "in " ++ pr_constr t
  | X_In_T p -> pr_in_pattern_aux pr_constr p
  | In_X_In_T p -> str "in " ++ pr_in_pattern_aux pr_constr p
  | E_In_X_In_T (e, p) ->
      pr_constr e ++ str " in " ++ pr_in_pattern_aux pr_constr p
  | E_As_X_In_T (e, p) ->
      pr_constr e ++ str " as " ++ pr_in_pattern_aux pr_constr p

type pattern = {
  pat_sigma : Evd.evar_map;
  pat_pat : (in_pattern, EConstr.t) ssrpattern;
}

let pp_pattern env { pat_sigma = sigma; pat_pat = p } =
  pr_pattern_aux (fun t -> pr_econstr_pat env sigma t) p

(* A pattern whose terms are normalized, with the extension of its base
   it needs. [pext_pattern] is the original pattern, for printing. *)
type pattern_extension = {
  pext_pattern : pattern;
  pext_pat : (in_pattern, EConstr.t) ssrpattern;
  pext_ext : evar_map_extension;
}

let pattern_extension ~env ~base ({ pat_sigma = sigma; pat_pat } as p) =
  let nf = nf_evars_univs sigma in
  let nf_in { in_hole; in_func; in_patt } =
    let in_hole = match EConstr.kind sigma (nf (EConstr.mkEvar in_hole)) with
      | Evar e -> e
      | _ -> in_hole
    in
    { in_hole; in_func = nf in_func; in_patt = nf in_patt }
  in
  let in_terms { in_hole; in_func; in_patt } = [EConstr.mkEvar in_hole; in_func; in_patt] in
  let pext_pat, terms = match pat_pat with
    | T t -> let t = nf t in T t, [t]
    | In_T t -> let t = nf t in In_T t, [t]
    | X_In_T q -> let q = nf_in q in X_In_T q, in_terms q
    | In_X_In_T q -> let q = nf_in q in In_X_In_T q, in_terms q
    | E_In_X_In_T (e, q) ->
      let e = nf e and q = nf_in q in E_In_X_In_T (e, q), e :: in_terms q
    | E_As_X_In_T (e, q) ->
      let e = nf e and q = nf_in q in E_As_X_In_T (e, q), e :: in_terms q
  in
  { pext_pattern = p; pext_pat;
    pext_ext = evar_map_extension ~env ~base sigma terms }

let extend_pattern sigma { pext_pat; pext_ext } =
  { pat_sigma = extend_evar_map sigma pext_ext; pat_pat = pext_pat }

let pp_pattern_extension env { pext_pattern } = pp_pattern env pext_pattern

type cpattern =
  { kind : ssrtermkind
  ; pattern : Genintern.glob_constr_and_expr
  ; interpretation : Tacinterp.interp_sign option }

let pr_term {kind; pattern; _} =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  pr_guarded (guard_term kind) (pr_glob_constr_and_expr env sigma) pattern
let prl_term {kind; pattern; _} =
  let env = Global.env () in
  let sigma = Evd.from_env env in
  pr_guarded (guard_term kind) (prl_glob_constr_and_expr env sigma) pattern

let pr_cpattern = pr_term

let pr_pattern_w_ids = pr_pattern pr_id prl_term

let mk_term k c ist = {kind=k; pattern=(mkRHole, Some c); interpretation=ist}
let mk_lterm = mk_term NoFlag

let glob_ssrterm gs = function
  | {kind; pattern=(_, Some c); interpretation=None} ->
    let x = Tacintern.intern_constr gs c in
    {kind; pattern=(fst x, Some c); interpretation=None}
  | ct -> ct

(* ssrterm conbinators *)
let combineCG t1 t2 f g =
  let mk_ist i1 i2 = match i1, i2 with
    | None, Some i -> Some i
    | Some i, None -> Some i
    | None, None -> None
    | Some i, Some j when i == j -> Some i
    | _ -> CErrors.anomaly (Pp.str "combineCG: different ist") in
  match t1, t2 with
  | {kind=x; pattern=(t1, None); interpretation=i1}, {pattern=(t2, None); interpretation=i2} ->
    {kind=x; pattern=(g t1 t2, None); interpretation = mk_ist i1 i2}
  | {kind=x; pattern=(_, Some t1); interpretation=i1}, {pattern=(_, Some t2); interpretation=i2} ->
    {kind=x; pattern=(mkRHole, Some (f t1 t2)); interpretation = mk_ist i1 i2}
  | _, {pattern=(_, None); _} -> CErrors.anomaly (str"have: mixed C-G constr.")
  | _ -> CErrors.anomaly (str"have: mixed G-C constr.")
let loc_ofCG = function
  | {pattern = (s, None); _} -> Glob_ops.loc_of_glob_constr s
  | {pattern = (_, Some s); _} -> Constrexpr_ops.constr_loc s

(* This piece of code asserts the following notations are reserved *)
(* Reserved Notation "( a 'in' b )"        (at level 0).           *)
(* Reserved Notation "( a 'as' b )"        (at level 0).           *)
(* Reserved Notation "( a 'in' b 'in' c )" (at level 0).           *)
(* Reserved Notation "( a 'as' b 'in' c )" (at level 0).           *)
let glob_cpattern gs p =
  pp(lazy(str"globbing pattern: " ++ pr_term p));
  let glob x = (glob_ssrterm gs (mk_lterm x None)).pattern in
  let encode k s l =
    let name = Name (Id.of_string ("_ssrpat_" ^ s)) in
    {kind=k; pattern=(mkRCast mkRHole (mkRLambda name mkRHole (mkRApp mkRHole l)), None); interpretation=None} in
  let bind_in t1 t2 =
    let mkCHole = mkCHole ~loc:None in let n = Name (destCVar t1) in
    fst (glob (mkCCast mkCHole (mkCLambda n mkCHole t2))) in
  let check_var t2 = if not (isCVar t2) then
    loc_error (constr_loc t2) "Only identifiers are allowed here" in
  match p with
  | {pattern = (_, None); _} as x -> x
  | {kind=k; pattern=(v, Some t); _} as orig ->
     if k = Cpattern then glob_ssrterm gs {kind=InParens; pattern=(v, Some t); interpretation=None} else
     match t.CAst.v with
     | CNotation(_,{ntn_entry = InConstrEntry; ntn_key = "( _ in _ )"}, [NtnTypeArg (NtnTypeArgConstr t1); NtnTypeArg (NtnTypeArgConstr t2)]) ->
       (try match glob t1, glob t2 with
          | (r1, None), (r2, None) -> encode k "In" [r1;r2]
          | (r1, Some _), (r2, Some _) when isCVar t1 ->
            encode k "In" [r1; r2; bind_in t1 t2]
          | (r1, Some _), (r2, Some _) -> encode k "In" [r1; r2]
          | _ -> CErrors.anomaly (str"where are we?.")
        with e when CErrors.noncritical e && isCVar t1 -> encode k "In" [bind_in t1 t2])
     | CNotation(_,{ntn_entry = InConstrEntry; ntn_key = "( _ in _ in _ )"}, [NtnTypeArg (NtnTypeArgConstr t1); NtnTypeArg (NtnTypeArgConstr t2); NtnTypeArg (NtnTypeArgConstr t3)]) ->
         check_var t2; encode k "In" [fst (glob t1); bind_in t2 t3]
     | CNotation(_,{ntn_entry = InConstrEntry; ntn_key = "( _ as _ )"}, [NtnTypeArg (NtnTypeArgConstr t1); NtnTypeArg (NtnTypeArgConstr t2)]) ->
         encode k "As" [fst (glob t1); fst (glob t2)]
     | CNotation(_,{ntn_entry = InConstrEntry; ntn_key = "( _ as _ in _ )"}, [NtnTypeArg (NtnTypeArgConstr t1); NtnTypeArg (NtnTypeArgConstr t2); NtnTypeArg (NtnTypeArgConstr t3)]) ->
         check_var t2; encode k "As" [fst (glob t1); bind_in t2 t3]
     | _ -> glob_ssrterm gs orig

let glob_in_pattern s (x, t) =
  (x, glob_ssrterm s t)

let glob_rpattern s p =
  match p with
  | T t -> T (glob_cpattern s t)
  | In_T t -> In_T (glob_ssrterm s t)
  | X_In_T p -> X_In_T (glob_in_pattern s p)
  | In_X_In_T p -> In_X_In_T (glob_in_pattern s p)
  | E_In_X_In_T (e, p) -> E_In_X_In_T (glob_ssrterm s e, glob_in_pattern s p)
  | E_As_X_In_T (e, p) -> E_As_X_In_T (glob_ssrterm s e, glob_in_pattern s p)

let subst_ssrterm s {kind; pattern; interpretation} =
  {kind; pattern=Tacsubst.subst_glob_constr_and_expr s pattern; interpretation}

let subst_in_pattern s (x, t) =
  (x, subst_ssrterm s t)

let subst_rpattern s = function
  | T t -> T (subst_ssrterm s t)
  | In_T t -> In_T (subst_ssrterm s t)
  | X_In_T p -> X_In_T (subst_in_pattern s p)
  | In_X_In_T p -> In_X_In_T (subst_in_pattern s p)
  | E_In_X_In_T (e, p) -> E_In_X_In_T (subst_ssrterm s e, subst_in_pattern s p)
  | E_As_X_In_T (e, p) -> E_As_X_In_T (subst_ssrterm s e, subst_in_pattern s p)

let interp_ssrterm ist {kind; pattern; _} = {kind; pattern; interpretation = Some ist}

let interp_inpattern s (x, t) =
  (interp_ssrterm s x, interp_ssrterm s t)

let interp_rpattern s = function
  | T t -> T (interp_ssrterm s t)
  | In_T t -> In_T (interp_ssrterm s t)
  | X_In_T p -> X_In_T (interp_inpattern s p)
  | In_X_In_T p -> In_X_In_T (interp_inpattern s p)
  | E_In_X_In_T (e, p) ->
    E_In_X_In_T (interp_ssrterm s e, interp_inpattern s p)
  | E_As_X_In_T (e, p) ->
    E_As_X_In_T (interp_ssrterm s e, interp_inpattern s p)

let interp_rpattern0 ist _ _ t = interp_rpattern ist t

let tag_of_cpattern p = p.kind
let loc_of_cpattern = loc_ofCG
type occ = (bool * int list) option

type rpattern = (cpattern * cpattern, cpattern) ssrpattern
let pr_rpattern = pr_pattern pr_cpattern pr_cpattern

let wit_rpatternty = add_genarg "rpatternty" (fun env sigma -> pr_pattern pr_cpattern pr_cpattern)

let id_of_cpattern {pattern = (c1, c2); _} =
  let open CAst in
  match DAst.get c1, c2 with
  | _, Some { v = CRef (qid, _) } when qualid_is_ident qid ->
    Some (qualid_basename qid)
  | _, Some { v = CAppExpl ((qid, _), []) } when qualid_is_ident qid ->
    Some (qualid_basename qid)
  | GRef (GlobRef.VarRef x, _), None -> Some x
  | _ -> None
let id_of_Cterm t = match id_of_cpattern t with
  | Some x -> x
  | None -> loc_error (loc_of_cpattern t) "Only identifiers are allowed here"

let interp_open_constr ist env sigma gc =
  Tacinterp.interp_open_constr ist env sigma gc
let pf_intern_term env sigma {pattern = c; interpretation = ist; _} = glob_constr ist env sigma c

let interp_ssrterm ist env sigma t = interp_ssrterm ist t

let interp_term env sigma = function
  | {pattern = c; interpretation = Some ist; _} -> interp_open_constr ist env sigma c
  | _ -> errorstrm (str"interpreting a term with no ist")

let thin id sigma goal =
  let ids = Id.Set.singleton id in
  let evi = Evd.find_undefined sigma goal in
  let env = Evd.evar_filtered_env (Global.env ()) evi in
  let cl = Evd.evar_concl evi in
  let relevance = Evd.evar_relevance evi in
  let ans =
    (* Why can this get called with an unknown id? *)
    if not @@ Environ.mem_named id env then Some (sigma, Environ.named_context_val env, cl) else
    try Some (Evarutil.clear_hyps_in_evi env sigma (Environ.named_context_val env) cl ids)
    with Evarutil.ClearDependencyError _ -> None
  in
  match ans with
  | None -> sigma
  | Some (sigma, hyps, concl) ->
    let (sigma, evk) =
      Evarutil.new_pure_evar ~src:(Loc.tag Evar_kinds.GoalEvar) ~typeclass_candidate:false hyps sigma ~relevance concl
    in
    let sigma = Evd.remove_future_goal sigma evk in
    let sigma = Evd.transfer_name goal evk sigma in
    let proof = EConstr.mkEvar (evk, Evd.evar_identity_subst @@ Evd.find_undefined sigma evk) in
    Evd.define goal proof sigma

(*
let pr_ist { lfun= lfun } =
  prlist_with_sep spc
    (fun (id, Geninterp.Val.Dyn(ty,_)) ->
        pr_id id ++ str":" ++ Geninterp.Val.pr ty) (Id.Map.bindings lfun)
*)

let decode_pattern ?wit_ssrpatternarg env sigma0 red =
  pp(lazy(str"interpreting: " ++ pr_rpattern red));
  let xInT x y = X_In_T(x,y) and inXInT x y = In_X_In_T(x,y) in
  let inT x = In_T x and eInXInT e x t = E_In_X_In_T (e, (x, t)) in
  let eAsXInT e x t = E_As_X_In_T (e, (x, t)) in
  let mkG ?(k=NoFlag) x ist = {kind = k; pattern = (x,None); interpretation = ist } in
  let decode ({interpretation=ist; _} as t) ?reccall f g =
    try match DAst.get (pf_intern_term env sigma0 t) with
    | GCast(t, Some DEFAULTcast, c) when isGHole t && isGLambda c->
      let (x, c) = destGLambda c in
      f x {kind = NoFlag; pattern = (c,None); interpretation = ist}
    | GVar id
      when Option.has_some ist && let ist = Option.get ist in
           Id.Map.mem id ist.lfun &&
           not(Option.is_empty reccall) &&
           not(Option.is_empty wit_ssrpatternarg) ->
        let v = Id.Map.find id (Option.get ist).lfun in
        Option.get reccall
          (Value.cast (topwit (Option.get wit_ssrpatternarg)) v)
    | it -> g t with e when CErrors.noncritical e -> g t in
  let decodeG ist t f g = decode (mkG t ist) f g in
  let bad_enc id _ = CErrors.anomaly (str"bad encoding for pattern "++str id++str".") in
  let red = let rec decode_red = function
    | T {kind=k; pattern=(t,None); interpretation=ist} ->
      begin match DAst.get t with
      | GCast (c, Some DEFAULTcast, t)
        when isGHole c &&
          let (id, t) = destGLambda t in
          let id = Id.to_string id in let len = String.length id in
        (len > 8 && String.sub id 0 8 = "_ssrpat_") ->
        let (id, t) = destGLambda t in
        let id = Id.to_string id in let len = String.length id in
        (match String.sub id 8 (len - 8), DAst.get t with
        | "In", GApp( _, [t]) -> decodeG ist t xInT (fun x -> T x)
        | "In", GApp( _, [e; t]) ->
            decodeG ist t (eInXInT (mkG e ist)) (fun x -> xInT (id_of_Cterm (mkG e ist)) x)
        | "In", GApp( _, [e; t; e_in_t]) ->
            decodeG ist t (eInXInT (mkG e ist))
              (fun _ -> decodeG ist e_in_t xInT (fun _ -> assert false))
        | "As", GApp(_, [e; t]) ->
            decodeG ist t (eAsXInT (mkG e ist))
              (fun _ -> loc_error (Glob_ops.loc_of_glob_constr t) "Only patterns of the form X in T are allowed here")
        | _ -> bad_enc id ())
      | _ ->
        decode ~reccall:decode_red (mkG ~k t ist) xInT (fun x -> T x)
      end
    | T t -> decode ~reccall:decode_red t xInT (fun x -> T x)
    | In_T t -> decode t inXInT inT
    | X_In_T (e,t) ->  decode t (eInXInT e) (fun x -> xInT (id_of_Cterm e) x)
    | In_X_In_T (e,t) -> inXInT (id_of_Cterm e) t
    | E_In_X_In_T (e, (x, rp)) -> eInXInT e (id_of_Cterm x) rp
    | E_As_X_In_T (e, (x, rp)) -> eAsXInT e (id_of_Cterm x) rp in
    decode_red red in
  pp(lazy(str"decoded as: " ++ pr_pattern_w_ids red));
  red

let add_pattern_type env sigma0 red (ty,ist) =
  let ist_of x = x.interpretation in
  let mkG ?(k=NoFlag) x ist = {kind = k; pattern = (x,None); interpretation = ist } in
  let ty = {kind=NoFlag; pattern=ty; interpretation = Some ist} in
  let red =
  match red with
  | T t -> T (combineCG t ty (mkCCast ?loc:(loc_ofCG t)) mkRCast)
  | X_In_T (x, t) ->
      let gty = pf_intern_term env sigma0 ty in
      E_As_X_In_T (mkG (mkRCast mkRHole gty) (ist_of ty), (x, t))
  | E_In_X_In_T (e, (x, t)) ->
      let ty = mkG (pf_intern_term env sigma0 ty) (ist_of ty) in
      E_In_X_In_T (combineCG e ty (mkCCast ?loc:(loc_ofCG t)) mkRCast, (x, t))
  | E_As_X_In_T (e, (x, t)) ->
      let ty = mkG (pf_intern_term env sigma0 ty) (ist_of ty) in
      E_As_X_In_T (combineCG e ty (mkCCast ?loc:(loc_ofCG t)) mkRCast, (x, t))
  | red -> red in
  pp(lazy(str"typed as: " ++ pr_pattern_w_ids red));
  red

let cleanup_XinE env sigma0 (h_k, _) x rp sigma =
  let to_clean, update = (* handle rename if x is already used *)
    let ctx = Environ.named_context env in
    let len = Context.Named.length ctx in
    let name = ref None in
    try ignore(Context.Named.lookup x ctx); (name, fun k ->
        if !name = None then
          let EvarInfo evi = Evd.find sigma k in
          let nctx = Evd.evar_context evi in
          let nlen = Context.Named.length nctx in
          if nlen > len then begin
            name := Some (Context.Named.Declaration.get_id (List.nth nctx (nlen - len - 1)))
          end)
    with Not_found -> ref (Some x), fun _ -> () in
  let new_evars =
    let rec aux acc t = match EConstr.kind sigma t with
      | Evar (k,_) ->
        if k = h_k || List.mem k acc || Evd.mem sigma0 k then acc else
          (update k; k::acc)
      | _ -> EConstr.fold sigma aux acc t in
    aux [] rp in
  let sigma =
    List.fold_left (fun sigma e ->
        if Evd.is_defined sigma e then sigma else (* clear may be recursive *)
        if Option.is_empty !to_clean then sigma else
          let name = Option.get !to_clean in
          pp(lazy(pr_id name));
          thin name sigma e)
      sigma new_evars in
  sigma

let mk_in_pattern env sigma0 (x, rp) =
  let sigma = sigma0 in
  let ist = match rp.interpretation with
  | None -> CErrors.user_err (Pp.str "interpreting a term with no ist")
  | Some ist -> ist
  in
  let src = Loc.tag (BinderType (Name x)) in
  let sigma, (ty, s) = Evarutil.new_type_evar env sigma Evd.univ_flexible_alg in
  let na = Context.make_annot (Name x) (Retyping.relevance_of_sort s) in
  let nenv = EConstr.push_rel (Context.Rel.Declaration.LocalAssum (na, ty)) env in
  let sigma, rp0 = Tacinterp.interp_open_constr ist nenv sigma rp.pattern in
  let sigma, h = Evarutil.new_evar env sigma ~src ty in
  let h = EConstr.destEvar sigma h in
  let sigma = cleanup_XinE env sigma0 h x rp0 sigma in
  let rp = EConstr.Vars.subst1 (EConstr.mkEvar h) (Evarutil.nf_evar sigma rp0) in
  let in_pat = { in_hole = h; in_patt = rp; in_func = rp0 } in
  sigma, in_pat

let interp_pattern ?wit_ssrpatternarg env sigma0 red redty =
  pp(lazy(str"interpreting: " ++ pr_rpattern red));
  let red = decode_pattern ?wit_ssrpatternarg env sigma0 red in
  let red =
    match redty with
    | None -> red
    | Some ty -> add_pattern_type env sigma0 red ty in
  match red with
  | T t -> let sigma, t = interp_term env sigma0 t in { pat_sigma = sigma; pat_pat = T t }
  | In_T t -> let sigma, t = interp_term env sigma0 t in { pat_sigma = sigma; pat_pat = In_T t }
  | X_In_T p | In_X_In_T p | E_In_X_In_T (_, p) | E_As_X_In_T (_, p) ->
    let sigma, in_pat = mk_in_pattern env sigma0 p in
    let sigma, p = match red with
      | X_In_T _ -> sigma, X_In_T in_pat
      | In_X_In_T _ -> sigma, In_X_In_T in_pat
      | E_In_X_In_T (e, _) ->
        let sigma, e = interp_term env sigma e in
        sigma, E_In_X_In_T (e, in_pat)
      | E_As_X_In_T (e, _) ->
        let sigma, e = interp_term env sigma e in
        sigma, E_As_X_In_T (e, in_pat)
      | T _ | In_T _ -> assert false
    in
    { pat_sigma = sigma; pat_pat = p }

let interp_cpattern env sigma red redty = interp_pattern env sigma (T red) redty;;
let interp_rpattern ~wit_ssrpatternarg env sigma red = interp_pattern ~wit_ssrpatternarg env sigma red None;;

let id_of_pattern sigma p = match p.pat_pat with
  | T t -> (match EConstr.kind sigma t with Var id -> Some id | _ -> None)
  | _ -> None

(* The full occurrence set *)
let noindex = Some(false,[])

(* calls do_subst on every sub-term identified by (pattern,occ) *)
let eval_pattern ?raise_NoMatch env0 sigma0 concl0 pattern occ (do_subst : subst) =
  let rigid ev = Evd.mem sigma0 ev in
  let unify_HO env sigma t1 t2 =
    let flags = Evarconv.default_flags_of TransparentState.full in
    let flags = { flags with Evarsolve.allowed_evars = Evarsolve.AllowedEvars.from_pred (fun ev -> not (rigid ev)) } in
    unify_HO_gen ~flags env sigma t1 t2
  in
  let fs sigma x = Reductionops.nf_evar sigma x in
  let pop_evar sigma { in_hole = (e, args); in_patt = p; in_func = fp } =
    let EvarInfo e_def = Evd.find sigma e in
    let e_body = match Evd.evar_body e_def with Evar_defined c -> c
    | _ -> errorstrm (str "Matching the pattern " ++ pr_econstr_env env0 sigma0 p ++
          str " did not instantiate ?" ++ int (Evar.repr e) ++ spc () ++
          str "Does the variable bound by the \"in\" construct occur "++
          str "in the pattern?") in
    (* This code is very suspect because the returned value is the same as p up to
       evar expansion *)
    let fp = Reductionops.nf_evar sigma fp in
    let fp = EConstr.Vars.subst1 (EConstr.mkEvar (e, args)) fp in
    fp, e_body
  in
  let mk_upat_for ?hack ~rigid (sigma, t) =
    mk_tpattern ?hack ~rigid env0 t L2R (fs sigma t) (empty_tpatterns sigma)
  in
  (* The universe state is threaded through all the matches, starting from the
     one of the pattern, which extends the one of [sigma0]. *)
  match pattern with
  | None -> do_subst env0 (Evd.ustate sigma0) concl0 concl0 1
  | Some { pat_sigma = sigma; pat_pat = (T rp | In_T rp) } ->
    let rp = fs sigma rp in
    let ise = create_evar_defs sigma in
    let occ = match pattern with Some { pat_pat = T _ } -> occ | _ -> noindex in
    let rp = mk_upat_for ~rigid (ise, rp) in
    let find_T, end_T = mk_tpattern_matcher ?raise_NoMatch sigma0 occ rp in
    let concl, us = find_T env0 (Evd.ustate sigma) concl0 1 ~k:do_subst in
    let _ = end_T () in
    concl, us
  | Some { pat_sigma = sigma; pat_pat = (X_In_T p | In_X_In_T p) } ->
    let { in_hole = hole; in_patt = p } as p0 = p in
    let p = fs sigma p in
    let occ = match pattern with Some { pat_pat = X_In_T _ } -> occ | _ -> noindex in
    let hole = EConstr.mkEvar hole in
    let rp = mk_upat_for ~hack:true ~rigid (sigma, p) in
    let find_T, end_T = mk_tpattern_matcher sigma0 noindex rp in
    (* we start from sigma, so hole is considered a rigid head *)
    let holep = mk_upat_for ~rigid:(fun ev -> Evd.mem sigma ev) (sigma, hole) in
    let find_X, end_X = mk_tpattern_matcher ?raise_NoMatch sigma occ holep in
    let concl, us = find_T env0 (Evd.ustate sigma) concl0 1 ~k:(fun env us c _ h ->
      let sigma = create_evar_defs sigma in
      let sigma = Evd.set_ustate sigma us in
      let p_sigma = unify_HO env sigma c p in
      let p, e_body = pop_evar p_sigma p0 in
      let c, us = find_X env (Evd.ustate p_sigma) p h
        ~k:(fun env us _ -> do_subst env us e_body) in
      fs p_sigma c, us) in
    let _ = end_X () in let _ = end_T () in
    concl, us
  | Some { pat_sigma = sigma; pat_pat = E_In_X_In_T (e, p) } ->
    let { in_hole = hole; in_patt = p } as p0 = p in
    let p, e = fs sigma p, fs sigma e in
    let hole = EConstr.mkEvar hole in
    let rp = mk_upat_for ~hack:true ~rigid (sigma, p) in
    let find_T, end_T = mk_tpattern_matcher sigma0 noindex rp in
    let holep = mk_upat_for ~rigid:(fun ev -> Evd.mem sigma ev) (sigma, hole) in
    let find_X, end_X = mk_tpattern_matcher sigma noindex holep in
    let re = mk_upat_for ~rigid (sigma, e) in
    let find_E, end_E = mk_tpattern_matcher ?raise_NoMatch sigma0 occ re in
    let concl, us = find_T env0 (Evd.ustate sigma) concl0 1 ~k:(fun env us c _ h ->
      let sigma = create_evar_defs sigma in
      let sigma = Evd.set_ustate sigma us in
      let p_sigma = unify_HO env sigma c p in
      let p, e_body = pop_evar p_sigma p0 in
      let c, us = find_X env (Evd.ustate p_sigma) p h ~k:(fun env us c _ h ->
        find_E env us e_body h ~k:do_subst) in
      fs p_sigma c, us) in
    let _ = end_E () in
    let _ = end_X () in let _ = end_T () in
    concl, us
  | Some { pat_sigma = sigma; pat_pat = E_As_X_In_T (e, p) } ->
    let { in_hole = hole; in_patt = p; in_func = fp } as p0 = p in
    let p, e = fs sigma p, fs sigma e in
    let hole = EConstr.mkEvar hole in
    (* The pattern [T{X := e}] is obtained by substitution rather than by
       unifying the hole with [e]: the latter would unify the type of the hole
       with the one of [e], creating a type evar whose sort is a new universe
       that is never bounded from below, which could prevent minimizing the
       universes of the goal ([e] is unified with the instance of [X]
       below anyway). *)
    let rp = mk_upat_for ~hack:true ~rigid (sigma, fs sigma (EConstr.Vars.subst1 e fp)) in
    let find_TE, end_TE = mk_tpattern_matcher sigma0 noindex rp in
    let holep = mk_upat_for ~rigid:(fun ev -> Evd.mem sigma ev) (sigma, hole) in
    let find_X, end_X = mk_tpattern_matcher sigma occ holep in
    let concl, us = find_TE env0 (Evd.ustate sigma) concl0 1 ~k:(fun env us c _ h ->
      let sigma = create_evar_defs sigma in
      let sigma = Evd.set_ustate sigma us in
      let p_sigma = unify_HO env sigma c p in
      let p, e_body = pop_evar p_sigma p0 in
      let c, us = find_X env (Evd.ustate p_sigma) p h ~k:(fun env us c _ h ->
        let sigma = Evd.set_ustate sigma us in
        let e_sigma = unify_HO env sigma e_body e in
        let e_body = fs e_sigma e in
        do_subst env (Evd.ustate e_sigma) e_body e_body h) in
      fs p_sigma c, us) in
    let _ = end_X () in let _ = end_TE () in
    concl, us

let redex_of_pattern { pat_sigma = sigma; pat_pat = p } = match p with
| In_T _ | In_X_In_T _ -> None
| X_In_T { in_hole = e } -> Some (sigma, EConstr.mkEvar e)
| T e | E_As_X_In_T (e, _) | E_In_X_In_T (e, _) -> Some (sigma, e)

let redex_of_pattern_nf env p =
  let sigma, e = match redex_of_pattern p with
  | None -> CErrors.anomaly (str"pattern without redex.")
  | Some (sigma, e) -> sigma, e
  in
  Evarutil.nf_evar sigma e, Evd.ustate sigma

let fill_occ_pattern ?raise_NoMatch env sigma cl pat occ h =
  let do_make_rel, occ =
    if occ = Some(true,[]) then false, Some(false,[1]) else true, occ in
  let r = ref None in
  let find_R env us c _ h' =
    let () = do_once r (fun () -> c) in
    (if do_make_rel then EConstr.mkRel (h'+h-1) else c), us
  in
  let cl, us =
    eval_pattern ?raise_NoMatch env sigma cl (Some pat) occ find_R in
  let e = match !r with None -> fst(redex_of_pattern_nf env pat) | Some x -> x in
  (e, us), cl

let fill_rel_occ_pattern env sigma cl pat occ =
  let (e, us), cl =
    try fill_occ_pattern ~raise_NoMatch:true env sigma cl pat occ 1
    with NoMatch -> redex_of_pattern_nf env pat, cl
  in
  (* [us] extends the universe state of [pat], itself an extension of [sigma]'s *)
  let sigma = Evd.set_ustate sigma us in
  sigma, e, cl

(* clenup interface for external use *)
let mk_tpattern ?p_origin ?ok ?ext ~rigid env sigma_t dir c =
  mk_tpattern ?p_origin ?ok ?ext ~rigid env sigma_t dir c

let pf_fill_occ env concl occ sigma0 p (sigma, t) h =
 let rigid ev = Evd.mem sigma0 ev in
 let u = mk_tpattern ~rigid env t L2R p (empty_tpatterns (create_evar_defs sigma)) in
 let find_U, end_U = mk_tpattern_matcher ~raise_NoMatch:true sigma0 occ u in
 let concl, us = find_U env (Evd.ustate sigma) concl h ~k:(fun _ us _ _ n -> EConstr.mkRel n, us) in
 let rdx, _, (c, sigma, p) = end_U () in
 c, Evd.set_ustate sigma us, p, concl, rdx

let fill_occ_term env sigma0 cl occ (sigma, t) =
  try
    let changed, sigma', t', cl, _= pf_fill_occ env cl occ sigma0 t (sigma, t) 1 in
    if changed then CErrors.user_err Pp.(str "matching impacts evars")
    else cl, sigma', t'
  with NoMatch -> try
      let changed, sigma', t' =
        unif_end env sigma0 (create_evar_defs sigma) t (fun _ -> true) in
      if changed then raise NoMatch
      else cl, sigma', t'
    with e when CErrors.noncritical e ->
      errorstrm (str "partial term " ++ pr_econstr_pat env sigma t
                 ++ str " does not match any subterm of the goal")

let cpattern_of_id id =
  { kind= NoFlag
  ; pattern = DAst.make @@ GRef (GlobRef.VarRef  id, None), None
  ; interpretation =
      Some Tacinterp.({ lfun = Id.Map.empty;
                        poly = PolyFlags.default;
                        extra = Tacinterp.TacStore.empty })}

let is_wildcard ({pattern = (l, r); _} : cpattern) : bool = match DAst.get l, r with
  | _, Some { CAst.v = CHole _ } | GHole _, None -> true
  | _ -> false

(* "ssrpattern" *)

(** All the pattern types reuse the same dynamic toplevel tag *)
let wit_ssrpatternarg = wit_rpatternty

let interp_rpattern = interp_rpattern ~wit_ssrpatternarg

let ssrpatterntac arg =
  let open Proofview.Notations in
  Proofview.Goal.enter begin fun gl ->
  let sigma0 = Proofview.Goal.sigma gl in
  let concl0 = Proofview.Goal.concl gl in
  let env = Proofview.Goal.env gl in
  let pat = interp_rpattern env sigma0 arg in
  let (t, uc), concl_x =
    fill_occ_pattern env sigma0 concl0 pat noindex 1 in
  let sigma = Evd.set_ustate sigma0 uc in
  let sigma, tty = Typing.type_of env sigma t in
  let concl = EConstr.mkLetIn (make_annot (Name (Id.of_string "selected")) EConstr.ERelevance.relevant, t, tty, concl_x) in
  let sigma, _ = Typing.type_of env sigma concl in
  Proofview.Unsafe.tclEVARS sigma <*>
  convert_concl ~cast:false ~check:true concl DEFAULTcast
  end

(* Register "ssrpattern" tactic *)
let () =
  let mltac _ ist =
    let arg =
      let v = Id.Map.find (Names.Id.of_string "pattern") ist.lfun in
      Value.cast (topwit wit_ssrpatternarg) v in
    ssrpatterntac arg in
  let name = { mltac_plugin = "rocq-runtime.plugins.ssrmatching"; mltac_tactic = "ssrpattern"; } in
  let () = Tacenv.register_ml_tactic name [|mltac|] in
  let tac =
    CAst.make (TacFun ([Name (Id.of_string "pattern")],
      CAst.make (TacML ({ mltac_name = name; mltac_index = 0 }, [])))) in
  let obj () =
    Tacenv.register_ltac true false (Id.of_string "ssrpattern") tac in
  Mltop.(declare_cache_obj_full (interp_only_obj obj) "rocq-runtime.plugins.ssrmatching")

let ssrinstancesof arg =
  Proofview.Goal.enter begin fun gl ->
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  let concl = Proofview.Goal.concl gl in
  let concl = Reductionops.nf_evar sigma concl in
  let { pat_sigma = sigma0; pat_pat = cpat } = interp_cpattern env sigma arg None in
  let pat = match cpat with T x -> x | _ -> errorstrm (str"Not supported") in
  let rigid ev = Evd.mem sigma ev in
  let tpat = mk_tpattern ~rigid env pat L2R pat (empty_tpatterns sigma0) in
  let find = find_all_instances sigma tpat in
  let print env us p c _ = ppnl (hov 1 (str"instance:" ++ spc() ++ pr_econstr_env env (Proofview.Goal.sigma gl) p ++ spc()
                                     ++ str "matches:" ++ spc() ++ pr_econstr_env env (Proofview.Goal.sigma gl) c)); c, us in
  let () = ppnl (str"BEGIN INSTANCES") in
  let (), _ = find env (Evd.ustate sigma0) concl 1 ~k:print in
  let () = ppnl (str"END INSTANCES") in
  Tacticals.tclIDTAC
  end

module Internal =
struct
  let wit_rpatternty = wit_rpatternty
  let glob_rpattern = glob_rpattern
  let subst_rpattern = subst_rpattern
  let interp_rpattern = interp_rpattern0
  let pr_rpattern = pr_rpattern
  let mk_rpattern x = x
  let mk_lterm = mk_lterm
  let mk_term = mk_term
  let glob_cpattern = glob_cpattern
  let subst_ssrterm = subst_ssrterm
  let interp_ssrterm = interp_ssrterm
  let pr_ssrterm = pr_term
end

(* vim: set filetype=ocaml foldmethod=marker: *)
