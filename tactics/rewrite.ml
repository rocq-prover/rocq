(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Pp
open CErrors
open Util
open Names
open Constr
open Context
open EConstr
open Vars
open Tacticals
open Tactics
open Pretype_errors
open Evd
open Tactypes
open Locus
open Locusops
open Elimschemes
open Environ
open Termops
open EConstr
open Proofview.Notations
open Context.Named.Declaration

module TC = Typeclasses

let { Goptions.get = do_rewrite_output_constraints } =
  Goptions.declare_bool_option_and_ref ~key:["Rewrite"; "Output"; "Constraints"] ~value:false ()

(** Typeclass-based generalized rewriting. *)

(** Constants used by the tactic. *)

let bind_global_ref lib s =  fun () -> Rocqlib.lib_ref (lib ^ "." ^ s)

type evars = evar_map * Evar.Set.t (* goal evars, constraint evars *)

let bind_global lib s env (evd,cstrs) =
  let gr = Rocqlib.lib_ref (lib ^ "." ^ s) in
  let (evd, c) = Evd.fresh_global env evd gr in
  (evd, cstrs), c

(** Utility for dealing with polymorphic applications *)

(** Global constants. *)

let rocq_eq_ref  () = Rocqlib.lib_ref    "core.eq.type"
let rocq_eq      = bind_global "core.eq" "type"
let rocq_f_equal = bind_global "core.eq" "congr"
let rocq_all     = bind_global "core" "all"
let impl        = bind_global "core" "impl"

let default_relation = bind_global "rewrite" "DefaultRelation"

(** Bookkeeping which evars are constraints so that we can
    remove them at the end of the tactic. *)

let goalevars evars = fst evars
let cstrevars evars = snd evars

let new_cstr_evar (evd,cstrs) ext t =
  (* We handle the typeclass resolution of constraints ourselves *)
  let sign = Evarutil.ext_named_context_val ext in
  let t = Evarutil.csubst_subst evd (Evarutil.ext_csubst ext) t in
  let (evd', ev) = Evarutil.new_pure_evar sign evd ~relevance:ERelevance.relevant ~typeclass_candidate:false t in
  let inst = Evarutil.default_ext_instance ext in
  (evd', Evar.Set.add ev cstrs), mkEvar (ev, inst)

(** Building or looking up instances. *)

let extends_undefined evars evars' =
  let f ev evi found = found || not (Evd.mem evars ev)
  in fold_undefined f evars' false

let app_poly_check env evars f args =
  let (evars, cstrs), fc = f env evars in
  let evars, t = Typing.checked_appvect env evars fc args in
  (evars, cstrs), t

let checked_app env (evars, cstrs) f args =
  let evars, t = Typing.checked_appvect env evars f args in
  (evars, cstrs), t

let app_poly_nocheck env evars f args =
  let evars, fc = f env evars in
    evars, mkApp (fc, args)

let app_poly_sort b =
  if b then app_poly_nocheck
  else app_poly_check

let find_class_proof proof_type proof_method env evars carrier relation =
  try
    let evars, goal = app_poly_check env evars proof_type [| carrier ; relation |] in
    let evars', c = Class_tactics.resolve_one_typeclass env (goalevars evars) goal in
      if extends_undefined (goalevars evars) evars' then raise Not_found
      else app_poly_check env (evars',cstrevars evars) proof_method [| carrier; relation; c |]
  with e when CErrors.noncritical e -> raise Not_found

let eq_pb (ty, env, x, y as pb) (ty', env', x', y' as pb') =
  let equal x y = Constr.equal (EConstr.Unsafe.to_constr x) (EConstr.Unsafe.to_constr y) in
  pb == pb' || (ty == ty' && equal x x' && equal y y')

let problem_inclusion x y =
  List.for_all (fun pb -> List.exists (fun pb' -> eq_pb pb pb') y) x

let evd_convertible env evd x y =
  try
    (* Unfortunately, the_conv_x might say they are unifiable even if some
        unsolvable constraints remain, so we check that this unification
        does not introduce any new problem. *)
    let _, pbs = Evd.extract_all_conv_pbs evd in
    let evd' = Evarconv.unify_delay env evd x y in
    let _, pbs' = Evd.extract_all_conv_pbs evd' in
    if evd' == evd || problem_inclusion pbs' pbs then Some evd'
    else None
  with e when CErrors.noncritical e -> None

(** Typing invariants of proofs.

    A proof [p] is evaluated by [eval_proof] in an environment Γ into a term
    written ⟦p⟧ below. We write 𝓡(A) for a relation type over A, that is
    either [A -> A -> Prop] or [A -> A -> Type]. When a constraint evar
    ([subrelation], [ProperProxy], [Transitive] or [Proper]) is involved, it
    is the one selected by the [sort] argument of [eval_proof], i.e.
    [rewrite.prop] or [rewrite.type]. Universe levels are left implicit, and
    all the judgements below hold up to conversion and cumulativity.

    The judgements listed for a constructor are of three kinds.

    - Preconditions: the well-typedness of the term fields, i.e. that they
      have some type in Γ (in Γ, _ : car for [body] in [PrfCongr]), and that
      [dom] is a type of the relevance of [name] in [PrfLam] and [PrfLet],
      that [value] has type [dom] in [PrfLet], as well as the
      conversion rfrom ≡ rto in [PrfRefl]. They are assumed by [eval_proof]
      and must be established where the proof is built.
    - Checked judgements: that the term fields have the stated types, and
      the types of the subproofs. They are checked by [eval_proof] through
      [Typing.checked_appvect] when it builds the node, so that if the
      preconditions hold then Γ ⊢ ⟦p⟧ : T, where T is the type stated for
      the constructor. The types of the leaves [PrfLemma], [PrfRel1] and
      [PrfExtern] are checked by the node that consumes them, or against the
      goal in [cl_rewrite_clause_newtac] for the root.
    - Judgements marked (evar): they only concern terms used to build the
      type of a constraint evar. Such terms do not occur syntactically in
      ⟦p⟧, but the solution of the evar found by typeclass resolution may
      contain subterms of its type obtained by unification, so they must
      hold as well. Judgements marked (unused) describe fields that do not
      occur in ⟦p⟧ at all. *)

(** Arguments of a morphism application, relative to an argument type A and
    an argument relation R of the morphism signature (see [PrfApp]). *)
type 'self app_proof =
| AppPrfProper of { car : etypes; rel : econstr; trm : econstr }
(** Stands for the arguments [trm trm ?p] where [?p : ProperProxy car rel trm],
    i.e. [?p : rel trm trm].

    (evar) Γ ⊢ car : Type      car ≡ A
    (evar) Γ ⊢ rel : 𝓡(car)    rel ≡ R
           Γ ⊢ trm : car *)
| AppPrfNode of { prf : 'self; rfrom : econstr; rto : econstr }
(** Stands for the arguments [rfrom rto ⟦prf⟧].

    Γ ⊢ rfrom : A
    Γ ⊢ rto : A
    Γ ⊢ ⟦prf⟧ : R rfrom rto *)
| AppPrfArg of { arg : econstr }
(** Stands for the argument [arg], where A is the domain of a dependent
    argument of the morphism (a [forall_relation] in the signature).

    Γ ⊢ arg : A *)

type proof =
| PrfLemma of econstr
(** [PrfLemma pf] is the instantiated rewriting lemma.

    Γ ⊢ pf : R c₁ c₂
    ─────────────────────
    ⟦p⟧ = pf
    T   = R c₁ c₂ *)
| PrfRefl of { car : etypes; rel : econstr; cast : cast_kind; rfrom : econstr; rto : econstr }
(** Reflexivity of Leibniz equality, cast with kind [cast].

    Γ ⊢ car : Type
    rel = @eq car
    Γ ⊢ rfrom : car
    Γ ⊢ rto : car
    rfrom ≡ rto                (precondition)
    ─────────────────────────────────────────
    ⟦p⟧ = (@eq_refl car rfrom : rel rfrom rto)
    T   = rel rfrom rto *)
| PrfSym of { car : etypes; rel : econstr; rfrom: econstr; rto: econstr; prf : proof; sym : econstr }
(** Symmetry. The fields [car] and [rel] do not occur in ⟦p⟧, they only
    describe the type of [sym]. The sort of [rel] is the one of the [Symmetric]
    instance, which may differ from the one selected by [sort].

    (unused) Γ ⊢ car : Type
    (unused) Γ ⊢ rel : 𝓡(car)
             Γ ⊢ sym : forall x y : car, rel x y -> rel y x
             Γ ⊢ rfrom : car
             Γ ⊢ rto : car
             Γ ⊢ ⟦prf⟧ : rel rfrom rto
    ─────────────────────────────────────────
    ⟦p⟧ = sym rfrom rto ⟦prf⟧
    T   = rel rto rfrom *)
| PrfSub of { car : etypes; rel : econstr; rel' : econstr; rfrom : econstr; rto : econstr; prf : proof }
(** Subrelation, with [?s : subrelation car rel rel'].

    (evar) Γ ⊢ car : Type
    (evar) Γ ⊢ rel : 𝓡(car)
    (evar) Γ ⊢ rel' : 𝓡(car)
           Γ ⊢ rfrom : car
           Γ ⊢ rto : car
           Γ ⊢ ⟦prf⟧ : rel rfrom rto
    ─────────────────────────────────────────
    ⟦p⟧ = ?s rfrom rto ⟦prf⟧
    T   = rel' rfrom rto *)
| PrfProperProxy of { car : etypes; rel : econstr; trm : econstr }
(** Reflexivity, with [?p : ProperProxy car rel trm].

    (evar) Γ ⊢ car : Type
    (evar) Γ ⊢ rel : 𝓡(car)
    (evar) Γ ⊢ trm : car
    ─────────────────────────────────────────
    ⟦p⟧ = ?p
    T   = rel trm trm *)
| PrfApp of { cl_args : econstr array; app : proof app_proof list }
(** Morphism application, with [cl_args = [| A; S; m |]],
    [app = [a₁; ...; aₙ]] and [?m : Proper A S m]. Each [aᵢ] satisfies the
    [app_proof] invariant for the i-th argument type Aᵢ and relation Rᵢ of S.
    The arrow is a [forall_relation] for the [AppPrfArg] arguments, in which
    case Rᵢ and the subsequent types depend on the previous [AppPrfArg]
    arguments. We write xᵢ, yᵢ for [trm], [trm] when [aᵢ] is an
    [AppPrfProper], [rfrom], [rto] when it is an [AppPrfNode] and [arg],
    [arg] when it is an [AppPrfArg].

    (evar) Γ ⊢ A : Type
    (evar) Γ ⊢ S : 𝓡(A)        S ≡ R₁ ==> ... ==> Rₙ ==> R
    (evar) Γ ⊢ m : A
    ─────────────────────────────────────────
    ⟦p⟧ = ?m ⟦a₁⟧ ... ⟦aₙ⟧
    T   = R (m x₁ ... xₙ) (m y₁ ... yₙ) *)
| PrfCongr of { car : etypes; rfrom : econstr; rto : econstr; prf : proof; body : econstr; typ : econstr }
(** Congruence of Leibniz equality.

    Γ ⊢ car : Type
    Γ ⊢ typ : Type
    Γ, _ : car ⊢ body : lift 1 typ
    Γ ⊢ rfrom : car
    Γ ⊢ rto : car
    Γ ⊢ ⟦prf⟧ : @eq car rfrom rto
    ─────────────────────────────────────────
    ⟦p⟧ = f_equal car typ (fun _ : car => body) rfrom rto ⟦prf⟧
    T   = @eq typ body{rfrom} body{rto} *)
| PrfFun of { prf : proof; args : econstr array }
(** Application of a pointwise proof, with [args = [| t₁; ...; tₙ |]]. The
    relation R is built from [pointwise_relation] and [forall_relation] on
    the type [forall (x₁ : B₁) ... (xₙ : Bₙ), B], so that it unfolds to a
    product over the arguments.

    Γ ⊢ f : forall (x₁ : B₁) ... (xₙ : Bₙ), B
    Γ ⊢ g : forall (x₁ : B₁) ... (xₙ : Bₙ), B
    Γ ⊢ ⟦prf⟧ : R f g
    R f g ≡ forall (x₁ : B₁) ... (xₙ : Bₙ), R' (f x₁ ... xₙ) (g x₁ ... xₙ)
    Γ ⊢ tᵢ : Bᵢ{t₁ ... tᵢ₋₁}
    ─────────────────────────────────────────
    ⟦p⟧ = ⟦prf⟧ t₁ ... tₙ
    T   = R'{t₁ ... tₙ} (f t₁ ... tₙ) (g t₁ ... tₙ) *)
| PrfLam of { name : Name.t binder_annot; dom : econstr; prf : proof }
(** Abstraction, where the relevance of [name] is the one of s. The type T
    is the pointwise lifting of R to [fun name : dom => b] and
    [fun name : dom => b'].

    Γ ⊢ dom : s
    Γ, name : dom ⊢ ⟦prf⟧ : R b b'
    ─────────────────────────────────────────
    ⟦p⟧ = fun name : dom => ⟦prf⟧
    T   = forall name : dom, R b b' *)
| PrfLet of { name : Name.t binder_annot; value : econstr; dom : econstr; prf : proof }
(** Local definition, where the relevance of [name] is the one of s. The
    type T is the relation R, under the same local definition, relating
    [let name := value : dom in b] and [let name := value : dom in b'].

    Γ ⊢ dom : s
    Γ ⊢ value : dom
    Γ, name := value : dom ⊢ ⟦prf⟧ : R b b'
    ─────────────────────────────────────────
    ⟦p⟧ = let name := value : dom in ⟦prf⟧
    T   = let name := value : dom in R b b' *)
| PrfTrans of { car : etypes; rel : econstr; lft : econstr; mid : econstr; rgt : econstr; fst : proof; snd : proof }
(** Transitivity, with [?t : Transitive car rel].

    (evar) Γ ⊢ car : Type
    (evar) Γ ⊢ rel : 𝓡(car)
           Γ ⊢ lft : car
           Γ ⊢ mid : car
           Γ ⊢ rgt : car
           Γ ⊢ ⟦fst⟧ : rel lft mid
           Γ ⊢ ⟦snd⟧ : rel mid rgt
    ─────────────────────────────────────────
    ⟦p⟧ = ?t lft mid rgt ⟦fst⟧ ⟦snd⟧
    T   = rel lft rgt *)
| PrfRel1
(** The rewriting lemma abstracted by [general_s_rewrite].

    Γ = Γ', lemma : U          U ≡ R c₁ c₂
    ─────────────────────────────────────────
    ⟦p⟧ = Rel 1
    T   = lift 1 U *)
| PrfExtern of econstr
(** A proof produced by a tactic, where [rel], [lhs] and [rhs] are the
    relation, source and target of the rewriting result it comes from.

    Γ ⊢ c : rel lhs rhs
    ─────────────────────────────────────────
    ⟦p⟧ = c
    T   = rel lhs rhs *)

type hypinfo = {
  prf : proof;
  car : constr;
  rel : constr;
  sort : bool; (* true = Prop; false = Type *)
  c1 : constr;
  c2 : constr;
  holes : EClause.hole list;
}

let error_no_relation () = user_err Pp.(str "Cannot find a relation to rewrite.")

let rec decompose_app_rel env evd t =
  (* Head normalize for compatibility with the old meta mechanism *)
  let t = Reductionops.whd_betaiota env evd t in
  match EConstr.kind evd t with
  | App (f, [||]) -> assert false
  | App (f, [|arg|]) ->
    (* This treats the special case `g (R x y)`, turning it into
        the relation `(fun x y => g (R x y))`. Useful when g is negation in particular. *)
    let (f', argl, argr) = decompose_app_rel env evd arg in
    let ty = Retyping.get_type_of env evd argl in
    let ty' = Retyping.get_type_of env evd argr in
    let r = Retyping.relevance_of_type env evd ty in
    let r' = Retyping.relevance_of_type env evd ty' in
    let f'' = mkLambda (make_annot (Name Namegen.default_dependent_ident) r, ty,
      mkLambda (make_annot (Name (Id.of_string "y")) r', lift 1 ty',
        mkApp (lift 2 f, [| mkApp (lift 2 f', [| mkRel 2; mkRel 1 |]) |])))
    in (f'', argl, argr)
  | App (f, args) ->
    let len = Array.length args in
    let fargs = Array.sub args 0 (Array.length args - 2) in
    let rel = mkApp (f, fargs) in
    rel, args.(len - 2), args.(len - 1)
  | _ -> error_no_relation ()

let decompose_app_rel env evd t =
  let (rel, t1, t2) = decompose_app_rel env evd t in
  let ty = try Retyping.get_type_of ~lax:true env evd rel with Retyping.RetypeError _ -> error_no_relation () in
  if not (Reductionops.is_arity env evd ty) then None else
  match Reductionops.splay_arity env evd ty with
  | [_, ty2; _, ty1], concl ->
    if noccurn evd 1 ty2 then
      Some (rel, ty1, subst1 mkProp ty2, concl, t1, t2)
    else None
  | _ -> assert false

let decompose_app_rel_error env evd t =
  match decompose_app_rel env evd t with
  | Some e -> e
  | None -> error_no_relation ()

let decompose_applied_relation env ext sigma (c,l) =
  let open Context.Rel.Declaration in
  let ctype = Retyping.get_type_of env sigma c in
  let find_rel ty =
    let sigma, cl = EClause.make_evar_clause env sigma ~ext ty in
    let sigma = EClause.solve_evar_clause env sigma true cl l in
    let { EClause.cl_holes = holes; EClause.cl_concl = t } = cl in
    match decompose_app_rel env sigma t with
    | None -> None
    | Some (equiv, ty1, ty2, concl, c1, c2) ->
      match evd_convertible env sigma ty1 ty2 with
      | None -> None
      | Some sigma ->
        let args = Array.map_of_list (fun h -> h.EClause.hole_evar) holes in
        let prf = PrfLemma (mkApp (c, args)) in
        Some (sigma, { prf;
                  car=ty1; rel = equiv; sort = Sorts.is_prop (ESorts.kind sigma concl);
                  c1=c1; c2=c2; holes })
  in
    match find_rel ctype with
    | Some c -> c
    | None ->
      let ctx,t' = Reductionops.whd_decompose_prod env sigma ctype in (* Search for underlying eq *)
      let t' = it_mkProd_or_LetIn t' (List.map (fun (n,t) -> LocalAssum (n, t)) ctx) in
      match find_rel t' with
      | Some c -> c
      | None -> user_err Pp.(str "Cannot find a homogeneous relation to rewrite.")

(** Utility functions *)

module GlobalBindings (M : sig
  val prefix : string
  val app_poly : env -> evars -> (env -> evars -> evars * constr) -> constr array -> evars * constr
  val arrow : env -> evars -> evars * constr
end) = struct
  open M
  open Context.Rel.Declaration

  let bind_rewrite s = bind_global prefix s
  let bind_rewrite_ref s = bind_global_ref prefix s

  let relation : env -> evars -> evars * constr =
    bind_rewrite "relation"

  let reflexive_type = bind_rewrite "Reflexive"
  let reflexive_proof = bind_rewrite "reflexivity"

  let symmetric_type = bind_rewrite "Symmetric"
  let symmetric_proof = bind_rewrite "symmetry"

  let transitive_type = bind_rewrite "Transitive"
  let transitive_proof = bind_rewrite "transitivity"

  let forall_relation = bind_rewrite "forall_relation"
  let pointwise_relation = bind_rewrite "pointwise_relation"

  let forall_relation_ref = bind_global_ref prefix "forall_relation"
  let pointwise_relation_ref = bind_global_ref prefix "pointwise_relation"

  let respectful = bind_rewrite "respectful"

  let rocq_forall = bind_rewrite "forall_def"

  let subrelation = bind_rewrite "subrelation"
  let do_subrelation = bind_rewrite "do_subrelation"
  let apply_subrelation = bind_rewrite "apply_subrelation"

  let rewrite_relation_class = bind_rewrite "RewriteRelation"

  let proper_class () =
    let r = bind_rewrite_ref "Proper" () in
    Option.get (TC.class_info (Global.env ()) r)

  let proper_proxy_class () =
    let r = bind_rewrite_ref "ProperProxy" () in
    Option.get (TC.class_info (Global.env ()) r)

  let proper_proj () = bind_rewrite_ref "proper_prf" ()

  let proper_type env (sigma,cstrs) =
    let l = (proper_class ()).TC.cl_impl in
    let (sigma, c) = Evd.fresh_global env sigma l in
    (sigma, cstrs), c

  let proper_proxy_type env (sigma,cstrs) =
    let l = (proper_proxy_class ()).TC.cl_impl in
    let (sigma, c) = Evd.fresh_global env sigma l in
    (sigma, cstrs), c

  let proper_proof env ext evars carrier relation x =
    let evars, goal = app_poly env evars proper_proxy_type [| carrier ; relation; x |] in
      new_cstr_evar evars ext goal

  let get_reflexive_proof env = find_class_proof reflexive_type reflexive_proof env
  let get_symmetric_proof env = find_class_proof symmetric_type symmetric_proof env
  let get_transitive_proof env = find_class_proof transitive_type transitive_proof env

  let mk_relation env evars ty =
    let evars', ty = Evarsolve.refresh_universes ~onlyalg:true ~status:(Evd.UnivFlexible false)
    (Some false) env (fst evars) ty in
    app_poly env (evars', snd evars) relation [| ty |]

  (** Build an inferred signature from constraints on the arguments and expected output
      relation *)

  let build_signature evars env ext m (cstrs : (types * types option) option list)
      (finalcstr : (types * types option) option) =
    let mk_relty evars newenv newext ty obj =
      match obj with
      | None | Some (_, None) ->
        let evars, relty = mk_relation newenv evars ty in
        if closed0 (goalevars evars) ty then
          let env' = Environ.reset_with_named_context (Environ.named_context_val env) env in
          let closed_ext = Evarutil.ext_named_context_of_env env' (goalevars evars) in
          new_cstr_evar evars closed_ext relty
        else new_cstr_evar evars newext relty
      | Some (x, Some rel) -> evars, rel
    in
    let rec aux env ext evars ty l =
      let t = Reductionops.whd_all env (goalevars evars) ty in
        match EConstr.kind (goalevars evars) t, l with
        | Prod (na, ty, b), obj :: cstrs ->
          let b = Reductionops.nf_betaiota env (goalevars evars) b in
          if noccurn (goalevars evars) 1 b (* non-dependent product *) then
            let ty = Reductionops.nf_betaiota env (goalevars evars) ty in
            let (evars, b', arg, cstrs) = aux env ext evars (subst1 mkProp b) cstrs in
            let evars, relty = mk_relty evars env ext ty obj in
            let evars', b' = Evarsolve.refresh_universes ~onlyalg:true ~status:(Evd.UnivFlexible false)
              (Some false) env (fst evars) b' in
            let evars, newarg = app_poly_check env (evars', snd evars) respectful [| ty ; b' ; relty ; arg |] in
              evars, mkProd(na, ty, b), newarg, (ty, Some relty) :: cstrs
          else if not (Option.is_empty obj) then
            user_err Pp.(str "Cannot rewrite inside dependent arguments of a function.")
          else
            let ext = Evarutil.push_rel_decl_to_named_context env (goalevars evars) (LocalAssum (na, ty)) ext in
            let (evars, b, arg, cstrs) =
              aux (push_rel (LocalAssum (na, ty)) env) ext evars b cstrs
            in
            let ty = Reductionops.nf_betaiota env (goalevars evars) ty in
            let pred = mkLambda (na, ty, b) in
            let liftarg = mkLambda (na, ty, arg) in
            let evars, arg' = app_poly_check env evars forall_relation [| ty ; pred ; liftarg |] in
            evars, mkProd(na, ty, b), arg', (ty, None) :: cstrs
        | _, obj :: _ -> anomaly ~label:"build_signature" (Pp.str "not enough products.")
        | _, [] ->
          (match finalcstr with
          | None | Some (_, None) ->
            let t = Reductionops.nf_betaiota env (fst evars) ty in
            let evars, rel = mk_relty evars env ext t None in
              evars, t, rel, [t, Some rel]
          | Some (t, Some rel) -> evars, t, rel, [t, Some rel])
    in aux env ext evars m cstrs

  (** Folding/unfolding of the tactic constants. *)

  let unfold_impl n sigma t =
    match EConstr.kind sigma t with
    | App (arrow, [| a; b |])(*  when eq_constr arrow (Lazy.force impl) *) ->
      mkProd (make_annot n ERelevance.relevant, a, lift 1 b)
    | _ -> assert false

  let unfold_all na sigma t =
    match EConstr.kind sigma t with
    | App (id, [| a; b |]) (* when eq_constr id (Lazy.force rocq_all) *) ->
      (match EConstr.kind sigma b with
      | Lambda (n, ty, b) -> mkProd (n, ty, b)
      | _ -> mkProd (na, a, mkApp (lift 1 b, [| mkRel 1 |])))
    | _ -> assert false

  let unfold_forall na sigma t =
    match EConstr.kind sigma t with
    | App (id, [| a; b |]) (* when eq_constr id (Lazy.force rocq_all) *) ->
      (match EConstr.kind sigma b with
      | Lambda (n, ty, b) -> mkProd (n, ty, b)
      | _ -> mkProd (na, a, mkApp (lift 1 b, [| mkRel 1 |])))
    | _ -> assert false

  let arrow_morphism env evd n ta tb a b =
    let ap = is_Prop (goalevars evd) ta and bp = is_Prop (goalevars evd) tb in
      if ap && bp then app_poly_check env evd impl [| a; b |], unfold_impl n
      else if ap then (* Domain in Prop, CoDomain in Type *)
        (app_poly_check env evd arrow [| a; b |]), unfold_impl n
        (* (evd, mkProd (Anonymous, a, b)), (fun x -> x) *)
      else if bp then (* Dummy forall *)
        let na = make_annot n ERelevance.relevant in
        (app_poly_check env evd rocq_all [| a; mkLambda (na, a, lift 1 b) |]), unfold_forall na
      else (* None in Prop, use arrow *)
        (app_poly_check env evd arrow [| a; b |]), unfold_impl n

  let rec decomp_pointwise env sigma n c =
    if Int.equal n 0 then Some c
    else
      match EConstr.kind sigma c with
      | App (f, [| a; b; relb |]) when isRefX env sigma (pointwise_relation_ref ()) f ->
        decomp_pointwise env sigma (pred n) relb
      | App (f, [| a; b; arelb |]) when isRefX env sigma (forall_relation_ref ()) f ->
        decomp_pointwise env sigma (pred n) (Reductionops.beta_applist sigma (arelb, [mkRel 1]))
      | _ ->
        (* cf #11347: when rewriting a commutative cut, we
           decomp_pointwise on "c := eq (Prop -> Prop)"
           Maybe if funext is available it's possible to do something? *)
        None

  let rec apply_pointwise env sigma rel = function
    | arg :: args ->
      (match EConstr.kind sigma rel with
      | App (f, [| a; b; relb |]) when isRefX env sigma (pointwise_relation_ref ()) f ->
        apply_pointwise env sigma relb args
      | App (f, [| a; b; arelb |]) when isRefX env sigma (forall_relation_ref ()) f ->
        apply_pointwise env sigma (Reductionops.beta_applist sigma (arelb, [arg])) args
      | _ -> invalid_arg "apply_pointwise")
    | [] -> rel

  let refresh_univs env evars ty =
    let evars', ty = Evarsolve.refresh_universes ~onlyalg:true ~status:(Evd.UnivFlexible false)
      (Some false) env (fst evars) ty in
    (evars', snd evars), ty

  let pointwise_or_dep_relation env evars n t car rel =
    let evars, car = refresh_univs env evars car in
    if noccurn (goalevars evars) 1 car && noccurn (goalevars evars) 1 rel then
      app_poly env evars pointwise_relation [| t; lift (-1) car; lift (-1) rel |]
    else
      app_poly env evars forall_relation
        [| t; mkLambda (make_annot n ERelevance.relevant, t, car);
           mkLambda (make_annot n ERelevance.relevant, t, rel) |]

  let rec lift_prod_cstr env ext evars prod n =
    if Int.equal n 0 then
      let evars, rel = mk_relation env evars prod in
      new_cstr_evar evars ext rel
    else
      let sigma = goalevars evars in
      match EConstr.kind sigma (Reductionops.whd_all env sigma prod) with
      | Prod (na, ty, b) ->
        if noccurn sigma 1 b then
          let b' = lift (-1) b in
          let evars, rb = lift_prod_cstr env ext evars b' (pred n) in
          app_poly env evars pointwise_relation [| ty; b'; rb |]
        else
          let ext = Evarutil.push_rel_decl_to_named_context env sigma (LocalAssum (na, ty)) ext in
          let evars, rb = lift_prod_cstr (push_rel (LocalAssum (na, ty)) env) ext evars b (pred n) in
          app_poly env evars forall_relation [| ty; mkLambda (na, ty, b); mkLambda (na, ty, rb) |]
      | _ -> raise Not_found

  let lift_cstr env evars (args : constr list) c ty =
    let rec has_prods env prod n =
      Int.equal n 0 ||
      match EConstr.kind (goalevars evars) (Reductionops.whd_all env (goalevars evars) prod) with
      | Prod (na, ty, b) -> has_prods (push_rel (LocalAssum (na, ty)) env) b (pred n)
      | _ -> false
    in
    let rec find env c ty = function
      | [] -> None
      | arg :: args ->
        let n = succ (List.length args) in
        if has_prods env ty n then
          Some (c, ty, arg :: args)
        else
          let sigma = goalevars evars in
          let ty = Reductionops.whd_all env sigma ty in
          find env (mkApp (c, [| arg |])) (prod_applist sigma ty [arg]) args
    in find env c ty args

  let unlift_cstr env sigma = function
    | None -> None
    | Some codom -> decomp_pointwise env (goalevars sigma) 1 codom

  (** Looking up declared rewrite relations (instances of [RewriteRelation]) *)
  let is_applied_rewrite_relation env sigma rels t =
    match EConstr.kind sigma t with
    | App (c, args) when Array.length args >= 2 ->
      let head = if isApp sigma c then fst (destApp sigma c) else c in
        if isRefX env sigma (rocq_eq_ref ()) head then None
        else
          (try
            let env' = push_rel_context rels env in
            match decompose_app_rel env' sigma t with
            | None -> None
            | Some (equiv, ty1, ty2, concl, c1, c2) ->
              let (evars, evset), inst =
                app_poly env' (sigma,Evar.Set.empty)
                  rewrite_relation_class [| ty1; equiv |] in
              let sigma, _ = Class_tactics.resolve_one_typeclass env' evars inst in
              (* We check that the relation is homogeneous *after* launching resolution,
                 as this convertibility test might be expensive in general (e.g. this
                 slows down mathcomp-odd-order). *)
              match evd_convertible env sigma ty1 ty2 with
              | None -> None
              | Some sigma -> Some (it_mkProd_or_LetIn t rels)
           with e when CErrors.noncritical e -> None)
  | _ -> None

end

module PropGlobal = struct
  module Consts =
  struct
    let prefix = "rewrite.prop"
    let app_poly = app_poly_nocheck
    let arrow = bind_global "core" "arrow"
    let rocq_inverse = bind_global "core" "flip"
  end

  module G = GlobalBindings(Consts)

  include G
  include Consts
  let inverse env evd car rel =
    app_poly_check env evd rocq_inverse [| car ; car; mkProp; rel |]

end

module TypeGlobal = struct
  module Consts =
    struct
      let prefix = "rewrite.type"
      let app_poly = app_poly_check
      let arrow = bind_global prefix "arrow"
      let rocq_inverse = bind_global prefix "flip"
    end

  module G = GlobalBindings(Consts)
  include G
  include Consts


  let inverse env (evd,cstrs) car rel =
    let evd, car = Evarsolve.refresh_universes ~onlyalg:true (Some false) env evd car in
    let (evd, sort) = Evarutil.new_Type ~rigid:Evd.univ_flexible evd in
      app_poly_check env (evd,cstrs) rocq_inverse [| car ; car; sort; rel |]

end

(* Check that relation constants have been registered *)
let init_relation_classes () =
  if Rocqlib.has_ref "rewrite.prop.relation" || Rocqlib.has_ref "rewrite.type.relation" then ()
  else CErrors.user_err
    (Pp.str "No bindings have been registered for relation classes in Prop or Type, maybe you need to require Corelib.Classes.(C)RelationClasses.")

let init_rewrite () =
  if Rocqlib.has_ref "rewrite.prop.Proper" || Rocqlib.has_ref "rewrite.type.Proper" then ()
  else CErrors.user_err
    (Pp.str "No bindings have been registered for morphisms in Prop or Type, maybe you need to require Corelib.Classes.(C)Morphisms.")

let get_type_of_refresh env evars t =
  let evars', tty = Evarsolve.get_type_of_refresh env (fst evars) t in
  (evars', snd evars), tty

let sort_of_rel env evm rel =
  ESorts.kind evm (Reductionops.sort_of_arity env evm (Retyping.get_type_of env evm rel))

let is_applied_rewrite_relation env sigma rels t =
  let prop =
    if Rocqlib.has_ref "rewrite.prop.RewriteRelation" then
      PropGlobal.is_applied_rewrite_relation env sigma rels t
    else None
  in
  match prop with
  | Some _ -> prop
  | None ->
    if Rocqlib.has_ref "rewrite.type.RewriteRelation" then
      TypeGlobal.is_applied_rewrite_relation env sigma rels t
    else None

(* let _ = *)
(*   Hook.set Equality.is_applied_rewrite_relation is_applied_rewrite_relation *)

let split_head = function
    hd :: tl -> hd, tl
  | [] -> assert(false)

let get_symmetric_proof b =
  if b then PropGlobal.get_symmetric_proof else TypeGlobal.get_symmetric_proof

let rewrite_db = "rewrite"

let conv_transparent_state =
  let open TransparentState in
  { tr_var = Id.Pred.empty; tr_cst = Cpred.full; tr_prj = PRpred.full }

let rewrite_transparent_state () =
  Hints.Hint_db.transparent_state (Hints.searchtable_map rewrite_db)

let rewrite_core_unif_flags = {
  Unification.modulo_conv_on_closed_terms = None;
  Unification.use_metas_eagerly_in_conv_on_closed_terms = true;
  Unification.use_evars_eagerly_in_conv_on_closed_terms = true;
  Unification.modulo_delta = TransparentState.empty;
  Unification.modulo_delta_types = TransparentState.full;
  Unification.check_applied_meta_types = true;
  Unification.use_pattern_unification = true;
  Unification.use_meta_bound_pattern_unification = true;
  Unification.allowed_evars = Evarsolve.AllowedEvars.all;
  Unification.restrict_conv_on_strict_subterms = false;
  Unification.modulo_betaiota = false;
  Unification.modulo_eta = true;
}

(* Flags used for the setoid variant of "rewrite" and for the strategies
   "hints"/"old_hints"/"terms" of "rewrite_strat", and for solving pre-existing
   evars in "rewrite" (see unify_abs) *)
let rewrite_unif_flags =
  let flags = rewrite_core_unif_flags in {
  Unification.core_unify_flags = flags;
  Unification.merge_unify_flags = flags;
  Unification.subterm_unify_flags = flags;
  Unification.allow_K_in_toplevel_higher_order_unification = true;
  Unification.resolve_evars = true
  }

let rewrite_core_conv_unif_flags = {
  rewrite_core_unif_flags with
    Unification.modulo_conv_on_closed_terms = Some conv_transparent_state;
    Unification.modulo_delta_types = conv_transparent_state;
    Unification.modulo_betaiota = true
}

(* Fallback flags for the setoid variant of "rewrite" *)
let rewrite_conv_unif_flags =
  let flags = rewrite_core_conv_unif_flags in {
  Unification.core_unify_flags = flags;
  Unification.merge_unify_flags = flags;
  Unification.subterm_unify_flags = flags;
  Unification.allow_K_in_toplevel_higher_order_unification = true;
  Unification.resolve_evars = true
  }

(* Flags for "setoid_rewrite c"/"rewrite_strat -> c" *)
let general_rewrite_unif_flags () =
  let ts = rewrite_transparent_state () in
  let core_flags =
    { rewrite_core_unif_flags with
      Unification.modulo_conv_on_closed_terms = Some ts;
      Unification.use_evars_eagerly_in_conv_on_closed_terms = true;
      Unification.modulo_delta = ts;
      Unification.modulo_delta_types = TransparentState.full;
      Unification.modulo_betaiota = true }
  in {
    Unification.core_unify_flags = core_flags;
    Unification.merge_unify_flags = core_flags;
    Unification.subterm_unify_flags = { core_flags with Unification.modulo_delta = TransparentState.empty };
    Unification.allow_K_in_toplevel_higher_order_unification = true;
    Unification.resolve_evars = true
  }

(** FIXME: write this in the new monad interface *)
let solve_remaining_by env sigma holes by =
  match by with
  | None -> sigma
  | Some tac ->
    let map h =
      if h.EClause.hole_deps then None
      else match EConstr.kind sigma h.EClause.hole_evar with
      | Evar (evk, _) ->
        Some evk
      | _ -> None
    in
    (* Only solve independent holes *)
    let indep = List.map_filter map holes in
    let solve_tac = tclCOMPLETE (Gentactic.interp tac) in
    let solve sigma evk =
      let evi =
        try Some (Evd.find_undefined sigma evk)
        with Not_found -> None
      in
      match evi with
      | None -> sigma
        (* Evar should not be defined, but just in case *)
      | Some evi ->
        let env = Evd.evar_env env evi in
        let ty = Evd.evar_concl evi in
        let name, poly = Id.of_string "rewrite", PolyFlags.default in
        let c, sigma = Subproof.refine_by_tactic ~name ~poly env sigma ty solve_tac in
        Evd.define evk c sigma
    in
    List.fold_left solve sigma indep

let no_constraints cstrs =
  fun ev _ -> not (Evar.Set.mem ev cstrs)

let poly_inverse sort =
  if sort then PropGlobal.inverse else TypeGlobal.inverse

type rewrite_proof =
  | RewPrf of constr * proof
  (** A Relation (R : rew_car -> rew_car -> Prop) and a proof of R rew_from rew_to *)

  | RewCast of cast_kind
  (** A proof of convertibility (with casts) *)

type rewrite_result_info = {
  rew_car : constr ;
  (** A type *)
  rew_from : constr ;
  (** A term of type rew_car *)
  rew_to : constr ;
  (** A term of type rew_car *)
  rew_prf : rewrite_proof ;
  (** A proof of rew_from == rew_to *)
  rew_evars : evars;
}

module Result =
struct

type rewrite_result_info =
  { rew_rel: constr; rew_to : constr; rew_prf : constr }

type t =
| Fail
| Identity
| Success of rewrite_result_info

let fail = Fail
let identity = Identity
let success info = Success info

let apply_subst sigma vars x =
  let rec substrec n c = match kind sigma c with
    | Var x ->
       begin match vars x with
       | var -> EConstr.Vars.lift n var
       | exception Not_found -> c
       end
    | _ -> EConstr.map_with_binders sigma succ substrec n c
  in
  substrec 0 x

let subst sigma subst r =
  match r with
  | Fail | Identity -> r
  | Success {rew_rel; rew_to; rew_prf} ->
     let rew_rel = apply_subst sigma subst rew_rel in
     let rew_to = apply_subst sigma subst rew_to in
     let rew_prf = apply_subst sigma subst rew_prf in
     Success {rew_rel; rew_to; rew_prf}

end

type rewrite_result =
| Fail
| Identity
| Success of rewrite_result_info

type 'a strategy_input = { state : 'a ; (* a parameter: for instance, a state *)
                           env : Environ.env ;
                           ext_ctx : Evarutil.ext_named_context ;
                           unfresh : Id.Set.t; (* Unfresh names *)
                           term1 : constr ;
                           ty1 : types ; (* first term and its type (convertible to rew_from) *)
                           cstr : (bool (* prop *) * constr option) ;
                           evars : evars }

type 'a pure_strategy = { strategy :
  'a strategy_input ->
  'a * rewrite_result (* the updated state and the "result" *) }

type strategy = unit pure_strategy

let new_global env (evars, cstrs) gr =
  let (sigma,c) = Evd.fresh_global env evars gr in
  (sigma, cstrs), c

let make_eq env sigma =
  new_global env sigma Rocqlib.(lib_ref "core.eq.type")

let make_eq_refl env sigma =
  new_global env sigma Rocqlib.(lib_ref "core.eq.refl")

let rec eval_proof env ext evars sort prf = match prf with
| PrfLemma pf -> (evars, pf)
| PrfSym { car; rel; rfrom; rto; prf; sym } ->
  let evars, prf = eval_proof env ext evars sort prf in
  checked_app env evars sym [|rfrom; rto; prf|]
| PrfRefl { rel; car; rfrom; rto; cast } ->
  let evars, eq_refl = make_eq_refl env evars in
  let evars, refl = checked_app env evars eq_refl [| car; rfrom |] in
  let evars, ty = checked_app env evars rel [| rfrom; rto |] in
  evars, mkCast (refl, cast, ty)
| PrfSub { car; rel; rel'; rfrom; rto; prf } ->
  let evars, prf = eval_proof env ext evars sort prf in
  let subrel = if sort then PropGlobal.subrelation else TypeGlobal.subrelation in
  let evars, app = app_poly_check env evars subrel [|car; rel; rel'|] in
  let evars, subrel = new_cstr_evar evars ext app in
  checked_app env evars subrel [| rfrom ; rto ; prf |]
| PrfCongr { car; rfrom; rto; body; typ; prf } ->
  let evars, prf = eval_proof env ext evars sort prf in
  let lam = mkLambda (make_annot Anonymous ERelevance.relevant, car, body) in
  app_poly_check env evars rocq_f_equal [| car; typ; lam; rfrom; rto; prf |]
| PrfFun { prf; args } ->
  let evars, prf = eval_proof env ext evars sort prf in
  checked_app env evars prf args
| PrfLam { name; dom; prf } ->
  let nenv = EConstr.push_rel (LocalAssum (name, dom)) env in
  let next = Evarutil.push_rel_decl_to_named_context env (goalevars evars) (LocalAssum (name, dom)) ext in
  let evars, prf = eval_proof nenv next evars sort prf in
  let prf = mkLambda (name, dom, prf) in
  evars, prf
| PrfLet { name; value; dom; prf } ->
  let decl = Context.Rel.Declaration.LocalDef (name, value, dom) in
  let nenv = EConstr.push_rel decl env in
  let next = Evarutil.push_rel_decl_to_named_context env (goalevars evars) decl ext in
  let evars, prf = eval_proof nenv next evars sort prf in
  evars, mkLetIn (name, value, dom, prf)
| PrfProperProxy { car; rel; trm } ->
  let proxy =
    if sort then PropGlobal.proper_proxy_type
    else TypeGlobal.proper_proxy_type
  in
  let evars, mty = app_poly_sort sort env evars proxy [| car ; rel; trm |] in
  new_cstr_evar evars ext mty
| PrfTrans { car; rel; lft; mid; rgt; fst; snd } ->
  let trans =
    if sort then PropGlobal.transitive_type
    else TypeGlobal.transitive_type
  in
  let evars, prfty =
    app_poly_sort sort env evars trans [| car; rel |]
  in
  let evars, fst = eval_proof env ext evars sort fst in
  let evars, snd = eval_proof env ext evars sort snd in
  let evars, prf = new_cstr_evar evars ext prfty in
  checked_app env evars prf [|lft; mid; rgt; fst; snd |]
| PrfApp { cl_args; app } ->
  let evars, fapp = List.fold_left_map (fun evars prf -> eval_app_proof env ext evars sort prf) evars app in
  let evars, proj =
    let evars, app = app_poly_sort sort env evars (if sort then PropGlobal.proper_type else TypeGlobal.proper_type) cl_args in
    let dosub, appsub =
      if sort then PropGlobal.do_subrelation, PropGlobal.apply_subrelation
      else TypeGlobal.do_subrelation, TypeGlobal.apply_subrelation
    in
    let _, dosub = app_poly_sort sort env evars dosub [||] in
    let _, appsub = app_poly_nocheck env evars appsub [||] in
    let dosub_id = Id.of_string "do_subrelation" in
    let dosub_decl = Context.Rel.Declaration.LocalDef (make_annot (Name dosub_id) ERelevance.relevant, dosub, appsub) in
    let ext' = Evarutil.push_rel_decl_to_named_context env (goalevars evars) dosub_decl ext in
    let evars, morph = new_cstr_evar evars ext' (Vars.lift 1 app) in
    (* Replace the bound [dosub_id] in the evar by the global reference *)
    evars, Vars.subst1 dosub morph
  in
  (* This little dance of mapping fapp twice is required to preserve the TC evar generation order *)
  let fold evars = function
  | AppPrfProper { car; rel; trm } ->
    let evars, proof =
      (if sort then PropGlobal.proper_proof else TypeGlobal.proper_proof) env ext evars car rel trm
    in
    evars, [ trm; trm; proof ]
  | AppPrfArg { arg } ->
    evars, [ arg ]
  | AppPrfNode { rfrom; rto; prf } ->
    evars, [ rfrom; rto; prf ]
  in
  let evars, fapp = List.fold_left_map fold evars fapp in
  checked_app env evars proj (Array.of_list (List.concat fapp))
| PrfRel1 ->
  evars, mkRel 1
| PrfExtern c ->
  evars, c

and eval_app_proof env ext evars sort = function
| (AppPrfProper _ | AppPrfArg _) as arg -> evars, arg
| AppPrfNode { rfrom; rto; prf } ->
  let evars, prf = eval_proof env ext evars sort prf in
  evars, AppPrfNode { rfrom; rto; prf }

let symmetry env sort rew =
  let { rew_evars = evars; rew_car = car; } = rew in
  let (rew_evars, rew_prf) = match rew.rew_prf with
  | RewCast _ -> (rew.rew_evars, rew.rew_prf)
  | RewPrf (rel, prf) ->
    try
      let evars, symprf = get_symmetric_proof sort env evars car rel in
      let prf = PrfSym { car; rel; rfrom = rew.rew_from; rto = rew.rew_to; prf; sym = symprf } in
      (evars, RewPrf (rel, prf))
    with Not_found ->
      let evars, rel = poly_inverse sort env evars car rel in
      (evars, RewPrf (rel, prf))
  in
  { rew with rew_from = rew.rew_to; rew_to = rew.rew_from; rew_prf; rew_evars; }

(* Matching/unifying the rewriting rule against [t] *)
let unify_eqn { car; rel; prf; c1; c2; holes; sort } l2r flags env (sigma, cstrs) by t =
  try
    let left = if l2r then c1 else c2 in
    let _, sigma = Unification.w_unify ~flags env sigma CONV left t in
    let sigma = TC.resolve_typeclasses ~filter:(no_constraints cstrs)
      ~fail:true env sigma in
    let sigma = solve_remaining_by env sigma holes by in
    let nf c = Reductionops.nf_evar sigma c in
    let c1 = nf c1 and c2 = nf c2 in
    let rew_car = nf car in
    let rel = nf rel in
    let ty1 = Retyping.get_type_of env sigma c1 in
    let ty2 = Retyping.get_type_of env sigma c2 in
    begin match Reductionops.infer_conv ~pb:CUMUL env sigma ty2 ty1 with
    | None -> None
    | Some sigma ->
      let rew_evars = sigma, cstrs in
      let rew_prf = RewPrf (rel, prf) in
      let rew = { rew_evars; rew_prf; rew_car; rew_from = c1; rew_to = c2; } in
      let rew = if l2r then rew else symmetry env sort rew in
      Some rew
    end
  with
  | e when noncritical e -> None

let unify_abs ~ground (car, rel, c1, c2) l2r sort env (sigma, cstrs) t =
  try
    let left = if l2r then c1 else c2 in
    (* The pattern is already instantiated, so the next w_unify is
       basically an eq_constr, except when preexisting evars occur in
       either the lemma or the goal, in which case the eq_constr also
       solved this evars *)
    let _, sigma = Unification.w_unify ~ground ~flags:rewrite_unif_flags env sigma CONV left t in
    let rew_evars = sigma, cstrs in
    let rew_prf = RewPrf (rel, PrfRel1) in
    let rew = { rew_car = car; rew_from = c1; rew_to = c2; rew_prf; rew_evars; } in
    let rew = if l2r then rew else symmetry env sort rew in
    Some rew
  with
  | e when noncritical e -> None

type rewrite_flags = {
  under_lambdas : bool;
  on_morphisms : bool;
  ground_pattern : constr option;
}

let default_flags = { under_lambdas = true; on_morphisms = true; ground_pattern = None; }

let may_occur sigma pat =
  let nargs = Array.length (snd (decompose_app sigma pat)) in
  let rec occur c = match EConstr.kind sigma c with
  | Prod _ | Case _ | LetIn _ -> true
  | App (f, args) when Array.length args > nargs && nargs > 0 ->
    eq_constr_nounivs sigma pat (mkApp (f, Array.sub args 0 nargs)) || sub c
  | Lambda _ -> eq_constr_nounivs sigma pat c
  | _ -> eq_constr_nounivs sigma pat c || sub c
  and sub c = EConstr.fold sigma (fun accu c -> accu || occur c) false c in
  occur

let may_rewrite sigma flags c = match flags.ground_pattern with
| None -> true
| Some pat -> may_occur sigma pat c

let get_opt_rew_rel = function RewPrf (rel, prf) -> Some rel | _ -> None

let get_rew_prf env evars r = match r.rew_prf with
  | RewPrf (rel, prf) -> evars, (rel, prf)
  | RewCast c ->
    let evars, eq = make_eq env evars in
    let evars, rel = checked_app env evars eq [| r.rew_car |] in
    evars, (rel, PrfRefl { rel; car = r.rew_car; rfrom = r.rew_from; rto = r.rew_to; cast = c })

let resolve_subrelation env car rel sort prf rel' res =
  if Termops.eq_constr env (fst res.rew_evars) rel rel' then res
  else
      let appsub = PrfSub { rel; rel'; prf; rfrom = res.rew_from; rto = res.rew_to; car } in
      { res with
        rew_prf = RewPrf (rel', appsub);
        rew_evars = res.rew_evars }

let resolve_morphism env ext m args args' (b,cstr) evars =
  let evars, cl_args, sigargs, m', args, args' =
    let first = match (Array.findi (fun _ b -> not (Option.is_empty b)) args') with
    | Some i -> i
    | None -> invalid_arg "resolve_morphism" in
    let morphargs, morphobjs = Array.chop first args in
    let morphargs', morphobjs' = Array.chop first args' in
    let evd, appm = Typing.checked_appvect env (goalevars evars) m morphargs in
    let appmtype = Retyping.get_type_of env evd appm in
    let evars = evd, snd evars in
    let cstrs = List.map
      (Option.map (fun r -> r.rew_car, get_opt_rew_rel r.rew_prf))
      (Array.to_list morphobjs')
    in
      (* Desired signature *)
    let evars, appmtype', signature, sigargs =
      if b then PropGlobal.build_signature evars env ext appmtype cstrs cstr
      else TypeGlobal.build_signature evars env ext appmtype cstrs cstr
    in
      (* Actual signature found *)
    let evars', appmtype' = Evarsolve.refresh_universes ~status:(Evd.UnivFlexible false) ~onlyalg:true
      (Some false) env (fst evars) appmtype' in
    let cl_args = [| appmtype' ; signature ; appm |] in
    (evars', snd evars), cl_args, sigargs, appm, morphobjs, morphobjs'
  in
  let projargs, subst, evars, respars, typeargs =
    Array.fold_left2
      (fun (acc, subst, evars, sigargs, typeargs') x y ->
        let (carrier, relation), sigargs = split_head sigargs in
          match relation with
          | Some relation ->
              (match y with
              | None ->
                let car = substl subst carrier in
                let rel = substl subst relation in
                AppPrfProper { car; rel; trm = x } :: acc, subst, evars, sigargs, x :: typeargs'
              | Some r ->
                let evars, proof = get_rew_prf env evars r in
                AppPrfNode { prf = snd proof; rfrom = x; rto = r.rew_to } :: acc, subst, evars,
              sigargs, r.rew_to :: typeargs')
          | None ->
              if not (Option.is_empty y) then
                user_err Pp.(str "Cannot rewrite inside dependent arguments of a function");
              AppPrfArg { arg = x } :: acc, x :: subst, evars, sigargs, x :: typeargs')
      ([], [], evars, sigargs, []) args args'
  in
  let proof = PrfApp { cl_args; app = List.rev projargs } in
  let newt = applist (m', List.rev typeargs) in
    match respars with
        [ a, Some r ] -> evars, proof, substl subst a, substl subst r, newt
      | _ -> assert(false)

let apply_constraint env car rel prf cstr res =
  match snd cstr with
  | None -> res
  | Some r -> resolve_subrelation env car rel (fst cstr) prf r res

let coerce env cstr res =
  let evars, (rel, prf) = get_rew_prf env res.rew_evars res in
  let res = { res with rew_evars = evars } in
    apply_constraint env res.rew_car rel prf cstr res

let apply_rule unify : occurrences_count pure_strategy =
  { strategy = fun { state = occs ; env ; ext_ctx ;
                     term1 = t ; ty1 = ty ; cstr ; evars } ->
      let unif = if isEvar (goalevars evars) t then None else unify env ext_ctx evars t in
        match unif with
        | None -> (occs, Fail)
        | Some rew ->
          let b, occs = update_occurrence_counter occs in
            if not b then (occs, Fail)
            else if Termops.eq_constr env (fst rew.rew_evars) t rew.rew_to then (occs, Identity)
            else
              let res = { rew with rew_car = ty } in
              let res = Success (coerce env cstr res) in
              (occs, res)
    }

let with_no_bindings (c : delayed_open_constr) : delayed_open_constr_with_bindings =
  (); fun env sigma ->
    let (sigma, c) = c env sigma in
    (sigma, (c, NoBindings))

let apply_lemma l2r flags oc by loccs : strategy =
  let oc = with_no_bindings oc in
  let strategy ({ state = () ; env ; ext_ctx ; term1 = t ; evars = (sigma, cstrs) } as input) =
    let sigma, c = oc env sigma in
    let sigma, rew = decompose_applied_relation env ext_ctx sigma c in
    let evars = (sigma, cstrs) in
    let unify env _ evars t =
      let rew = unify_eqn rew l2r flags env evars by t in
      match rew with
      | None -> None
      | Some rew -> Some rew
    in
    let loccs, res = (apply_rule unify).strategy {
        input with
        state = initialize_occurrence_counter loccs ;
        evars
      }
    in
    check_used_occurrences loccs;
    (), res

  in {strategy}

let e_app_poly env evars f args =
  let evars', c = app_poly_nocheck env !evars f args in
    evars := evars';
    c

let make_leibniz_proof env c ty r =
  let evars = ref r.rew_evars in
  let prf =
    match r.rew_prf with
    | RewPrf (rel, prf) ->
        let rel = e_app_poly env evars rocq_eq [| ty |] in
        let prf = PrfCongr { car = r.rew_car; rfrom = r.rew_from; rto = r.rew_to; prf; body = c; typ = ty } in
        RewPrf (rel, prf)
    | RewCast k -> r.rew_prf
  in
    { rew_car = ty; rew_evars = !evars;
      rew_from = subst1 r.rew_from c; rew_to = subst1 r.rew_to c; rew_prf = prf }

let fold_match ?(force=false) env sigma c =
  let case = destCase sigma c in
  let (ci, (p,_), iv, c, brs) = EConstr.expand_case env sigma case in
  let cty = Retyping.get_type_of env sigma c in
  let dep, pred, sk =
    let env', ctx, body =
      let ctx, pred = decompose_lambda_decls sigma p in
      let env' = push_rel_context ctx env in
        env', ctx, pred
    in
    let sortp = Retyping.get_sort_quality_of env' sigma body in
    let sortc = Retyping.get_sort_quality_of env sigma cty in
    let dep = not (noccurn sigma 1 body) in
    let pred = if dep then p else
        it_mkProd_or_LetIn (subst1 mkProp body) (List.tl ctx)
    in
    let sk =
      (* not sure how correct this is *)
      if Sorts.Quality.is_qprop sortp then
        if Sorts.Quality.is_qprop sortc then
          if dep then case_dep
          else case_nodep
        else (
          if dep
          then casep_dep
          else case_nodep (* should this be casep_nodep? *))
      else ((* sortc <> InProp by typing *)
        if dep
        then case_dep
        else case_nodep)
    in
    match Ind_tables.lookup_scheme sk ci.ci_ind with
    | Some (ConstRef cst) -> dep, pred, cst
    | None | Some _ -> raise Not_found
  in
  let app =
    let sk = if Global.is_polymorphic (ConstRef sk)
      then CErrors.anomaly Pp.(str "Unexpected univ poly in Rewrite.fold_match")
      else UnsafeMonomorphic.mkConst sk
    in
    let ind, args = Inductiveops.find_mrectype env sigma cty in
    let pars, args = List.chop ci.ci_npar args in
    let meths = Array.to_list brs in
    try
      let sigma, _ = Typing.type_of env sigma pred in
      Typing.checked_applist env sigma sk (pars @ [pred] @ meths @ args @ [c])
    with e when CErrors.noncritical e -> raise Not_found
  in
  let sigma, app = app in
    sigma, sk, app

let unfold_match env sigma sk app =
  match EConstr.kind sigma app with
  | App (f', args) when QConstant.equal env (fst (destConst sigma f')) sk ->
      let v = Environ.constant_value_in env (sk,UVars.Instance.empty)(*FIXME*) in
      let v = EConstr.of_constr v in
        Reductionops.whd_beta env sigma (mkApp (v, args))
  | _ -> app

let is_rew_cast = function RewCast _ -> true | _ -> false

let dependent_arguments env sigma m args =
  let n = Array.length args in
  let deps = Array.make n false in
  let rec aux ty i =
    if i < n then
      let ty = Reductionops.whd_all env sigma ty in
      match EConstr.kind sigma ty with
      | Prod (_, _, b) ->
        let b = Reductionops.nf_betaiota env sigma b in
        let () = deps.(i) <- not (noccurn sigma 1 b) in
        aux (subst1 args.(i) b) (i + 1)
      | _ -> ()
  in
  let () = aux (Retyping.get_type_of env sigma m) 0 in
  deps

let subterm_letin { state; env; ext_ctx; unfresh; cstr = (prop, cstr); evars } s n v t b =
  let open Context.Rel.Declaration in
  (* First try to rewrite in the value, using Leibniz equality *)
  let evars', eqty = app_poly_sort prop env evars rocq_eq [| t |] in
  let state, v' =
    s.strategy { state ; env ; ext_ctx ; unfresh ;
                 term1 = v ; ty1 = t ;
                 cstr = (prop, Some eqty) ; evars = evars' }
  in
  let res =
    match v' with
    | Success r ->
      let sigma = goalevars r.rew_evars in
      (* The body abstracted over the value must be well-typed, and its type must
         not depend on the bound variable. *)
      let env' = EConstr.push_rel (LocalAssum (n, t)) env in
      begin match Typing.type_of env' sigma b with
      | exception e when CErrors.noncritical e -> Fail
      | sigma, bty ->
        if not (noccurn sigma 1 bty) then Fail
        else
          let bty = lift (-1) bty in
          let r = { r with rew_evars = (sigma, cstrevars r.rew_evars) } in
          let vfrom = r.rew_from and vto = r.rew_to in
          (* Keep the local definition in the rewritten term *)
          let rew_from = mkLetIn (n, vfrom, t, b) and rew_to = mkLetIn (n, vto, t, b) in
          let leibniz = make_leibniz_proof env b bty r in
          let leibniz = { leibniz with rew_from ; rew_to } in
          match leibniz.rew_prf, cstr with
          | RewPrf (eqrel, _), Some rel
            when not (Termops.eq_constr env (goalevars leibniz.rew_evars) eqrel rel) ->
            (* Another relation is expected: rather than asking for a subrelation
               of Leibniz equality, use [fun n : t => b] as a morphism from
               Leibniz equality to that relation. *)
            let prf = match r.rew_prf with RewPrf (_, prf) -> prf | RewCast _ -> assert false in
            let respectful = if prop then PropGlobal.respectful else TypeGlobal.respectful in
            let evars, signature = app_poly_check env r.rew_evars respectful [| t; bty; eqty; rel |] in
            let cl_args = [| mkProd (n, t, lift 1 bty); signature; mkLambda (n, t, b) |] in
            let prf = PrfApp { cl_args; app = [AppPrfNode { prf; rfrom = vfrom; rto = vto }] } in
            Success { rew_car = bty; rew_from; rew_to; rew_prf = RewPrf (rel, prf); rew_evars = evars }
          | _ -> Success leibniz
      end
    | Fail | Identity -> v'
  in
  match res with
  | Success _ -> state, res
  | Fail | Identity ->
    (* Otherwise rewrite in the body *)
    let unfresh, n' =
      let id = match n.binder_name with
        | Anonymous -> Namegen.default_dependent_ident
        | Name id -> id
      in
      let id = Tactics.fresh_id_in_env unfresh id env in
      Id.Set.add id unfresh, { n with binder_name = Name id }
    in
    let decl = LocalDef (n', v, t) in
    let env' = EConstr.push_rel decl env in
    let ext_ctx = Evarutil.push_rel_decl_to_named_context env (goalevars evars) decl ext_ctx in
    let bty = Retyping.get_type_of env' (goalevars evars) b in
    let state, b' =
      s.strategy { state ; env = env' ; ext_ctx ; unfresh ;
                   term1 = b ; ty1 = bty ;
                   cstr = (prop, Option.map (lift 1) cstr) ; evars }
    in
    let res =
      match b' with
      | Success r ->
        let sigma = goalevars r.rew_evars in
        let mklet c = if noccurn sigma 1 c then lift (-1) c else mkLetIn (n, v, t, c) in
        let rew_prf = match r.rew_prf with
          | RewPrf (rel, prf) -> RewPrf (mklet rel, PrfLet { name = n'; value = v; dom = t; prf })
          | RewCast _ as prf -> prf
        in
        Success { r with rew_car = mklet r.rew_car ; rew_prf ;
                         rew_from = mkLetIn (n, v, t, r.rew_from) ;
                         rew_to = mkLetIn (n, v, t, r.rew_to) }
      | Fail | Identity -> res
    in
    state, res

let subterm all flags (s : 'a pure_strategy) : 'a pure_strategy =
  let aux ({ state ; env ; ext_ctx ; unfresh ;
                term1 = t ; ty1 = ty ; cstr = (prop, cstr) ; evars } as info) =
    let cstr' = Option.map (fun c -> (ty, Some c)) cstr in
      match EConstr.kind (goalevars evars) t with
      | App (m, args) ->
          let deps = lazy (dependent_arguments env (goalevars evars) m args) in
          let rewrite_args state success =
            let state, (args', evars', progress) =
              Array.fold_left_i
                (fun i (state, (acc, evars, progress)) arg ->
                  if (not (Option.is_empty progress) && not all) || not (may_rewrite (fst evars) flags arg) then
                    state, (None :: acc, evars, progress)
                  else
                    let evars', argty = get_type_of_refresh env evars arg in
                    let state, res = s.strategy { state ; env ; ext_ctx ;
                                                  unfresh ;
                                                  term1 = arg ;        ty1 = argty ;
                                                  cstr = (prop,None) ;
                                                  evars = evars' } in
                    let res' =
                      match res with
                      | Identity ->
                        let progress = if Option.is_empty progress then Some false else progress in
                          (None :: acc, evars, progress)
                      | Success r ->
                        if not (is_rew_cast r.rew_prf) && (Lazy.force deps).(i) then
                          (None :: acc, evars, progress)
                        else
                          (Some r :: acc, r.rew_evars, Some true)
                      | Fail -> (None :: acc, evars, progress)
                    in state, res')
                (state, ([], evars, success)) args
            in
            let res =
              match progress with
              | None -> Fail
              | Some false -> Identity
              | Some true ->
                let args' = Array.of_list (List.rev args') in
                  if Array.exists
                    (function
                      | None -> false
                      | Some r -> not (is_rew_cast r.rew_prf)) args'
                  then
                    let evars', prf, car, rel, c2 =
                      resolve_morphism env ext_ctx m args args' (prop, cstr') evars'
                    in
                    let res = { rew_car = ty; rew_from = t;
                                rew_to = c2; rew_prf = RewPrf (rel, prf);
                                rew_evars = evars' }
                    in Success res
                  else
                    let args' = Array.map2
                      (fun aorig anew ->
                        match anew with None -> aorig
                        | Some r -> r.rew_to) args args'
                    in
                    let res = { rew_car = ty; rew_from = t;
                                rew_to = mkApp (m, args'); rew_prf = RewCast DEFAULTcast;
                                rew_evars = evars' }
                    in Success res
            in state, res
          in
            if flags.on_morphisms then
              let evars, mty = get_type_of_refresh env evars m in
              let lift, m, mty, argsl, args =
                let argsl = Array.to_list args in
                let lift = if prop then PropGlobal.lift_cstr else TypeGlobal.lift_cstr in
                  match lift env evars argsl m mty with
                  | Some (m, mty, args) ->
                    Some (), m, mty, args, Array.of_list args
                  | None -> None, m, mty, argsl, args
              in
              let state, m' =
                if may_rewrite (fst evars) flags m then
                  s.strategy { state ; env ; ext_ctx ; unfresh ;
                               term1 = m ; ty1 = mty ;
                               cstr = (prop, None) ; evars }
                else state, Fail
              in
                match m' with
                | Fail -> rewrite_args state None (* Standard path, try rewrite on arguments *)
                | Identity -> rewrite_args state (Some false)
                | Success r ->
                    let r = match r.rew_prf, lift with
                    | RewPrf (rel, prf), Some () ->
                      let lift_prod_cstr = if prop then PropGlobal.lift_prod_cstr else TypeGlobal.lift_prod_cstr in
                      let rew_evars, cstr = lift_prod_cstr env ext_ctx r.rew_evars mty (Array.length args)in
                      apply_constraint env r.rew_car rel prf (prop, Some cstr) { r with rew_evars }
                    | _ -> r
                    in
                    (* We rewrote the function and get a proof of pointwise rel for the arguments.
                       We just apply it. *)
                    let prf = match r.rew_prf with
                      | RewPrf (rel, prf) ->
                        let app = if prop then PropGlobal.apply_pointwise else TypeGlobal.apply_pointwise in
                        let prf = PrfFun { prf; args } in
                        RewPrf (app env (goalevars evars) rel argsl, prf)
                      | x -> x
                    in
                    let res =
                      { rew_car = Reductionops.hnf_prod_appvect env (goalevars evars) r.rew_car args;
                        rew_from = mkApp(r.rew_from, args); rew_to = mkApp(r.rew_to, args);
                        rew_prf = prf; rew_evars = r.rew_evars }
                    in
                    let res =
                      match prf with
                      | RewPrf (rel, prf) ->
                        Success (apply_constraint env res.rew_car
                                      rel prf (prop,cstr) res)
                      | _ -> Success res
                    in state, res
            else rewrite_args state None

      | Proj (_, _, arg) when not (may_rewrite (fst evars) flags arg) -> state, Fail

      | Proj (p, r, arg) ->
        let expanded = Retyping.expand_projection env (fst evars) p arg [] in
        let hd, args = EConstr.destApp (fst evars) expanded in
        let arg = Array.last args in
        let evars, argty = get_type_of_refresh env evars arg in
        let input = {
          state; env; ext_ctx; unfresh;
          term1 = arg; ty1 = argty;
          cstr = (prop, None); evars }
        in
        let state, res = s.strategy input in
        let res = match res with
        | Fail -> Fail
        | Identity -> Identity
        | Success res ->
          let evars = res.rew_evars in
          if is_rew_cast res.rew_prf then
            Success { rew_car = ty; rew_from = t;
              rew_to = mkProj (p, r, res.rew_to); rew_prf = RewCast DEFAULTcast;
              rew_evars = evars }
          else
            let args' = Array.make (Array.length args) None in
            let () = args'.(Array.length args - 1) <- Some res in
            let evars, prf, _, rel, c2 =
              resolve_morphism env ext_ctx hd args args' (prop, cstr') evars
            in
            let (_, args) = EConstr.destApp (goalevars evars) c2 in
            Success { rew_car = ty; rew_from = t;
              rew_to = mkProj (p, r, Array.last args); rew_prf = RewPrf (rel, prf);
              rew_evars = evars }
        in
        state, res

      | Prod (n, x, b) when noccurn (goalevars evars) 1 b ->
          let b = subst1 mkProp b in
          let evars, tx = get_type_of_refresh env evars x in
          let evars, tb = get_type_of_refresh env evars b in
          let arr = if prop then PropGlobal.arrow_morphism
            else TypeGlobal.arrow_morphism
          in
          let (evars', mor), unfold = arr env evars n.binder_name tx tb x b in
          let state, res = s.strategy { state ; env ; ext_ctx ; unfresh ;
                                 term1 = mor ; ty1 = ty ;
                                 cstr = (prop,cstr) ; evars = evars' } in
          let res =
            match res with
            | Success r -> Success { r with rew_to = unfold (goalevars r.rew_evars) r.rew_to }
            | Fail | Identity -> res
          in state, res

      | Prod (n, dom, codom) ->
          let lam = mkLambda (n, dom, codom) in
          let (evars', app), unfold =
            if eq_constr (fst evars) ty mkProp then
              (app_poly_check env evars rocq_all [| dom; lam |]), TypeGlobal.unfold_all n
            else
              let forall = if prop then PropGlobal.rocq_forall else TypeGlobal.rocq_forall in
                (app_poly_check env evars forall [| dom; lam |]), TypeGlobal.unfold_forall n
          in
          let state, res = s.strategy { state ; env ; ext_ctx ; unfresh ;
                                 term1 = app ; ty1 = ty ;
                                 cstr = (prop,cstr) ; evars = evars' } in
          let res =
            match res with
            | Success r -> Success { r with rew_to = unfold (goalevars r.rew_evars) r.rew_to }
            | Fail | Identity -> res
          in state, res

(* TODO: real rewriting under binders: introduce x x' (H : R x x') and rewrite with
   H at any occurrence of x. Ask for (R ==> R') for the lambda. Formalize this.
   B. Barras' idea is to have a context of relations, of length 1, with Σ for gluing
   dependent relations and using projections to get them out.
 *)

      | Lambda (n, t, b) when flags.under_lambdas ->
        let unfresh, n' =
          let id = match n.binder_name with
            | Anonymous ->  Namegen.default_dependent_ident
            | Name id -> id
          in
          let id = Tactics.fresh_id_in_env unfresh id env in
          Id.Set.add id unfresh, {n with binder_name = Name id}
        in
        let unfresh = match n'.binder_name with
          | Anonymous -> unfresh
          | Name id -> Id.Set.add id unfresh
        in
        let open Context.Rel.Declaration in
        let env' = EConstr.push_rel (LocalAssum (n', t)) env in
        let ext_ctx = Evarutil.push_rel_decl_to_named_context env (goalevars evars) (LocalAssum (n', t)) ext_ctx in
        let bty = Retyping.get_type_of env' (goalevars evars) b in
        let unlift = if prop then PropGlobal.unlift_cstr else TypeGlobal.unlift_cstr in
        let state, b' = s.strategy { state ; env = env' ; ext_ctx ; unfresh ;
                                     term1 = b ; ty1 = bty ;
                                     cstr = (prop, unlift env evars cstr) ;
                                     evars } in
        let res =
          match b' with
          | Success r ->
            let r = match r.rew_prf with
              | RewPrf (rel, prf) ->
                let point = if prop then PropGlobal.pointwise_or_dep_relation else
                    TypeGlobal.pointwise_or_dep_relation
                in
                let evars, rel = point env r.rew_evars n'.binder_name t r.rew_car rel in
                let prf = PrfLam { name = n'; dom = t; prf } in
                  { r with rew_prf = RewPrf (rel, prf); rew_evars = evars }
              | x -> r
            in
              Success { r with
                rew_car = mkProd (n, t, r.rew_car);
                rew_from = mkLambda(n, t, r.rew_from);
                rew_to = mkLambda (n, t, r.rew_to) }
          | Fail | Identity -> b'
        in state, res

      | LetIn (n, v, t, b) ->
        subterm_letin info s n v t b

      | Case (ci, u, pms, p, iv, c, brs) ->
        let ((nas, pbody), _) = p in
        let scrutinee_indep = noccurn (goalevars evars) 1 pbody in
        let return_indep = noccur_between (goalevars evars) 1 (Array.length nas) pbody in
        let (ci, (p,rp), iv, c, brs) = EConstr.expand_case env (goalevars evars) (ci, u, pms, p, iv, c, brs) in
        let cty = Retyping.get_type_of env (goalevars evars) c in
        let evars', eqty = app_poly_sort prop env evars rocq_eq [| cty |] in
        let cstr' = Some eqty in
        let state, c' = s.strategy { state ; env ; ext_ctx ; unfresh ;
                                     term1 = c ; ty1 = cty ;
                                     cstr = (prop, cstr') ; evars = evars' } in
        let state, res =
          match c' with
          | Success r when scrutinee_indep || is_rew_cast r.rew_prf ->
            let case = mkCase (EConstr.contract_case env (goalevars evars) (ci, (lift 1 p,rp), map_invert (lift 1) iv, mkRel 1, Array.map (lift 1) brs)) in
            let res = make_leibniz_proof env case ty r in
              state, Success (coerce env (prop,cstr) res)
          | Success _ -> state, Fail
          | Fail | Identity ->
            if Array.for_all (Int.equal 0) ci.ci_cstr_ndecls then
              let evars', eqty = app_poly_sort prop env evars rocq_eq [| ty |] in
              let cstr = Some eqty in
              let state, found, brs' = Array.fold_left
                (fun (state, found, acc) br ->
                  if not (Option.is_empty found) then
                    (state, found, fun x -> lift 1 br :: acc x)
                  else
                    let state, res = s.strategy { state ; env ; ext_ctx ; unfresh ;
                                                  term1 = br ; ty1 = ty ;
                                                  cstr = (prop, cstr) ; evars = evars' } in
                      match res with
                      | Success r -> (state, Some r, fun x -> mkRel 1 :: acc x)
                      | Fail | Identity -> (state, None, fun x -> lift 1 br :: acc x))
                (state, None, fun x -> []) brs
              in
                match found with
                | Some r when return_indep || is_rew_cast r.rew_prf ->
                  let ctxc = mkCase (EConstr.contract_case env (goalevars evars) (ci, (lift 1 p, rp), map_invert (lift 1) iv, lift 1 c, Array.of_list (List.rev (brs' c')))) in
                    state, Success (make_leibniz_proof env ctxc ty r)
                | Some _ | None -> state, c'
            else
              match try Some (fold_match env (goalevars evars) t) with Not_found -> None with
              | None -> state, c'
              | Some (sigma, cst, t') ->
                 let state, res = s.strategy { state ; env ; ext_ctx ; unfresh ;
                                        term1 = t' ; ty1 = ty ;
                                        cstr = (prop,cstr) ; evars = (sigma, cstrevars evars) } in
                let res =
                  match res with
                  | Success prf ->
                    Success { prf with
                      rew_from = t;
                      rew_to = unfold_match env (goalevars evars) cst prf.rew_to }
                  | x' -> c'
                in state, res
        in
        let res =
          match res with
          | Success r -> Success (coerce env (prop,cstr) r)
          | Fail | Identity -> res
        in state, res
      | _ -> state, Fail
  in { strategy = aux }

(** Requires transitivity of the rewrite step, if not a reduction.
    Not tail-recursive. *)

let transitivity state env ext_ctx unfresh cstr res next =
  let cstr = match cstr with
    | _, Some _ -> cstr
    | prop, None -> prop, get_opt_rew_rel res.rew_prf
  in
  let state, nextres =
    next.strategy { state; env; ext_ctx; unfresh; cstr;
                    term1 = res.rew_to;
                    ty1 = res.rew_car;
                    evars = res.rew_evars; }
  in
  let res =
    match nextres with
    | Fail -> Fail
    | Identity -> Success res
    | Success res' ->
      match res.rew_prf with
      | RewCast c -> Success { res' with rew_from = res.rew_from }
      | RewPrf (rew_rel, rew_prf) ->
        match res'.rew_prf with
        | RewCast _ -> Success { res with rew_to = res'.rew_to }
        | RewPrf (res'_rel, res'_prf) ->
          let prf = PrfTrans {
            car = res.rew_car; rel = rew_rel;
            lft = res.rew_from; mid = res'.rew_from; rgt = res'.rew_to;
            fst = rew_prf; snd = res'_prf
          } in
          Success { res' with rew_from = res.rew_from; rew_prf = RewPrf (res'_rel, prf) }
  in state, res

(** Rewriting strategies.

    Inspired by ELAN's rewriting strategies:
    http://citeseerx.ist.psu.edu/viewdoc/summary?doi=10.1.1.21.4049
*)

module Strategies =
  struct

    let fail : 'a pure_strategy =
      { strategy = fun { state } -> state, Fail }

    let id : 'a pure_strategy =
      { strategy = fun { state } -> state, Identity }

    let refl : 'a pure_strategy =
      { strategy =
        fun { state ; env ; ext_ctx ;
              term1 = t ; ty1 = ty ;
              cstr = (prop,cstr) ; evars } ->
        let evars, rel = match cstr with
          | None ->
            let mkr = if prop then PropGlobal.mk_relation else TypeGlobal.mk_relation in
            let evars, rty = mkr env evars ty in
              new_cstr_evar evars ext_ctx rty
          | Some r -> evars, r
        in
        let prf = PrfProperProxy { car = ty; rel = rel; trm = t } in
        let res = Success { rew_car = ty; rew_from = t; rew_to = t;
                               rew_prf = RewPrf (rel, prf); rew_evars = evars }
        in state, res
      }

    let progress (s : 'a pure_strategy) : 'a pure_strategy = { strategy =
      fun input ->
        let state, res = s.strategy input in
          match res with
          | Fail -> state, Fail
          | Identity -> state, Fail
          | Success r -> state, Success r
                                                             }

    let seq first snd : 'a pure_strategy = { strategy =
      fun ({ env ; ext_ctx ; unfresh ; cstr } as input) ->
        let state, res = first.strategy input in
          match res with
          | Fail -> state, Fail
          | Identity -> snd.strategy { input with state }
          | Success res -> transitivity state env ext_ctx unfresh cstr res snd
                                           }

    let seqs strs = List.fold_left seq id strs

    let choice fst snd : 'a pure_strategy = { strategy =
      fun input ->
        let state, res = fst.strategy input in
          match res with
          | Fail -> snd.strategy { input with state }
          | Identity | Success _ -> state, res
                                            }

    let choices strs = List.fold_left choice fail strs

    let try_ str : 'a pure_strategy = choice str id

    let check_interrupt str input =
      Control.check_for_interrupt ();
      str input

    let fix (f : 'a pure_strategy -> 'a pure_strategy) : 'a pure_strategy =
      let rec aux input = (f { strategy = fun input -> check_interrupt aux input }).strategy input in
      { strategy = aux }

    let fix_tac (f : 'a pure_strategy -> 'a pure_strategy Proofview.tactic) : 'a pure_strategy Proofview.tactic =
      let forward_def =
        (* The error below happens if you do
           [rewrite_strat (fix (fun s => rewrite_strat s None; s)) None]
        *)
        let err_msg = Pp.str "Rewrite strategy fixed-point variables cannot be executed by \"rewrite_strat\" inside of fix." in
        ref (fun _ -> user_err err_msg)
      in
      f {strategy = fun input -> check_interrupt !forward_def input} >>= fun f ->
      forward_def := f.strategy;
      Proofview.tclUNIT f

    let all_subterms (s : 'a pure_strategy) : 'a pure_strategy = subterm true default_flags s

    let one_subterm (s : 'a pure_strategy) : 'a pure_strategy = subterm false default_flags s

    let any (s : 'a pure_strategy) : 'a pure_strategy =
      fix (fun any -> try_ (seq s any))

    let repeat (s : 'a pure_strategy) : 'a pure_strategy =
      seq s (any s)

    let bottomup (s : 'a pure_strategy) : 'a pure_strategy =
      fix (fun s' -> seq (choice (progress (all_subterms s')) s) (try_ s'))

    let topdown (s : 'a pure_strategy) : 'a pure_strategy =
      fix (fun s' -> seq (choice s (progress (all_subterms s'))) (try_ s'))

    let innermost (s : 'a pure_strategy) : 'a pure_strategy =
      fix (fun ins -> choice (one_subterm ins) s)

    let outermost (s : 'a pure_strategy) : 'a pure_strategy =
      fix (fun out -> choice s (one_subterm out))

    let one_lemma c l2r by occs : strategy =
      apply_lemma l2r (general_rewrite_unif_flags ()) c by occs

    let lemmas cs : strategy =
      List.fold_left (fun tac (c, l2r, by) ->
          choice tac (apply_lemma l2r rewrite_unif_flags c by AllOccurrences)
        ) fail cs

    let matches p : unit pure_strategy =
      let strategy ({ env = env ; term1 = t ; ty1 = ty ; cstr = cstr ; evars = evars } as state) =
        if Constr_matching.is_matching env (goalevars evars) p t then
          state.state, Identity
        else state.state, Fail
      in
      { strategy }

    (* Produces the type [existsT (R : relation carrier), R lhs ?rhs] *)
    let make_tactic_goal env ext evars prop cstr carrier lhs =
      let open EConstr in
      let evars, rhs = new_cstr_evar evars ext carrier in
      let evars, rev =
        match cstr with
        | Some rel -> evars, rel
        | None ->
           let mkr = if prop then PropGlobal.mk_relation else TypeGlobal.mk_relation in
           let evars, rty = mkr env evars carrier in
           new_cstr_evar evars ext rty
      in
      evars, rev, rhs, applistc rev [lhs; rhs]

    let extract_proof env sigma rel prf =
      (* TODO: handle properly the cast case, it currently loses evars *)
(*       let open EConstr in *)
(*       let hd, args = decompose_app sigma prf in *)
(*       if is_lib_ref env sigma "core.eq.refl" hd then RewCast DEFAULTcast *)
(*       else *)
      RewPrf (rel, PrfExtern prf)

    let ltac1_tactic_call (tac : unit Proofview.tactic) : 'a pure_strategy =
      let strategy ({ env = env ; ext_ctx ; term1 = t ; ty1 = ty ; cstr = (prop, cstr) ; evars = evars } as state) =
        let evars, rev, rhsev, goalty = make_tactic_goal env ext_ctx evars prop cstr ty t in
        let entry, pv = Proofview.init (goalevars evars) [env, goalty] in
        let res =
          try Some (Proofview.apply ~name:(Id.of_string "rewrite")
                      ~poly:PolyFlags.default env tac pv)
          with Logic_monad.TacticFailure _ -> None in
        match res with
        | None -> state.state, Fail
        | Some (res, pv, _, _, _) ->
           let sigma = Proofview.return pv in
           let prf =
             match Proofview.partial_proof entry pv with
             | [c] -> extract_proof env sigma rev c
             | _ -> assert false
           in
           let rinfo = { rew_car = ty; rew_from = t; rew_to = rhsev;
                         rew_prf = prf; rew_evars = (sigma, cstrevars evars) } in
           state.state, Success rinfo
      in
      { strategy }

    let tactic_call (tac : env:Environ.env -> carrier:constr -> lhs:constr -> rel:constr option -> Result.t Proofview.tactic) : 'a pure_strategy =
      let strategy ({ env = env ; term1 = t ; ty1 = ty ; cstr = (prop, cstr) ; evars = evars } as state) =
        let sigma = goalevars evars in
        let entry, pv = Proofview.init sigma [] in
        let secenv = reset_with_named_context (Global.named_context_val ()) env in
        let (res, pv, _, _, _) =
          Proofview.apply ~name:(Id.of_string "rewrite")
                ~poly:PolyFlags.default secenv (tac ~env:env ~carrier:ty ~lhs:t ~rel:cstr) pv in
        match res with
        | Result.Identity -> state.state, Identity
        | Result.Fail -> state.state, Fail
        | Result.Success { rew_to; rew_prf; rew_rel } ->
           let sigma = Proofview.return pv in
           let sigma, _ = Typing.type_of env sigma rew_rel in
           let sigma = Typing.check env sigma rew_to ty in
           let sigma, prfty = Typing.checked_appvect env sigma rew_rel [| t; rew_to |] in
           let sigma = Typing.check env sigma rew_prf prfty in
           let rew_prf = extract_proof env sigma rew_rel rew_prf in
           let rinfo = { rew_car = ty; rew_from = t; rew_to; rew_prf;
                         rew_evars = (sigma, cstrevars evars) } in
           state.state, Success rinfo
      in
      { strategy }

    let inj_open hint = (); fun _env sigma ->
      let (ctx, lemma) = Autorewrite.RewRule.rew_lemma hint in
      (* XXX suspicious: the other refreshings of hint instances (autorewrite,
         hints, clenv) make the fresh levels flexible, not rigid *)
      let sigma, subst = Evd.fresh_sort_context_instance ~rigid:UnivRigid sigma ctx in
      let lemma = Vars.subst_univs_level_constr subst (EConstr.of_constr lemma) in
      (sigma, lemma)

    let old_hints (db : string) : strategy =
      let rules = Autorewrite.find_rewrites db in
        lemmas
          (List.map (fun hint -> (inj_open hint,
                                  Autorewrite.RewRule.rew_l2r hint,
                                  Autorewrite.RewRule.rew_tac hint
                                 )
                    ) rules)

    let hints (db : string) : strategy = { strategy =
      fun ({ term1 = t; env } as input) ->
      let t = EConstr.Unsafe.to_constr t in
      let rules = Autorewrite.find_matches env db t in
      let lemma hint = (inj_open hint,
                        Autorewrite.RewRule.rew_l2r hint,
                        Autorewrite.RewRule.rew_tac hint
                       ) in
      let lems = List.map lemma rules in
      (lemmas lems).strategy input
                                                 }

    let reduce (r : Redexpr.red_expr) : 'a pure_strategy = { strategy =
        fun { state = state ; env = env ; term1 = t ; ty1 = ty ; cstr = cstr ; evars = evars } ->
          let rfn, ckind = Redexpr.reduction_of_red_expr env r in
          let sigma = goalevars evars in
          let (sigma, t') = rfn env sigma t in
            if Termops.eq_constr env sigma t' t then
              state, Identity
            else
              state, Success { rew_car = ty; rew_from = t; rew_to = t';
                               rew_prf = RewCast ckind;
                               rew_evars = sigma, cstrevars evars }
                                                           }

    let run_fold_in env evars c term typ =
      let unfolded = match Tacred.red_product env (goalevars evars) c with
        | None -> user_err Pp.(str "fold: the term is not unfoldable!")
        | Some c -> c
      in try
        let _, sigma = Unification.w_unify env (goalevars evars) CONV ~flags:(Unification.elim_flags ()) unfolded term in
        let c' = Reductionops.nf_evar sigma c in
        Success { rew_car = typ; rew_from = term; rew_to = c';
                         rew_prf = RewCast DEFAULTcast;
                         rew_evars = (sigma, cstrevars evars) }
      with e when CErrors.noncritical e -> Fail

    let fold (c : Evd.econstr) : 'a pure_strategy =
      { strategy = fun { state ; env ; term1 = t ; ty1 = ty ; cstr ; evars } ->
            state, run_fold_in env evars c t ty
      }

    let fold_glob c : 'a pure_strategy =
      { strategy = fun { state ; env ; term1 = t ; ty1 = ty ; cstr ; evars } ->
            let sigma, c = Pretyping.understand_tcc env (goalevars evars) c in
            state, run_fold_in env (sigma, cstrevars evars) c t ty
      }

    let with_env f =
      { strategy = fun ({ state = (); env; evars } as input) ->
            let sigma, s = f env (goalevars evars) in
            s.strategy { input with evars = (sigma, cstrevars evars) } }
end

(** The strategy for a single rewrite, dealing with occurrences. *)

(** A dummy initial clauseenv to avoid generating initial evars before
    even finding a first application of the rewriting lemma, in setoid_rewrite
    mode *)

let rewrite_with l2r flags c occs : strategy = { strategy =
  fun ({ state = () } as input) ->
    let cache = ref [] in
    let interp env ext sigma =
      let hit (env', ext', sigma', _) = env' == env && ext' == ext && sigma' == sigma in
      match !cache with
      | (_, _, _, ans as e) :: _ when hit e -> ans
      | [e1; (_, _, _, ans as e2)] when hit e2 -> cache := [e2; e1]; ans
      | l ->
        let sigma', cbl = c env sigma in
        let ans = decompose_applied_relation env ext sigma' cbl in
        let prev = match l with [] -> [] | e :: _ -> [e] in
        cache := (env, ext, sigma, ans) :: prev;
        ans
    in
    let unify env ext (sigma, cstrs) t =
      let sigma, rew = interp env ext sigma in
      unify_eqn rew l2r flags env (sigma, cstrs) None t
    in
    let app = apply_rule unify in
    let strat =
      Strategies.fix (fun aux ->
        Strategies.choice (Strategies.progress app) (subterm true default_flags aux))
    in
    let occs, res = strat.strategy { input with state = initialize_occurrence_counter occs } in
    check_used_occurrences occs;
    ((), res)
                                               }

let apply_strategy (s : strategy) env ext_ctx unfresh concl (prop, cstr) evars =
  let evars, ty = get_type_of_refresh env evars concl in
  let _, res = s.strategy { state = () ; env ; ext_ctx ; unfresh ;
                            term1 = concl ; ty1 = ty ;
                            cstr = (prop, Some cstr) ; evars } in
  res

let solve_constraints env (evars,cstrs) =
  let oldtcs = Evd.get_typeclass_evars evars in
  let evars' = Evd.set_typeclass_evars evars cstrs in
  let evars' = TC.resolve_typeclasses env ~filter:TC.all_evars ~fail:true evars' in
  Evd.set_typeclass_evars evars' oldtcs

exception RewriteFailure of Environ.env * Evd.evar_map * pretype_error

type result = (evar_map * constr option * types) option option

exception UnsolvedConstraints of Environ.env * evar_map * Evar.t

let () = CErrors.register_handler begin function
| UnsolvedConstraints (env, evars, ev) ->
  Some (str "Unsolved constraint remaining: " ++ spc () ++
    Termops.pr_evar_info env evars (Evd.find_undefined evars ev) ++ str ".")
| _ -> None
end

let cl_rewrite_clause_aux abs strat env sigma concl is_hyp : result =
  let sort = Retyping.get_sort_of env sigma concl in
  let evdref = ref sigma in
  let evars = (!evdref, Evar.Set.empty) in
  let evars, cstr =
    let prop, (evars, arrow) =
      if ESorts.is_prop sigma sort then true, app_poly_sort true env evars impl [||]
      else false, app_poly_sort false env evars TypeGlobal.arrow [||]
    in
    match is_hyp with
    | None ->
      let evars, t = poly_inverse prop env evars (mkSort sort) arrow in
      evars, (prop, t)
    | Some _ -> evars, (prop, arrow)
  in
  let ext = Evarutil.ext_named_context_of_env env (goalevars evars) in
  let eq = apply_strategy strat env ext Id.Set.empty concl cstr evars in
  match eq with
  | Fail -> None
  | Identity -> Some None
  | Success res ->
    let is_prop = Sorts.is_prop @@ ESorts.kind (fst res.rew_evars) sort in
    let evars = match res.rew_prf with
    | RewCast _ -> evars
    | RewPrf _ -> res.rew_evars
    in
    let evars, abs = match abs with
    | None -> evars, None
    | Some p ->
      let evars, p = eval_proof env ext evars is_prop p in
      let ty = Retyping.get_type_of env (goalevars evars) p in
      evars, Some (p, ty)
    in
    let evars, prf = match res.rew_prf with
    | RewCast c -> evars, None
    | RewPrf (rel, p) ->
      let penv = match abs with
      | None -> env
      | Some (_, ty) -> push_rel (LocalAssum (make_annot (Name (Id.of_string "lemma")) ERelevance.relevant, ty)) env
      in
      let evars, p = eval_proof penv ext evars is_prop p in
      evars, Some p
    in
    let (_, cstrs) = evars in
    let evars = solve_constraints env evars in
    let iter ev = if not (Evd.is_defined evars ev) then raise (UnsolvedConstraints (env, evars, ev)) in
    let () = Evar.Set.iter iter cstrs in
    let newt = res.rew_to in
    let evars, res = match prf with
      | None -> evars, None
      | Some p ->
        (* if abs is [Some t] with t : T, [p] lives in an extended rel context Γ, x : T *)
        let evars, term =
          match abs with
          | None -> evars, p
          | Some (t, ty) ->
            Typing.checked_appvect env evars (mkLambda (make_annot (Name (Id.of_string "lemma")) ERelevance.relevant, ty, p)) [| t |]
        in
        let evars, proof = match is_hyp with
          | None -> evars, term
          | Some id ->
            let evars, proof = Typing.checked_appvect env evars term [| mkVar id |] in
            let j = Environ.make_judge proof (Retyping.get_type_of env evars proof) in
            let evars = Typing.check_actual_type env evars j newt in
            evars, proof
        in
        evars, Some proof
    in
    Some (Some (evars, res, newt))

let assert_replacing id newt tac =
  let prf = Tactics.assert_after_replacing id newt in
  Proofview.tclTHEN prf (Proofview.tclFOCUS 2 2 tac)

let newfail n s =
  let info = Exninfo.reify () in
  Proofview.tclZERO ~info (Tacticals.FailError (n, lazy s))

let cl_rewrite_clause_newtac ?origsigma ~progress abs strat clause =
  let open Proofview.Notations in
  (* For compatibility *)
  let beta = Tactics.reduct_in_concl ~cast:false ~check:false
      (Reductionops.nf_betaiota, DEFAULTcast)
  in
  let beta_hyp id = Tactics.reduct_in_hyp ~check:false ~reorder:false Reductionops.nf_betaiota (id, InHyp) in
  let treat sigma res state =
    match res with
    | None -> newfail 0 (str "Nothing to rewrite")
    | Some None ->
      if progress
      then newfail 0 (str"Failed to progress")
      else Proofview.tclUNIT ()
    | Some (Some res) ->
        let (undef, prf, newt) = res in
        let fold ev _ accu = if Evd.mem sigma ev then accu else ev :: accu in
        let gls = List.rev (Evd.fold_undefined fold undef []) in
        let gls = List.map (fun gl -> Proofview.goal_with_state gl state) gls in
          match clause, prf with
        | Some id, Some p ->
            let tac = tclTHENLIST [
              Refine.refine ~typecheck:false (fun h -> (h,p));
              Proofview.Unsafe.tclNEWGOALS gls;
            ] in
            Proofview.Unsafe.tclEVARS undef <*>
            tclTHENFIRST (assert_replacing id newt tac) (beta_hyp id)
        | Some id, None ->
            Proofview.Unsafe.tclEVARS undef <*>
            convert_hyp ~check:false ~reorder:false (LocalAssum (make_annot id ERelevance.relevant, newt)) <*>
            beta_hyp id
        | None, Some p ->
            Proofview.Unsafe.tclEVARS undef <*>
            Proofview.Goal.enter begin fun gl ->
            let env = Proofview.Goal.env gl in
            let concl = Proofview.Goal.concl gl in
            let make = begin fun sigma ->
              let (sigma, ev) = Evarutil.new_evar env sigma newt in
              let sigma, c = Typing.checked_appvect env sigma p [| ev |] in
              let j = Environ.make_judge c (Retyping.get_type_of env sigma c) in
              let sigma = Typing.check_actual_type env sigma j concl in
              (sigma, c)
            end in
            Refine.refine ~typecheck:false make <*> Proofview.Unsafe.tclNEWGOALS gls
            end
        | None, None ->
            Proofview.Unsafe.tclEVARS undef <*>
            convert_concl ~cast:false ~check:false newt DEFAULTcast
  in
  Proofview.Goal.enter begin fun gl ->
    let concl = Proofview.Goal.concl gl in
    let env = Proofview.Goal.env gl in
    let state = Proofview.Goal.state gl in
    let sigma = Proofview.Goal.sigma gl in
    let ty = match clause with
    | None -> concl
    | Some id -> EConstr.of_constr (Environ.named_type id env)
    in
    let env = match clause with
    | None -> env
    | Some id ->
      (* Only consider variables not depending on [id] *)
      let ctx = named_context_of_val_with_status @@ named_context_val env in
      let exception Occur in
      let occur ids c =
        let rec occur c = match EConstr.kind sigma c with
        | Evar _ -> ()
        | _ ->
          match EConstr.destRef sigma c with
          | gr, _ -> if not (Id.Set.is_empty (Id.Set.inter ids (vars_of_global env gr))) then raise Occur
          | exception DestKO -> EConstr.iter sigma occur c
        in
        try occur c; false with Occur -> true
      in
      let filter (_, decl as d) (nctx, ids) =
        if Named.Declaration.exists (occur ids) decl then (nctx, Id.Set.add (Named.Declaration.get_id decl) ids)
        else (d :: nctx, ids)
      in
      let nctx, _ = List.fold_right filter ctx ([], Id.Set.singleton id) in
      Environ.reset_with_named_context (val_of_named_context nctx) env
    in
    try
      let res = cl_rewrite_clause_aux abs strat env sigma ty clause in
      let sigma = match origsigma with None -> sigma | Some sigma -> sigma in
      treat sigma res state <*>
      (* For compatibility *)
      beta <*> Proofview.shelve_unifiable
    with
    | PretypeError (env, evd, (UnsatisfiableConstraints _ as e)) ->
      if do_rewrite_output_constraints () then
        let fold ev _ accu = ev :: accu in
        let gls = List.rev (Evd.fold_undefined fold evd []) in
        let gls = List.map (fun gl -> Proofview.goal_with_state gl state) gls in
         Proofview.Unsafe.tclEVARS evd <*> Proofview.Unsafe.tclNEWGOALS gls
      else raise (RewriteFailure (env, evd, e))
  end

let tactic_init_rewrite () =
  try init_rewrite (); Proofview.tclUNIT ()
  with e when CErrors.noncritical e ->
    let _, info = Exninfo.capture e in
    Tacticals.tclFAIL ~info (str"Setoid library not loaded")

let cl_rewrite_clause_strat progress strat clause =
  tactic_init_rewrite () <*>
  (if progress then Proofview.tclPROGRESS else fun x -> x)
   (Proofview.tclOR
      (cl_rewrite_clause_newtac ~progress None strat clause)
      (fun (e, info) -> match e with
       | Tacticals.FailError (n, pp) ->
         tclFAILn ~info n (str"setoid rewrite failed: " ++ Lazy.force pp)
       | e ->
         Proofview.tclZERO ~info e))

(** Setoid rewriting when called with "setoid_rewrite" *)
let cl_rewrite_clause l left2right occs clause =
  let strat = rewrite_with left2right (general_rewrite_unif_flags ()) l occs in
    cl_rewrite_clause_strat true strat clause

(** Setoid rewriting when called with "rewrite_strat" *)
let cl_rewrite_clause_strat strat clause =
  cl_rewrite_clause_strat false strat clause

let proper_projection env sigma r ty =
  let rel_vect n m = Array.init m (fun i -> mkRel(n+m-i)) in
  let ctx, inst = decompose_prod_decls sigma ty in
  let mor, args = destApp sigma inst in
  let instarg = mkApp (r, rel_vect 0 (List.length ctx)) in
  let sigma, proj = Evd.fresh_global env sigma (PropGlobal.proper_proj ()) in
  let app = mkApp (proj,
                  Array.append args [| instarg |]) in
  sigma, it_mkLambda_or_LetIn app ctx

let build_morphism_signature env sigma m =
  let m,ctx = Constrintern.interp_constr env sigma m in
  let sigma = Evd.from_ustate ctx in
  let t = Retyping.get_type_of env sigma m in
  let cstrs =
    let rec aux t =
      match EConstr.kind sigma t with
        | Prod (na, a, b) ->
            None :: aux b
        | _ -> []
    in aux t
  in
  let ext = Evarutil.ext_named_context_of_env env sigma in
  let evars, t', sig_, cstrs =
    PropGlobal.build_signature (sigma, Evar.Set.empty) env ext t cstrs None in
  let evd = ref evars in
  let _ = List.iter
    (fun (ty, rel) ->
      Option.iter (fun rel ->
        let default = e_app_poly env evd default_relation [| ty; rel |] in
        let evd', t = new_cstr_evar !evd ext default in
        evd := evd')
        rel)
    cstrs
  in
  let morph = e_app_poly env evd PropGlobal.proper_type [| t; sig_; m |] in
  let evd = solve_constraints env !evd in
  evd, morph

let default_morphism env sigma sign m =
  let t = Retyping.get_type_of env sigma m in
  let ext = Evarutil.ext_named_context_of_env env sigma in
  let sigma, _, sign, cstrs =
    PropGlobal.build_signature (sigma, Evar.Set.empty) env ext t (fst sign) (snd sign)
  in
  let sigma, morph = app_poly_check env sigma PropGlobal.proper_type [| t; sign; m |] in
  let sigma, mor = Class_tactics.resolve_one_typeclass env (goalevars sigma) morph in
  let sigma, proj = proper_projection env sigma mor morph in
  sigma, mor, proj

(** Bind to "rewrite" too *)

(* Find a subterm which matches the pattern to rewrite for "rewrite" *)
let unification_rewrite l2r c1 c2 sigma prf car rel where but env =
  let ((_, sigma), c') =
    try
      (* ~flags:(false,true) to allow to mark occurrences that must not be
         rewritten simply by replacing them with let-defined definitions
         in the context *)
      Unification.w_unify_to_subterm ?where
       ~flags:rewrite_unif_flags
        env sigma ((if l2r then c1 else c2),but)
    with
    | ex when Pretype_errors.precatchable_exception ex ->
        (* ~flags:(true,true) to make Ring work (since it really
           exploits conversion) *)
      Unification.w_unify_to_subterm ?where
        ~flags:rewrite_conv_unif_flags
        env sigma ((if l2r then c1 else c2),but)
  in
  let nf c = Reductionops.nf_evar sigma c in
  let c1 = if l2r then nf c' else nf c1
  and c2 = if l2r then nf c2 else nf c'
  and car = nf car and rel = nf rel in
  let sort = sort_of_rel env sigma but in
  prf, sigma, (car, rel, c1, c2), Sorts.is_prop sort

let get_hyp gl (c,l) clause l2r =
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  let concl = Proofview.Goal.concl gl in
  let ext = Evarutil.ext_named_context_of_env env sigma in
  let sigma, hi = decompose_applied_relation env ext sigma (c, l) in
  let but = match clause with
    | Some id -> Tacmach.pf_get_hyp_typ id gl
    | None -> Reductionops.nf_evar sigma concl
  in
  let (_, sigma, (_, _, c1, c2), _ as ans) =
    unification_rewrite l2r hi.c1 hi.c2 sigma hi.prf hi.car hi.rel clause but env
  in
  let is_ground c = not (Unification.occur_meta_or_undefined_evar sigma c) in
  let pat = if l2r then c1 else c2 in
  let ground_pattern = if is_ground pat && is_ground but then Some pat else None in
  ans, ground_pattern

let general_rewrite_flags ground_pattern =
  { under_lambdas = false; on_morphisms = true; ground_pattern }

(** Setoid rewriting when called with "rewrite" *)
let general_s_rewrite cl l2r occs (c,l) ~new_goals =
  Proofview.Goal.enter begin fun gl ->
  let (abs, evd, res, sort), ground_pattern = get_hyp gl (c,l) cl l2r in
  let flags = general_rewrite_flags ground_pattern in
  let ground = Option.has_some ground_pattern in
  let unify env _ evars t = unify_abs ~ground res l2r sort env evars t in
  let app = apply_rule unify in
  let recstrat aux = Strategies.choice app (subterm true flags aux) in
  let substrat = Strategies.fix recstrat in
  let strat = { strategy = fun ({ state = () } as input) ->
    let occs, res = substrat.strategy { input with state = initialize_occurrence_counter occs } in
    check_used_occurrences occs;
    (), res
              }
  in
  let origsigma = Proofview.Goal.sigma gl in
  tactic_init_rewrite () <*>
    Proofview.tclOR
      (tclPROGRESS
        (tclTHEN
           (Proofview.Unsafe.tclEVARS evd)
            (cl_rewrite_clause_newtac ~progress:true (Some abs) ~origsigma strat cl)))
    (fun (e, info) -> match e with
    | e -> Proofview.tclZERO ~info e)
  end

let _ = Hook.set Equality.general_setoid_rewrite_clause general_s_rewrite

(** [setoid_]{reflexivity,symmetry,transitivity} tactics *)

exception RelationNotDeclared of Environ.env * Evd.evar_map * string * EConstr.types

let () = CErrors.register_handler begin function
| RelationNotDeclared (env, sigma, ty, concl) ->
  let rel, _, _, _, _, _ = decompose_app_rel_error env sigma concl in
  Some (str" The relation " ++ Printer.pr_econstr_env env sigma rel ++ str" is not a declared " ++
    str ty ++ str" relation. Maybe you need to require the Corelib.Classes.RelationClasses library")
| _ -> None
end

let not_declared ~info env sigma ty concl =
  Proofview.tclZERO ~info (RelationNotDeclared (env, sigma, ty, concl))

let setoid_proof ty fn fallback =
  Proofview.Goal.enter begin fun gl ->
    let env = Proofview.Goal.env gl in
    let sigma = Proofview.Goal.sigma gl in
    let concl = Proofview.Goal.concl gl in
    Proofview.tclORELSE
      begin
        try
          let rel, ty1, ty2, concl, _, _ = decompose_app_rel_error env sigma concl in
          let (sigma, t) = Typing.type_of env sigma rel in
          let car = snd (List.hd (fst (Reductionops.whd_decompose_prod env sigma t))) in
          (try init_relation_classes () with e when CErrors.noncritical e -> raise Not_found);
          fn env sigma car rel
        with e when CErrors.noncritical e ->
          (* XXX what is the right test here as to whether e can be converted ? *)
          let e, info = Exninfo.capture e in
          Proofview.tclZERO ~info e
      end
      begin function
        | e ->
            Proofview.tclORELSE
              fallback
              begin function (e', info) -> match e' with
                | Hipattern.NoEquationFound ->
                    begin match e with
                    | (Not_found, _) -> not_declared ~info env sigma ty concl
                    | (e, info) ->
                      Proofview.tclZERO ~info e
                    end
                | e' -> Proofview.tclZERO ~info e'
              end
      end
  end

let tac_open ((evm,_), c) tac =
    (tclTHEN (Proofview.Unsafe.tclEVARS evm) (tac c))

let poly_proof getp gett env evm car rel =
  if Sorts.is_prop (sort_of_rel env evm rel) then
    getp env (evm,Evar.Set.empty) car rel
  else gett env (evm,Evar.Set.empty) car rel

let setoid_reflexivity =
  setoid_proof "reflexive"
    (fun env evm car rel ->
     tac_open (poly_proof PropGlobal.get_reflexive_proof
                          TypeGlobal.get_reflexive_proof
                          env evm car rel)
              (fun c -> tclCOMPLETE (apply c)))
    (reflexivity_red true)

let setoid_symmetry =
  setoid_proof "symmetric"
    (fun env evm car rel ->
      tac_open
        (poly_proof PropGlobal.get_symmetric_proof TypeGlobal.get_symmetric_proof
           env evm car rel)
        (fun c -> apply c))
    (symmetry_red true)

let setoid_transitivity c =
  setoid_proof "transitive"
    (fun env evm car rel ->
      tac_open (poly_proof PropGlobal.get_transitive_proof TypeGlobal.get_transitive_proof
           env evm car rel)
        (fun proof -> match c with
        | None -> eapply proof
        | Some c -> apply_with_bindings (proof,ImplicitBindings [ c ])))
    (transitivity_red true c)

let setoid_symmetry_in id =
  Proofview.Goal.enter begin fun gl ->
  let env = Proofview.Goal.env gl in
  let sigma = Proofview.Goal.sigma gl in
  let ctype = Retyping.get_type_of env sigma (mkVar id) in
  let binders,concl = decompose_prod_decls sigma ctype in
  let (equiv, args) = decompose_app_list sigma concl in
  let rec split_last_two = function
    | [c1;c2] -> [],(c1, c2)
    | x::y::z -> let l,res = split_last_two (y::z) in x::l, res
    | _ -> user_err Pp.(str "Cannot find an equivalence relation to rewrite.")
  in
  let others,(c1,c2) = split_last_two args in
  let he,c1,c2 =  mkApp (equiv, Array.of_list others),c1,c2 in
  let new_hyp' =  mkApp (he, [| c2 ; c1 |]) in
  let new_hyp = it_mkProd_or_LetIn new_hyp'  binders in
    (tclTHENLAST
      (Tactics.assert_after_replacing id new_hyp)
      (tclTHENLIST [ intros; setoid_symmetry; apply (mkVar id); Tactics.assumption ]))
  end

let _ = Hook.set Tactics.setoid_reflexivity setoid_reflexivity
let _ = Hook.set Tactics.setoid_symmetry setoid_symmetry
let _ = Hook.set Tactics.setoid_symmetry_in setoid_symmetry_in
let _ = Hook.set Tactics.setoid_transitivity setoid_transitivity

let get_lemma_proof f env evm x y =
  let (evm, _), c = f env (evm,Evar.Set.empty) x y in
    evm, c

let get_reflexive_proof =
  get_lemma_proof PropGlobal.get_reflexive_proof

let get_symmetric_proof =
  get_lemma_proof PropGlobal.get_symmetric_proof

let get_transitive_proof =
  get_lemma_proof PropGlobal.get_transitive_proof

module Internal =
struct

  let build_signature env sigma m cstr finalcstr =
    let evars = (sigma, Evar.Set.empty) in
    let ext = Evarutil.ext_named_context_of_env env sigma in
    let ((sigma, _), _, sig_, cstr) = PropGlobal.build_signature evars env ext m cstr finalcstr in
    sigma, sig_, cstr

  let build_morphism_signature = build_morphism_signature

  let default_morphism = default_morphism

end
