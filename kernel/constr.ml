(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* File initially created by Gérard Huet and Thierry Coquand in 1984 *)
(* Extension to inductive constructions by Christine Paulin for Coq V5.6 *)
(* Extension to mutual inductive constructions by Christine Paulin for
   Coq V5.10.2 *)
(* Extension to co-inductive constructions by Eduardo Gimenez *)
(* Optimization of substitution functions by Chet Murthy *)
(* Optimization of lifting functions by Bruno Barras, Mar 1997 *)
(* Hash-consing by Bruno Barras in Feb 1998 *)
(* Restructuration of Coq of the type-checking kernel by Jean-Christophe
   Filliâtre, 1999 *)
(* Abstraction of the syntax of terms and iterators by Hugo Herbelin, 2000 *)
(* Cleaning and lightening of the kernel by Bruno Barras, Nov 2001 *)

(* This file defines the internal syntax of the Calculus of
   Inductive Constructions (CIC) terms together with constructors,
   destructors, iterators and basic functions *)

open Util
open Names
open UVars
open Context

type existential_key = Evar.t
type metavariable = int

(* This defines the strategy to use for verifiying a Cast *)
type cast_kind = VMcast | NATIVEcast | DEFAULTcast

(* This defines Cases annotations *)
type case_style = LetStyle | IfStyle | LetPatternStyle | MatchStyle
type case_printing =
  { style     : case_style }

(* INVARIANT:
 * - Array.length ci_cstr_ndecls = Array.length ci_cstr_nargs
 * - forall (i : 0 .. pred (Array.length ci_cstr_ndecls)),
 *          ci_cstr_ndecls.(i) >= ci_cstr_nargs.(i)
 *)
type case_info =
  { ci_ind        : inductive;      (* inductive type to which belongs the value that is being matched *)
    ci_npar       : int;            (* number of parameters of the above inductive type *)
    ci_cstr_ndecls : int array;     (* For each constructor, the corresponding integer determines
                                       the number of values that can be bound in a match-construct.
                                       NOTE: parameters of the inductive type are therefore excluded from the count *)
    ci_cstr_nargs : int array;      (* for each constructor, the corresponding integers determines
                                       the number of values that can be applied to the constructor,
                                       in addition to the parameters of the related inductive type
                                       NOTE: "lets" are therefore excluded from the count
                                       NOTE: parameters of the inductive type are also excluded from the count *)
    ci_pp_info    : case_printing   (* not interpreted by the kernel *)
  }

(********************************************************************)
(*       Constructions as implemented                               *)
(********************************************************************)

(* [constr array] is an instance matching definitional [named_context] in
   the same order (i.e. last argument first) *)
type 'constr pexistential = existential_key * 'constr SList.t
type ('constr, 'types, 'r) prec_declaration =
    (Name.t,'r) pbinder_annot array * 'types array * 'constr array
type ('constr, 'types, 'r) pfixpoint =
    (int array * int) * ('constr, 'types, 'r) prec_declaration
type ('constr, 'types, 'r) pcofixpoint =
    int * ('constr, 'types, 'r) prec_declaration
type 'a puniverses = 'a UVars.puniverses
type pconstant = Constant.t puniverses
type pinductive = inductive puniverses
type pconstructor = constructor puniverses

type 'constr pcase_invert =
  | NoInvert
  | CaseInvert of { indices : 'constr array }

type ('constr,'r) pcase_branch = (Name.t,'r) Context.pbinder_annot array * 'constr
type ('types,'r) pcase_return = ((Name.t,'r) Context.pbinder_annot array * 'types) * 'r

type ('constr, 'types, 'univs, 'r) pcase =
  case_info * 'univs * 'constr array * ('types,'r) pcase_return * 'constr pcase_invert * 'constr * ('constr, 'r) pcase_branch array

(* [Var] is used for named variables and [Rel] for variables as
   de Bruijn indices. *)
type ('constr, 'types, 'sort, 'univs, 'r) kind_of_term =
  | Rel       of int
  | Var       of Id.t
  | Meta      of metavariable
  | Evar      of 'constr pexistential
  | Sort      of 'sort
  | Cast      of 'constr * cast_kind * 'types
  | Prod      of (Name.t,'r) pbinder_annot * 'types * 'types
  | Lambda    of (Name.t,'r) pbinder_annot * 'types * 'constr
  | LetIn     of (Name.t,'r) pbinder_annot * 'constr * 'types * 'constr
  | App       of 'constr * 'constr array
  | Const     of (Constant.t * 'univs)
  | Ind       of (inductive * 'univs)
  | Construct of (constructor * 'univs)
  | Case      of case_info * 'univs * 'constr array * ('types,'r) pcase_return * 'constr pcase_invert * 'constr * ('constr,'r) pcase_branch array
  | Fix       of ('constr, 'types, 'r) pfixpoint
  | CoFix     of ('constr, 'types, 'r) pcofixpoint
  | Proj      of Projection.t * 'r * 'constr
  | Int       of Uint63.t
  | Float     of Float64.t
  | String    of Pstring.t
  | Array     of 'univs * 'constr array * 'constr * 'types

module Wrap =
struct
type summary = int

(* The nodes of terms: the constructors of [kind_of_term] with the stored
   summary as an additional first field.  [kind] converts a node to its view. *)
type ('constr, 'types, 'sort, 'univs, 'r) t =
  | Rel       of { summary : summary; index : int }
  | Var       of { summary : summary; id : Id.t }
  | Meta      of { summary : summary; meta : metavariable }
  | Evar      of { summary : summary; evar : 'constr pexistential }
  | Sort      of { summary : summary; sort : 'sort }
  | Cast      of { summary : summary; term : 'constr; kind : cast_kind; typ : 'types }
  | Prod      of {
      summary : summary;
      binder : (Name.t,'r) pbinder_annot;
      typ : 'types;
      body : 'types;
    }
  | Lambda    of {
      summary : summary;
      binder : (Name.t,'r) pbinder_annot;
      typ : 'types;
      body : 'constr;
    }
  | LetIn     of {
      summary : summary;
      binder : (Name.t,'r) pbinder_annot;
      value : 'constr;
      typ : 'types;
      body : 'constr;
    }
  | App       of { summary : summary; head : 'constr; args : 'constr array }
  | Const     of { summary : summary; constant : (Constant.t * 'univs) }
  | Ind       of { summary : summary; inductive : (inductive * 'univs) }
  | Construct of { summary : summary; constructor : (constructor * 'univs) }
  | Case      of {
      summary : summary;
      info : case_info;
      instance : 'univs;
      params : 'constr array;
      predicate : ('types,'r) pcase_return;
      invert : 'constr pcase_invert;
      scrutinee : 'constr;
      branches : ('constr,'r) pcase_branch array;
    }
  | Fix       of { summary : summary; fix : ('constr, 'types, 'r) pfixpoint }
  | CoFix     of { summary : summary; cofix : ('constr, 'types, 'r) pcofixpoint }
  | Proj      of { summary : summary; proj : Projection.t; relevance : 'r; term : 'constr }
  | Int       of { summary : summary; value : Uint63.t }
  | Float     of { summary : summary; value : Float64.t }
  | String    of { summary : summary; value : Pstring.t }
  | Array     of {
      summary : summary;
      instance : 'univs;
      values : 'constr array;
      default : 'constr;
      typ : 'types;
    }
end

(* constr is the fixpoint of the previous type. *)
type t = T of (t, t, Sorts.t, Instance.t, Sorts.relevance) Wrap.t [@@unboxed]
type constr = t
type types = constr

type closedn_status = Closed | Open | Unknown

type existential = existential_key * constr SList.t

type case_invert = constr pcase_invert
type case_return = (types,Sorts.relevance) pcase_return
type case_branch = (constr,Sorts.relevance) pcase_branch
type case = (constr, types, Instance.t, Sorts.relevance) pcase
type rec_declaration = (constr, types, Sorts.relevance) prec_declaration
type fixpoint = (constr, types, Sorts.relevance) pfixpoint
type cofixpoint = (constr, types, Sorts.relevance) pcofixpoint
type 'a binder_annot = ('a,Sorts.relevance) Context.pbinder_annot

(************************************************************************)
(*    kind_of_term = constructions as seen by the user                 *)
(************************************************************************)

module View :
sig
  val stored_hash : t -> int
  val wrap : (t, t, Sorts.t, Instance.t, Sorts.relevance) kind_of_term -> (t, t, Sorts.t, Instance.t, Sorts.relevance) Wrap.t
  val may_have_evar : t -> bool
  val may_have_meta : t -> bool
  val may_have_univ : t -> bool
  val may_have_var : t -> bool
  val may_have_proj : t -> bool
  val may_have_const : t -> bool
  val const_buckets : t -> int
  val may_have_ind : t -> bool
  val may_have_construct : t -> bool
  val is_closed_normal : t -> bool
  val no_redex : t -> bool
  val closedn_status : int -> t -> closedn_status
  val definitely_closedn : int -> t -> bool
  val max_rel : t -> int
  val hash : t -> int
  val hash_differs : t -> t -> bool
  val hash_differs_noevar : t -> t -> bool
  val hash_differs_noevar_noproj : t -> t -> bool
end =
struct

open Hashset.Combine

let[@inline always] stored_hash (T k) = match k with
| Wrap.Rel { summary; _ }
| Wrap.Var { summary; _ }
| Wrap.Meta { summary; _ }
| Wrap.Evar { summary; _ }
| Wrap.Sort { summary; _ }
| Wrap.Cast { summary; _ }
| Wrap.Prod { summary; _ }
| Wrap.Lambda { summary; _ }
| Wrap.LetIn { summary; _ }
| Wrap.App { summary; _ }
| Wrap.Const { summary; _ }
| Wrap.Ind { summary; _ }
| Wrap.Construct { summary; _ }
| Wrap.Case { summary; _ }
| Wrap.Fix { summary; _ }
| Wrap.CoFix { summary; _ }
| Wrap.Proj { summary; _ }
| Wrap.Int { summary; _ }
| Wrap.Float { summary; _ }
| Wrap.String { summary; _ }
| Wrap.Array { summary; _ } -> summary

(* Bits 16 to 29 of the stored word, above the hash, cache a conservative
   syntactic summary.  The low seven encode the relative binder bound: the
   low six bits are a lower bound and the high bit means that the actual
   bound may be greater.  The
   remaining seven bits record the occurrence of, respectively: an Evar; a
   Meta; anything a universe, sort or relevance substitution could act on (a
   non-empty instance, a sort other than SProp, Prop and Set, a relevance
   variable); a Var; a primitive projection node; a node that beta, iota or
   zeta reduction acts on or that reduction machines drop (a Lambda in head
   position of an application, a Fix applied to a constructor-headed
   recursive argument, a Case or Proj on a constructor- or cofix-headed
   term, a Case with inversion data, a LetIn or a Cast); a constant. *)
let rel_bound_bits = 6
(* Position of the bound inside the summary, and its extracted form. *)
let rb_shift = 4
(* Values below [rb_unknown] are the exact greatest free index; [rb_unknown]
   itself makes no claim. *)
let rb_unknown = (1 lsl rel_bound_bits) - 1
let rel_bound_mask = rb_unknown lsl rb_shift
let may_have_evar_bit = 1 lsl 10
let may_have_meta_bit = 1 lsl 11
let may_have_univ_bit = 1 lsl 12
let may_have_var_bit = 1 lsl 13
let may_have_proj_bit = 1 lsl 14
let may_reduce_bit = 1 lsl 15
(* A constant.  Together with the other bits this tells closed terms that are
   normal for every reduction strategy in every environment, e.g. numerals. *)
(* Four buckets, by the canonical hash of the constant. *)
let may_have_const_bit = 0xF
let may_have_ind_bit = 1 lsl 16
let may_have_construct_bit = 1 lsl 17
let syntactic_flag_mask =
  may_have_ind_bit lor may_have_construct_bit lor
  may_have_evar_bit lor may_have_meta_bit lor may_have_univ_bit
  lor may_have_var_bit lor may_have_proj_bit lor may_reduce_bit
  lor may_have_const_bit
let summary_mask = rel_bound_mask lor syntactic_flag_mask
let summary_shift = 12
let semantic_hash_mask = (1 lsl 12) - 1

let[@inline] pack h summary =
  assert (summary land (lnot summary_mask) = 0);
  (h land semantic_hash_mask) lor (summary lsl summary_shift)

let[@inline] hash_of_stored_hash h = h land semantic_hash_mask
let[@inline] summary_of_stored_hash h =
  (h lsr summary_shift) land summary_mask
let[@inline] rel_bound_of_stored_hash h =
  (h lsr (summary_shift + rb_shift)) land rb_unknown

(* The hash is designed to be coarser than every syntactic equality on terms:
   it ignores binder names, relevance marks, casts, universe instances and
   the contents of sorts, and it uses the canonical names of global
   references.  Hence [Constr.equal t1 t2 = true] implies [hash t1 = hash t2],
   and so does equality up to universes (whatever the universe graph or the
   cumulativity direction).  The same holds for the equalities of [EConstr],
   which see through defined evars, as soon as neither term contains an evar.
   It also ignores the type of let-ins and the inversion data of matches, so
   as to be coarser than the syntactic test of the kernel conversion. *)
let[@inline] rel_bound c = rel_bound_of_stored_hash (stored_hash c)
let[@inline] may_have_evar c =
  stored_hash c land (may_have_evar_bit lsl summary_shift) <> 0
let[@inline] may_have_meta c =
  stored_hash c land (may_have_meta_bit lsl summary_shift) <> 0
let[@inline] may_have_univ c =
  stored_hash c land (may_have_univ_bit lsl summary_shift) <> 0
let[@inline] may_have_var c =
  stored_hash c land (may_have_var_bit lsl summary_shift) <> 0
let[@inline] may_have_proj c =
  stored_hash c land (may_have_proj_bit lsl summary_shift) <> 0
let[@inline] may_have_const c =
  stored_hash c land (may_have_const_bit lsl summary_shift) <> 0
let[@inline] const_buckets c =
  (stored_hash c lsr summary_shift) land may_have_const_bit
let[@inline] may_have_ind c =
  stored_hash c land (may_have_ind_bit lsl summary_shift) <> 0
let[@inline] may_have_construct c =
  stored_hash c land (may_have_construct_bit lsl summary_shift) <> 0
let[@inline] no_redex c =
  stored_hash c
  land ((may_reduce_bit lor may_have_evar_bit) lsl summary_shift) = 0
let[@inline] is_closed_normal c =
  stored_hash c
  land ((rel_bound_mask lor may_reduce_bit lor may_have_evar_bit
         lor may_have_meta_bit lor may_have_var_bit lor may_have_proj_bit
         lor may_have_const_bit) lsl summary_shift) = 0

(* Summary contributions of the non-term components of a node. *)
let[@inline] univ_of_instance u =
  if UVars.Instance.is_empty u then 0 else may_have_univ_bit

let[@inline] univ_of_relevance (r : Sorts.relevance) = match r with
| Sorts.Relevant | Sorts.Irrelevant -> 0
| Sorts.RelevanceVar _ -> may_have_univ_bit

let[@inline] univ_of_annot (na : (_, Sorts.relevance) pbinder_annot) =
  univ_of_relevance na.binder_relevance

let rec univ_of_annots_loop nas n i =
  if Int.equal i n then 0
  else match (Array.unsafe_get nas i).binder_relevance with
  | Sorts.Relevant | Sorts.Irrelevant -> univ_of_annots_loop nas n (succ i)
  | Sorts.RelevanceVar _ -> may_have_univ_bit

let[@inline] univ_of_annots nas = univ_of_annots_loop nas (Array.length nas) 0

let univ_of_sort (s : Sorts.t) = match s with
| Sorts.SProp | Sorts.Prop | Sorts.Set -> 0
| Sorts.Type _ | Sorts.GSort _ | Sorts.VSort _ -> may_have_univ_bit

(* Only the bits below the summary: on those, [combine] is a ring morphism,
   which makes the hash of an application independent of the way its
   arguments are split between nested application nodes. *)
let low_hash_mask = (1 lsl 12) - 1

let[@inline] hash c = stored_hash c land low_hash_mask

let[@inline] hash_differs c1 c2 =
  (stored_hash c1 lxor stored_hash c2) land low_hash_mask <> 0

let[@inline] hash_differs_noevar c1 c2 =
  let h1 = stored_hash c1 and h2 = stored_hash c2 in
  (h1 lxor h2) land low_hash_mask <> 0
  && (h1 lor h2) land (may_have_evar_bit lsl summary_shift) = 0

let[@inline] hash_differs_noevar_noproj c1 c2 =
  let h1 = stored_hash c1 and h2 = stored_hash c2 in
  (h1 lxor h2) land low_hash_mask <> 0
  && (h1 lor h2)
     land ((may_have_evar_bit lor may_have_proj_bit) lsl summary_shift) = 0

(* An index which is not positive is not that of a bound variable, but it is
   not inert either: [lift] shifts it, see [liftn].  Plugins produce such
   indices transiently, by lifting with a negative amount.  The bound of a
   term which contains one is unknown, so that no shortcut applies to it. *)
let[@inline] rel_bound_leaf n =
  if n > 0 && n < rb_unknown then n lsl rb_shift else rel_bound_mask

let[@inline] rel_bound_max b1 b2 =
  let lo1 = b1 land rel_bound_mask in
  let lo2 = b2 land rel_bound_mask in
  (if lo1 >= lo2 then lo1 else lo2)
  lor ((b1 lor b2) land syntactic_flag_mask)

let[@inline] rel_bound_under n b =
  let v = b land rel_bound_mask in
  let lo = v - (n lsl rb_shift) in
  (if v = rel_bound_mask then v else if lo > 0 then lo else 0)
  lor (b land syntactic_flag_mask)

(* The hash of a child is scrambled before it is combined into its parent.
   Without this the hash is linear in the hashes of the leaves, so that
   [f (g x)] and [g (f x)], or [A -> B -> C] and [B -> A -> C], collide.
   For every [k], the low [k] bits of the result only depend on the low [k]
   bits of the argument, and the head of an application is used unscrambled
   as the seed, which keeps the invariants stated at [low_hash_mask] and
   [App]. *)
let[@inline] mix h = h lxor (h lsl 9)
let[@inline] combine x y = Hashset.Combine.combine x (mix y)
(* Constructor tags are spread over the whole word: with small tags the hash
   of a sort is that of some de Bruijn index. *)
let[@inline] combinesmall x y = x * 0x632BE5AB + y

(* Compute both summaries in one traversal.  In particular, do not compute a
   hash and relative bound in separate traversals of an Evar instance or a
   term array. *)
let rec hash_and_rel_bound_slist_loop h b = function
| SList.Nil -> h, b
| SList.Cons (c, l) ->
  let info = stored_hash c in
  hash_and_rel_bound_slist_loop (combine h (hash_of_stored_hash info))
    (rel_bound_max b (summary_of_stored_hash info)) l
| SList.Default (_, l) -> hash_and_rel_bound_slist_loop h b l

let hash_and_rel_bound_slist l = hash_and_rel_bound_slist_loop 0 0 l

let rec hash_and_rel_bound_array_loop v n i h b =
  if Int.equal i n then h, b
  else
    let info = stored_hash (Array.unsafe_get v i) in
    hash_and_rel_bound_array_loop v n (succ i)
      (combine h (hash_of_stored_hash info))
      (rel_bound_max b (summary_of_stored_hash info))

let hash_and_rel_bound_array v =
  hash_and_rel_bound_array_loop v (Array.length v) 0 0 0

(* Same loop, but returning the packed word: applications are by far the
   most frequently built nodes and this spares them a tuple. *)
let rec packed_hash_and_rel_bound_array_loop v n i h b =
  if Int.equal i n then pack h b
  else
    let info = stored_hash (Array.unsafe_get v i) in
    packed_hash_and_rel_bound_array_loop v n (succ i)
      (combine h (hash_of_stored_hash info))
      (rel_bound_max b (summary_of_stored_hash info))

let hash_and_rel_bound_invert = function
| NoInvert -> 0, 0
| CaseInvert { indices } ->
  let h, b = hash_and_rel_bound_array indices in
  combinesmall 1 h, b

let hash_and_rel_bound_under_context (nas, c) =
  let info = stored_hash c in
  hash_of_stored_hash info,
  rel_bound_under (Array.length nas) (summary_of_stored_hash info)
  lor univ_of_annots nas

let hash_and_rel_bound_return ((nas, c), r) =
  let h, b = hash_and_rel_bound_under_context (nas, c) in
  h, b lor univ_of_relevance r

let rec hash_and_rel_bound_branches_loop br n i h b =
  if Int.equal i n then h, b
  else
    let nas, c = Array.unsafe_get br i in
    let info = stored_hash c in
    hash_and_rel_bound_branches_loop br n (succ i)
      (combine h (hash_of_stored_hash info))
      (rel_bound_max b
         (rel_bound_under (Array.length nas) (summary_of_stored_hash info))
       lor univ_of_annots nas)

let hash_and_rel_bound_branches br =
  hash_and_rel_bound_branches_loop br (Array.length br) 0 0 0

let[@inline] head_is_cons c = match c with
| T (Wrap.Construct _ | Wrap.CoFix _) -> true
| T (Wrap.App { head = T (Wrap.Construct _ | Wrap.CoFix _); _ }) -> true
| _ -> false

(* OCaml 4.14 needs [@inline always] here to retain the body for the
   [@inlined always] calls below. Generic calls in [of_kind] and
   [sh_rec_main] opt out with [@inlined never] to avoid duplicating
   the entire match. *)
let[@inline always] wrap (k : ('constr, 'types, 'sort, 'univs, 'r) kind_of_term) = match k with
| Rel n ->
  let h = Int.hash n in
  Wrap.Rel { summary = pack (combinesmall 1 h) (rel_bound_leaf n); index = n }
| Var id ->
  let h = Id.hash id in
  Wrap.Var { summary = pack (combinesmall 2 h) may_have_var_bit; id }
| Meta m ->
  let h = Int.hash m in
  Wrap.Meta { summary = pack (combinesmall 3 h) may_have_meta_bit; meta = m }
| Evar ((evk, l) as ev) ->
  let hl, bl = hash_and_rel_bound_slist l in
  let h = combine (Evar.hash evk) hl in
  Wrap.Evar { summary = pack (combinesmall 4 h) (bl lor may_have_evar_bit); evar = ev }
| Sort s ->
  Wrap.Sort { summary = pack (combinesmall 5 0) (univ_of_sort s); sort = s }
| Cast (c, k, t) ->
  (* Ignore the Cast node to preserve Constr.equal compat. *)
  let hc = stored_hash c in
  let ht = stored_hash t in
  let b = rel_bound_max (summary_of_stored_hash hc)
    (summary_of_stored_hash ht)
  in
  Wrap.Cast {
    summary = pack (hash_of_stored_hash hc) (b lor may_reduce_bit);
    term = c; kind = k; typ = t;
  }
| Prod (na, t, u) ->
  let ht = stored_hash t in
  let hu = stored_hash u in
  let h = combine (hash_of_stored_hash ht) (hash_of_stored_hash hu) in
  let b = rel_bound_max (summary_of_stored_hash ht)
    (rel_bound_under 1 (summary_of_stored_hash hu))
  in
  Wrap.Prod {
    summary = pack (combinesmall 7 h) (b lor univ_of_annot na);
    binder = na; typ = t; body = u;
  }
| Lambda (na, t, c) ->
  let ht = stored_hash t in
  let hc = stored_hash c in
  let h = combine (hash_of_stored_hash ht) (hash_of_stored_hash hc) in
  let b = rel_bound_max (summary_of_stored_hash ht)
    (rel_bound_under 1 (summary_of_stored_hash hc))
  in
  Wrap.Lambda {
    summary = pack (combinesmall 8 h) (b lor univ_of_annot na);
    binder = na; typ = t; body = c;
  }
| LetIn (na, b, t, c) ->
  let hb = stored_hash b in
  let ht = stored_hash t in
  let hc = stored_hash c in
  (* The type is deliberately left out: the fast conversion test does not
     compare it when the bodies are equal. *)
  let h = combine (hash_of_stored_hash hb) (hash_of_stored_hash hc) in
  let r = rel_bound_max (summary_of_stored_hash hb)
    (rel_bound_max (summary_of_stored_hash ht)
       (rel_bound_under 1 (summary_of_stored_hash hc)))
  in
  Wrap.LetIn {
    summary = pack (combinesmall 9 h)
      (r lor univ_of_annot na lor may_reduce_bit);
    binder = na; value = b; typ = t; body = c;
  }
| App (c, args) ->
  (* No tag, and the head is the seed: together with the transparency of
     casts, [App (Cast (App (f, l1)), l2)] and [App (f, l1 @ l2)] agree on
     [hash], as required by [Termops.ConstrData]. *)
  let info = stored_hash c in
  let redex = match c with
  | T (Wrap.Lambda _) -> may_reduce_bit
  | T (Wrap.Fix { fix = ((ln, i), _); _ }) ->
    let k = Array.unsafe_get ln i in
    if k < Array.length args && head_is_cons (Array.unsafe_get args k)
    then may_reduce_bit else 0
  | _ -> 0
  in
  Wrap.App {
    summary = packed_hash_and_rel_bound_array_loop args (Array.length args) 0
      (hash_of_stored_hash info) (summary_of_stored_hash info lor redex);
    head = c; args;
  }
| Const ((cst, u) as pcst) ->
  let h = Constant.CanOrd.hash cst in
  Wrap.Const {
    summary = pack (combinesmall 11 h)
    (univ_of_instance u lor (1 lsl (h land 3)));
    constant = pcst;
  }
| Ind ((ind, u) as pind) ->
  let h = Ind.CanOrd.hash ind in
  Wrap.Ind {
    summary = pack (combinesmall 12 h) (univ_of_instance u lor may_have_ind_bit);
    inductive = pind;
  }
| Construct ((cstr, u) as pcstr) ->
  let h = Construct.CanOrd.hash cstr in
  Wrap.Construct {
    summary = pack (combinesmall 13 h) (univ_of_instance u lor may_have_construct_bit);
    constructor = pcstr;
  }
| Case (ci, u, pms, p, iv, c, br) ->
  let hpms, bpms = hash_and_rel_bound_array pms in
  let hp, bp = hash_and_rel_bound_return p in
  let _hiv, biv = hash_and_rel_bound_invert iv in
  let hc = stored_hash c in
  let hbr, bbr = hash_and_rel_bound_branches br in
  let h =
    combine (Ind.CanOrd.hash ci.ci_ind)
      (combine4 (hash_of_stored_hash hc) hpms hp hbr)
  in
  let b =
    rel_bound_max bpms
      (rel_bound_max bp
        (rel_bound_max biv
          (rel_bound_max (summary_of_stored_hash hc) bbr)))
  in
  let redex = match iv with
  | NoInvert -> if head_is_cons c then may_reduce_bit else 0
  | CaseInvert _ -> may_reduce_bit
  in
  Wrap.Case {
    summary = pack (combinesmall 14 h)
      (b lor univ_of_instance u lor redex lor may_have_ind_bit);
    info = ci; instance = u; params = pms; predicate = p; invert = iv; scrutinee = c; branches = br;
  }
| Fix ((ln, i), (nas, ft, fb) as rdef) ->
  let lnh = Array.fold_left combine 0 ln in
  let hft, bft = hash_and_rel_bound_array ft in
  let hfb, bfb = hash_and_rel_bound_array fb in
  let h = combine4 lnh (Int.hash i) hfb hft in
  let b = rel_bound_max bft (rel_bound_under (Array.length nas) bfb) in
  let b = b lor univ_of_annots nas in
  Wrap.Fix { summary = pack (combinesmall 15 h) b; fix = rdef }
| CoFix (i, (nas, ft, fb) as rdef) ->
  let hft, bft = hash_and_rel_bound_array ft in
  let hfb, bfb = hash_and_rel_bound_array fb in
  let h = combine3 (Int.hash i) hfb hft in
  let b = rel_bound_max bft (rel_bound_under (Array.length nas) bfb) in
  let b = b lor univ_of_annots nas in
  Wrap.CoFix { summary = pack (combinesmall 16 h) b; cofix = rdef }
| Proj (p, r, c) ->
  let hc = stored_hash c in
  let h = combine (Projection.CanOrd.hash p) (hash_of_stored_hash hc) in (* XXX *)
  Wrap.Proj {
    summary = pack (combinesmall 17 h)
      (summary_of_stored_hash hc lor univ_of_relevance r
       lor may_have_proj_bit
       lor (if head_is_cons c then may_reduce_bit else 0));
    proj = p; relevance = r; term = c;
  }
| Int i ->
  let h = Uint63.hash i in
  Wrap.Int { summary = pack (combinesmall 18 h) 0; value = i }
| Float f ->
  let h = Float64.hash f in
  Wrap.Float { summary = pack (combinesmall 19 h) 0; value = f }
| String s ->
  let h = Pstring.hash s in
  Wrap.String { summary = pack (combinesmall 20 h) 0; value = s }
| Array (u, v, def, t) ->
  let hv, bv = hash_and_rel_bound_array v in
  let hdef = stored_hash def in
  let ht = stored_hash t in
  let h = combine3 hv (hash_of_stored_hash hdef) (hash_of_stored_hash ht) in
  let b = rel_bound_max bv
    (rel_bound_max (summary_of_stored_hash hdef) (summary_of_stored_hash ht))
  in
  Wrap.Array {
    summary = pack (combinesmall 21 h) (b lor univ_of_instance u);
    instance = u; values = v; default = def; typ = t;
  }

let[@inline] max_rel c =
  let b = rel_bound c in
  if b < rb_unknown then b else -1

let closedn_status n c =
  if n < 0 then Unknown
  else
    let b = rel_bound c in
    if b < rb_unknown then
      if b <= n then Closed else Open
    else Unknown

(* The unknown bit is the most significant bit of the bound, so one unsigned
   comparison checks both that the bound is exact and that it is at most [n]. *)
let[@inline] definitely_closedn n c =
  let b = rel_bound c in
  b <= n && b < rb_unknown

end

let closedn_status = View.closedn_status
let may_have_evar = View.may_have_evar
let may_have_meta = View.may_have_meta
let may_have_univ = View.may_have_univ
let may_have_var = View.may_have_var
let may_have_proj = View.may_have_proj
let may_have_const = View.may_have_const
let const_buckets = View.const_buckets
let const_bucket cst = 1 lsl (Constant.CanOrd.hash cst land 3)
let may_have_ind = View.may_have_ind
let may_have_construct = View.may_have_construct
let no_redex = View.no_redex
let is_closed_normal = View.is_closed_normal
let definitely_closedn = View.definitely_closedn
let max_rel = View.max_rel
let hash = View.hash
let hash_differs = View.hash_differs
let hash_differs_noevar = View.hash_differs_noevar
let hash_differs_noevar_noproj = View.hash_differs_noevar_noproj

(* User view of [constr]. For [App], it is ensured there is at
   least one argument and the function is not itself an applicative
   term *)

(* The view of a node is a fresh block: two views of the same term are not
   physically equal. *)
let[@inline always] kind (T c) = match c with
| Wrap.Rel { index = n; _ } -> Rel n
| Wrap.Var { id; _ } -> Var id
| Wrap.Meta { meta = n; _ } -> Meta n
| Wrap.Evar { evar = e; _ } -> Evar e
| Wrap.Sort { sort = s; _ } -> Sort s
| Wrap.Cast { term = c; kind = k; typ = t; _ } -> Cast (c, k, t)
| Wrap.Prod { binder = na; typ = t; body = c; _ } -> Prod (na, t, c)
| Wrap.Lambda { binder = na; typ = t; body = c; _ } -> Lambda (na, t, c)
| Wrap.LetIn { binder = na; value = b; typ = t; body = c; _ } -> LetIn (na, b, t, c)
| Wrap.App { head = f; args = a; _ } -> App (f, a)
| Wrap.Const { constant = c; _ } -> Const c
| Wrap.Ind { inductive = i; _ } -> Ind i
| Wrap.Construct { constructor = c; _ } -> Construct c
| Wrap.Case { info = ci; instance = u; params = pms; predicate = p;
    invert = iv; scrutinee = c; branches = bl; _ } -> Case (ci, u, pms, p, iv, c, bl)
| Wrap.Fix { fix = f; _ } -> Fix f
| Wrap.CoFix { cofix = f; _ } -> CoFix f
| Wrap.Proj { proj = p; relevance = r; term = c; _ } -> Proj (p, r, c)
| Wrap.Int { value = i; _ } -> Int i
| Wrap.Float { value = f; _ } -> Float f
| Wrap.String { value = s; _ } -> String s
| Wrap.Array { instance = u; values = t; default = def; typ = ty; _ } -> Array (u, t, def, ty)

(* The functions of this file match on the node itself, through [unT], so
   as not to allocate the view that [kind] builds. *)
let[@inline] unT (T k) = k

let valid_stored_word c =
  let node = (View.wrap [@inlined never]) (kind c) in
  Int.equal (View.stored_hash c) (View.stored_hash (T node))

module Node = Wrap
let repr_node = unT

let rec kind_nocast_gen kind c =
  match kind c with
  | Cast (c, _, _) -> kind_nocast_gen kind c
  | App (h, outer) as k ->
    (match kind_nocast_gen kind h with
     | App (h, inner) -> App (h, Array.append inner outer)
     | _ -> k)
  | k -> k

let kind_nocast c = kind_nocast_gen kind c

(* The same on nodes.  The node of a flattened application is built here and
   is not the node of a term: its last field is meaningless. *)
let rec node_nocast_gen node c =
  match node c with
  | Wrap.Cast { term = c; _ } -> node_nocast_gen node c
  | Wrap.App { head = h; args = outer; _ } as k ->
    (match node_nocast_gen node h with
     | Wrap.App { head = h; args = inner; _ } ->
       Wrap.App { summary = 0; head = h; args = Array.append inner outer }
     | _ -> k)
  | k -> k

(**********************************************************************)
(*          Non primitive term destructors                            *)
(**********************************************************************)

(* Destructor operations : partial functions
   Raise [DestKO] if the const has not the expected form *)

exception DestKO

let isMeta c = match unT c with Wrap.Meta _ -> true | _ -> false

(* Destructs a type *)
let isSort c = match unT c with
  | Wrap.Sort _ -> true
  | _ -> false

let rec isprop c = match unT c with
  | Wrap.Sort { sort = (Sorts.Prop | Sorts.Set); _ } -> true
  | Wrap.Cast { term = c; _ } -> isprop c
  | _ -> false

let rec is_Prop c = match unT c with
  | Wrap.Sort { sort = Sorts.Prop; _ } -> true
  | Wrap.Cast { term = c; _ } -> is_Prop c
  | _ -> false

let rec is_Set c = match unT c with
  | Wrap.Sort { sort = Sorts.Set; _ } -> true
  | Wrap.Cast { term = c; _ } -> is_Set c
  | _ -> false

let rec is_Type c = match unT c with
  | Wrap.Sort { sort = (Sorts.Type _); _ } -> true
  | Wrap.Cast { term = c; _ } -> is_Type c
  | _ -> false

let iskind c = isprop c || is_Type c

(* Tests if an evar *)
let isEvar c = match unT c with Wrap.Evar _ -> true | _ -> false
let isEvar_or_Meta c = match unT c with
  | Wrap.Evar _ | Wrap.Meta _ -> true
  | _ -> false

let isCast c = match unT c with Wrap.Cast _ -> true | _ -> false
(* Tests if a de Bruijn index *)
let isRel c = match unT c with Wrap.Rel _ -> true | _ -> false
let isRelN n c =
  match unT c with Wrap.Rel { index = n'; _ } -> Int.equal n n' | _ -> false
(* Tests if a variable *)
let isVar c = match unT c with Wrap.Var _ -> true | _ -> false
let isVarId id c = match unT c with Wrap.Var { id = id'; _ } -> Id.equal id id' | _ -> false
(* Tests if an inductive *)
let isInd c = match unT c with Wrap.Ind _ -> true | _ -> false
let isProd c = match unT c with | Wrap.Prod _ -> true | _ -> false
let isLambda c = match unT c with | Wrap.Lambda _ -> true | _ -> false
let isLetIn c =  match unT c with Wrap.LetIn _ -> true | _ -> false
let isApp c = match unT c with Wrap.App _ -> true | _ -> false
let isConst c = match unT c with Wrap.Const _ -> true | _ -> false
let isConstruct c = match unT c with Wrap.Construct _ -> true | _ -> false
let isCase c =  match unT c with Wrap.Case _ -> true | _ -> false
let isProj c =  match unT c with Wrap.Proj _ -> true | _ -> false
let isFix c =  match unT c with Wrap.Fix _ -> true | _ -> false
let isCoFix c =  match unT c with Wrap.CoFix _ -> true | _ -> false

let isRef c = match unT c with
  | Wrap.Const _ | Wrap.Ind _ | Wrap.Construct _ | Wrap.Var _ -> true
  | _ -> false

(* Destructs a de Bruijn index *)
let destRel c = match unT c with
  | Wrap.Rel { index = n; _ } -> n
  | _ -> raise DestKO

(* Destructs an existential variable *)
let destMeta c = match unT c with
  | Wrap.Meta { meta = n; _ } -> n
  | _ -> raise DestKO

(* Destructs a variable *)
let destVar c = match unT c with
  | Wrap.Var { id; _ } -> id
  | _ -> raise DestKO

let destSort c = match unT c with
  | Wrap.Sort { sort = s; _ } -> s
  | _ -> raise DestKO

(* Destructs a casted term *)
let destCast c = match unT c with
  | Wrap.Cast { term = t1; kind = k; typ = t2; _ } -> (t1,k,t2)
  | _ -> raise DestKO

(* Destructs the product (x:t1)t2 *)
let destProd c = match unT c with
  | Wrap.Prod { binder = x; typ = t1; body = t2; _ } -> (x,t1,t2)
  | _ -> raise DestKO

(* Destructs the abstraction [x:t1]t2 *)
let destLambda c = match unT c with
  | Wrap.Lambda { binder = x; typ = t1; body = t2; _ } -> (x,t1,t2)
  | _ -> raise DestKO

(* Destructs the let [x:=b:t1]t2 *)
let destLetIn c = match unT c with
  | Wrap.LetIn { binder = x; value = b; typ = t1; body = t2; _ } -> (x,b,t1,t2)
  | _ -> raise DestKO

(* Destructs an application *)
let destApp c = match unT c with
  | Wrap.App { head = f; args = a; _ } -> (f, a)
  | _ -> raise DestKO

(* Destructs a constant *)
let destConst c = match unT c with
  | Wrap.Const { constant = kn; _ } -> kn
  | _ -> raise DestKO

(* Destructs an existential variable *)
let destEvar c = match unT c with
  | Wrap.Evar { evar = (_kn, _a as r); _ } -> r
  | _ -> raise DestKO

(* Destructs a (co)inductive type named kn *)
let destInd c = match unT c with
  | Wrap.Ind { inductive = (_kn, _a as r); _ } -> r
  | _ -> raise DestKO

(* Destructs a constructor *)
let destConstruct c = match unT c with
  | Wrap.Construct { constructor = (_kn, _a as r); _ } -> r
  | _ -> raise DestKO

(* Destructs a term <p>Case c of lc1 | lc2 .. | lcn end *)
let destCase c = match unT c with
  | Wrap.Case { info = ci; instance = u; params; predicate = p;
      invert = iv; scrutinee = c; branches = v; _ } -> (ci,u,params,p,iv,c,v)
  | _ -> raise DestKO

let destProj c = match unT c with
  | Wrap.Proj { proj = p; relevance = r; term = c; _ } -> (p, r, c)
  | _ -> raise DestKO

let destFix c = match unT c with
  | Wrap.Fix { fix; _ } -> fix
  | _ -> raise DestKO

let destCoFix c = match unT c with
  | Wrap.CoFix { cofix; _ } -> cofix
  | _ -> raise DestKO

let destRef c = let open GlobRef in match unT c with
  | Wrap.Var { id = x; _ } -> VarRef x, UVars.Instance.empty
  | Wrap.Const { constant = (c,u); _ } -> ConstRef c, u
  | Wrap.Ind { inductive = (ind,u); _ } -> IndRef ind, u
  | Wrap.Construct { constructor = (c,u); _ } -> ConstructRef c, u
  | _ -> raise DestKO

let destArray c = match unT c with
  | Wrap.Array { instance = u; values = ar; default = def; typ = ty; _ } -> u,ar,def,ty
  | _ -> raise DestKO

(******************************************************************)
(* Flattening and unflattening of embedded applications and casts *)
(******************************************************************)

let decompose_app_list c =
  match unT c with
    | Wrap.App { head = f; args = cl; _ } -> (f, Array.to_list cl)
    | _ -> (c,[])

let decompose_app c =
  match unT c with
    | Wrap.App { head = f; args = cl; _ } -> (f, cl)
    | _ -> (c,[||])

(*********************)
(* Term constructors *)
(*********************)

(* Constructs a de Bruijn index with number n *)
(* One shared node for every index whose value the stored rel bound tracks
   exactly (0 .. 2^rel_bound_bits - 1). *)
let nrels = 64
let rels = Array.init nrels (fun i -> T (View.wrap (Rel i)))

let mkRel n =
  if 0 <= n && n < nrels then Array.unsafe_get rels n
  else T ((View.wrap [@inlined always]) (Rel n))

let mkSProp = T (View.wrap (Sort (Sorts.sprop)))
let mkProp  = T (View.wrap (Sort (Sorts.prop)))
let mkSet   = T (View.wrap (Sort (Sorts.set)))

(* Enforces:
   - applicative terms have at least one argument and the
     function is not itself an applicative term
   - stacks of VM or native casts are collapsed
   - small rels are shared
   - small sorts are shared
*)
let of_kind k = match k with
| Rel n when 0 <= n && n < Array.length rels -> rels.(n)
| App (f, [||]) -> f
| App (f, a) as k -> begin match unT f with
    | Wrap.App { head = g; args = cl; _ } -> T (View.wrap (App (g, Array.append cl a)))
    | _ -> T ((View.wrap [@inlined never]) k)
  end
| Cast (c, knd, t) as k -> begin match unT c with
    | Wrap.Cast { term = c; kind = knd'; _ } when (knd == VMcast || knd == NATIVEcast) && knd == knd' ->
      T (View.wrap (Cast (c, knd, t))) (* XXX *)
    | _ -> T ((View.wrap [@inlined never]) k)
  end
| Sort Sorts.SProp -> mkSProp
| Sort Sorts.Prop -> mkProp
| Sort Sorts.Set -> mkSet
| k -> T ((View.wrap [@inlined never]) k)

(* Construct a type *)
let mkType u = of_kind @@ Sort (Sorts.sort_of_univ u)
let mkSort s = of_kind @@ Sort s

(* Constructors that need no normalization bypass [of_kind]. Inlining [wrap]
   at these call sites avoids allocating an intermediate [kind_of_term]. *)

(* Constructs the product (x:t1)t2 *)
let mkProd (x,t1,t2) = T ((View.wrap [@inlined always]) (Prod (x,t1,t2)))

(* Constructs the abstraction [x:t1]t2 *)
let mkLambda (x,t1,t2) = T ((View.wrap [@inlined always]) (Lambda (x,t1,t2)))

(* Constructs [x=c_1:t]c_2 *)
let mkLetIn (x,c1,t,c2) = T ((View.wrap [@inlined always]) (LetIn (x,c1,t,c2)))

(* Same normalization as [of_kind], without the intermediate block nor the
   dispatch in [wrap]: this is the most frequent constructor. *)
let mkApp (f, a) =
  if Int.equal (Array.length a) 0 then f
  else match unT f with
  | Wrap.App { head = g; args = cl; _ } ->
    T ((View.wrap [@inlined always]) (App (g, Array.append cl a)))
  | _ -> T ((View.wrap [@inlined always]) (App (f, a)))

(* Constructs the term t1::t2, i.e. the term t1 casted with the type t2 *)
(* (that means t2 is declared as the type of t1) *)
let mkCast (t1,k,t2) = match unT t1 with
  | Wrap.Cast { term = c; kind = k'; _ } when (k == VMcast || k == NATIVEcast) && k == k' ->
    T ((View.wrap [@inlined always]) (Cast (c, k, t2)))
  | _ -> T ((View.wrap [@inlined always]) (Cast (t1, k, t2)))

let map_puniverses f (x,u) = (f x, u)
let in_punivs a = (a, UVars.Instance.empty)

(* Constructs a constant *)
let mkConst c = T ((View.wrap [@inlined always]) (Const (in_punivs c)))
let mkConstU c = T ((View.wrap [@inlined always]) (Const c))

(* Constructs an applied projection *)
let mkProj (p,r,c) = T ((View.wrap [@inlined always]) (Proj (p,r,c)))

(* Constructs an existential variable *)
let mkEvar e = T ((View.wrap [@inlined always]) (Evar e))

(* Constructs the ith (co)inductive type of the block named kn *)
let mkInd m = T ((View.wrap [@inlined always]) (Ind (in_punivs m)))
let mkIndU m = T ((View.wrap [@inlined always]) (Ind m))

(* Constructs the jth constructor of the ith (co)inductive type of the
   block named kn. *)
let mkConstruct c = T ((View.wrap [@inlined always]) (Construct (in_punivs c)))
let mkConstructU c = T ((View.wrap [@inlined always]) (Construct c))
let mkConstructUi ((ind,u),i) = T ((View.wrap [@inlined always]) (Construct ((ind,i),u)))

(* Constructs the term <p>Case c of c1 | c2 .. | cn end *)
let mkCase (ci, u, params, p, iv, c, ac) =
  T ((View.wrap [@inlined always]) (Case (ci, u, params, p, iv, c, ac)))

(* If recindxs = [|i1,...in|]
      funnames = [|f1,...fn|]
      typarray = [|t1,...tn|]
      bodies   = [|b1,...bn|]
   then

      mkFix ((recindxs,i),(funnames,typarray,bodies))

   constructs the ith function of the block

    Fixpoint f1 [ctx1] : t1 := b1
    with     f2 [ctx2] : t2 := b2
    ...
    with     fn [ctxn] : tn := bn.

   where the length of the jth context is ij.
*)

let mkFix fix = T ((View.wrap [@inlined always]) (Fix fix))

(* If funnames = [|f1,...fn|]
      typarray = [|t1,...tn|]
      bodies   = [|b1,...bn|]
   then

      mkCoFix (i,(funnames,typsarray,bodies))

   constructs the ith function of the block

    CoFixpoint f1 : t1 := b1
    with       f2 : t2 := b2
    ...
    with       fn : tn := bn.
*)
let mkCoFix cofix = T ((View.wrap [@inlined always]) (CoFix cofix))

(* Constructs an existential variable named "?n" *)
let mkMeta n = T ((View.wrap [@inlined always]) (Meta n))

(* Constructs a Variable named id *)
let mkVar id = T ((View.wrap [@inlined always]) (Var id))

let mkRef (gr,u) = let open GlobRef in match gr with
  | ConstRef c -> mkConstU (c,u)
  | IndRef ind -> mkIndU (ind,u)
  | ConstructRef c -> mkConstructU (c,u)
  | VarRef x -> mkVar x

(* Constructs a primitive integer *)
let mkInt i = T ((View.wrap [@inlined always]) (Int i))

(* Constructs an array *)
let mkArray (u,t,def,ty) = T ((View.wrap [@inlined always]) (Array (u,t,def,ty)))

(* Constructs a primitive float number *)
let mkFloat f = T ((View.wrap [@inlined always]) (Float f))

(* Constructs a primitive string. *)
let mkString s = T ((View.wrap [@inlined always]) (String s))

module UnsafeMonomorphic = struct
  let mkConst = mkConst
  let mkInd = mkInd
  let mkConstruct = mkConstruct
end

(****************************************************************************)
(*              Functions to recur through subterms                         *)
(****************************************************************************)

(* [fold f acc c] folds [f] on the immediate subterms of [c]
   starting from [acc] and proceeding from left to right according to
   the usual representation of the constructions; it is not recursive *)

let fold_invert f acc = function
  | NoInvert -> acc
  | CaseInvert {indices} ->
    Array.fold_left f acc indices

let fold f acc c = match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> acc
  | Wrap.Cast { term = c; typ = t; _ } -> f (f acc c) t
  | Wrap.Prod { typ = t; body = c; _ } -> f (f acc t) c
  | Wrap.Lambda { typ = t; body = c; _ } -> f (f acc t) c
  | Wrap.LetIn { value = b; typ = t; body = c; _ } -> f (f (f acc b) t) c
  | Wrap.App { head = c; args = l; _ } -> Array.fold_left f (f acc c) l
  | Wrap.Proj { proj = _p; relevance = _r; term = c; _ } -> f acc c
  | Wrap.Evar { evar = (_,l); _ } -> SList.Skip.fold f acc l
  | Wrap.Case { params = pms; predicate = ((_,p),_); invert = iv; scrutinee = c; branches = bl; _ } ->
    Array.fold_left (fun acc (_, b) -> f acc b) (f (fold_invert f (f (Array.fold_left f acc pms) p) iv) c) bl
  | Wrap.Fix { fix = (_,(_lna,tl,bl)); _ } ->
    Array.fold_left2 (fun acc t b -> f (f acc t) b) acc tl bl
  | Wrap.CoFix { cofix = (_,(_lna,tl,bl)); _ } ->
    Array.fold_left2 (fun acc t b -> f (f acc t) b) acc tl bl
  | Wrap.Array { instance = _u; values = t; default = def; typ = ty; _ } ->
    f (f (Array.fold_left f acc t) def) ty

(* [iter f c] iters [f] on the immediate subterms of [c]; it is
   not recursive and the order with which subterms are processed is
   not specified *)

let iter_invert f = function
  | NoInvert -> ()
  | CaseInvert {indices;} ->
    Array.iter f indices

let iter f c = match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> ()
  | Wrap.Cast { term = c; typ = t; _ } -> f c; f t
  | Wrap.Prod { typ = t; body = c; _ } -> f t; f c
  | Wrap.Lambda { typ = t; body = c; _ } -> f t; f c
  | Wrap.LetIn { value = b; typ = t; body = c; _ } -> f b; f t; f c
  | Wrap.App { head = c; args = l; _ } -> f c; Array.iter f l
  | Wrap.Proj { proj = _p; relevance = _r; term = c; _ } -> f c
  | Wrap.Evar { evar = (_,l); _ } -> SList.Skip.iter f l
  | Wrap.Case { params = pms; predicate = p; invert = iv; scrutinee = c; branches = bl; _ } ->
    Array.iter f pms; f (snd @@ fst p); iter_invert f iv; f c; Array.iter (fun (_, b) -> f b) bl
  | Wrap.Fix { fix = (_,(_,tl,bl)); _ } -> Array.iter f tl; Array.iter f bl
  | Wrap.CoFix { cofix = (_,(_,tl,bl)); _ } -> Array.iter f tl; Array.iter f bl
  | Wrap.Array { instance = _u; values = t; default = def; typ = ty; _ } -> Array.iter f t; f def; f ty

(* [iter_with_binders g f n c] iters [f n] on the immediate
   subterms of [c]; it carries an extra data [n] (typically a lift
   index) which is processed by [g] (which typically add 1 to [n]) at
   each binder traversal; it is not recursive and the order with which
   subterms are processed is not specified *)

let iter_with_binders g f n c = match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> ()
  | Wrap.Cast { term = c; typ = t; _ } -> f n c; f n t
  | Wrap.Prod { typ = t; body = c; _ } -> f n t; f (g n) c
  | Wrap.Lambda { typ = t; body = c; _ } -> f n t; f (g n) c
  | Wrap.LetIn { value = b; typ = t; body = c; _ } -> f n b; f n t; f (g n) c
  | Wrap.App { head = c; args = l; _ } -> f n c; Array.Fun1.iter f n l
  | Wrap.Evar { evar = (_,l); _ } -> SList.Skip.iter (fun c -> f n c) l
  | Wrap.Case { params = pms; predicate = (p,_); invert = iv; scrutinee = c; branches = bl; _ } ->
    Array.Fun1.iter f n pms;
    f (iterate g (Array.length (fst p)) n) (snd p);
    iter_invert (f n) iv;
    f n c;
    Array.Fun1.iter (fun n (ctx, b) -> f (iterate g (Array.length ctx) n) b) n bl
  | Wrap.Proj { proj = _p; relevance = _r; term = c; _ } -> f n c
  | Wrap.Fix { fix = (_,(_,tl,bl)); _ } ->
      Array.Fun1.iter f n tl;
      Array.Fun1.iter f (iterate g (Array.length tl) n) bl
  | Wrap.CoFix { cofix = (_,(_,tl,bl)); _ } ->
      Array.Fun1.iter f n tl;
      Array.Fun1.iter f (iterate g (Array.length tl) n) bl
  | Wrap.Array { instance = _u; values = t; default = def; typ = ty; _ } ->
    Array.iter (f n) t; f n def; f n ty

(* [fold_constr_with_binders g f n acc c] folds [f n] on the immediate
   subterms of [c] starting from [acc] and proceeding from left to
   right according to the usual representation of the constructions as
   [fold_constr] but it carries an extra data [n] (typically a lift
   index) which is processed by [g] (which typically add 1 to [n]) at
   each binder traversal; it is not recursive *)

let fold_constr_with_binders g f n acc c =
  match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> acc
  | Wrap.Cast { term = c; typ = t; _ } -> f n (f n acc c) t
  | Wrap.Prod { binder = _na; typ = t; body = c; _ } -> f (g  n) (f n acc t) c
  | Wrap.Lambda { binder = _na; typ = t; body = c; _ } -> f (g  n) (f n acc t) c
  | Wrap.LetIn { binder = _na; value = b; typ = t; body = c; _ } -> f (g  n) (f n (f n acc b) t) c
  | Wrap.App { head = c; args = l; _ } -> Array.fold_left (f n) (f n acc c) l
  | Wrap.Proj { proj = _p; relevance = _r; term = c; _ } -> f n acc c
  | Wrap.Evar { evar = (_,l); _ } -> SList.Skip.fold (f n) acc l
  | Wrap.Case { params = pms; predicate = (p,_); invert = iv; scrutinee = c; branches = bl; _ } ->
    let fold_ctx n accu (nas, c) =
      f (iterate g (Array.length nas) n) accu c
    in
    Array.fold_left (fold_ctx n) (f n (fold_invert (f n) (fold_ctx n (Array.fold_left (f n) acc pms) p) iv) c) bl
  | Wrap.Fix { fix = (_,(_,tl,bl)); _ } ->
      let n' = iterate g (Array.length tl) n in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | Wrap.CoFix { cofix = (_,(_,tl,bl)); _ } ->
      let n' = iterate g (Array.length tl) n in
      let fd = Array.map2 (fun t b -> (t,b)) tl bl in
      Array.fold_left (fun acc (t,b) -> f n' (f n acc t) b) acc fd
  | Wrap.Array { instance = _u; values = t; default = def; typ = ty; _ } ->
    f n (f n (Array.fold_left (f n) acc t) def) ty

(* [map f c] maps [f] on the immediate subterms of [c]; it is
   not recursive and the order with which subterms are processed is
   not specified *)

let map_under_context f d =
  let (nas, p) = d in
  let p' = f p in
  if p' == p then d else (nas, p')

let map_branches f bl =
  let bl' = Array.map (map_under_context f) bl in
  if Array.for_all2 (==) bl' bl then bl else bl'

let map_return_predicate f (p,r as v) =
  let p' = map_under_context f p in
  if p == p' then v else p', r

let map_under_context_with_binders g f l d =
  let (nas, p) = d in
  let l = iterate g (Array.length nas) l in
  let p' = f l p in
  if p' == p then d else (nas, p')

let map_branches_with_binders g f l bl =
  let bl' = Array.map (map_under_context_with_binders g f l) bl in
  if Array.for_all2 (==) bl' bl then bl else bl'

let map_return_predicate_with_binders g f l (p,r as v) =
  let p' = map_under_context_with_binders g f l p in
  if p == p' then v else p',r

let map_invert f = function
  | NoInvert -> NoInvert
  | CaseInvert {indices;} as orig ->
    let indices' = Array.Smart.map f indices in
    if indices == indices' then orig
    else CaseInvert {indices=indices';}

let map f c = match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> c
  | Wrap.Cast { term = b; kind = k; typ = t; _ } ->
      let b' = f b in
      let t' = f t in
      if b'==b && t' == t then c
      else mkCast (b', k, t')
  | Wrap.Prod { binder = na; typ = t; body = b; _ } ->
      let b' = f b in
      let t' = f t in
      if b'==b && t' == t then c
      else mkProd (na, t', b')
  | Wrap.Lambda { binder = na; typ = t; body = b; _ } ->
      let b' = f b in
      let t' = f t in
      if b'==b && t' == t then c
      else mkLambda (na, t', b')
  | Wrap.LetIn { binder = na; value = b; typ = t; body = k; _ } ->
      let b' = f b in
      let t' = f t in
      let k' = f k in
      if b'==b && t' == t && k'==k then c
      else mkLetIn (na, b', t', k')
  | Wrap.App { head = b; args = l; _ } ->
      let b' = f b in
      let l' = Array.Smart.map f l in
      if b'==b && l'==l then c
      else mkApp (b', l')
  | Wrap.Proj { proj = p; relevance = r; term = t; _ } ->
      let t' = f t in
      if t' == t then c
      else mkProj (p, r, t')
  | Wrap.Evar { evar = (e,l); _ } ->
      let l' = SList.Smart.map f l in
      if l'==l then c
      else mkEvar (e, l')
  | Wrap.Case { info = ci; instance = u; params = pms; predicate = p;
      invert = iv; scrutinee = b; branches = bl; _ } ->
      let pms' = Array.Smart.map f pms in
      let b' = f b in
      let iv' = map_invert f iv in
      let p' = map_return_predicate f p in
      let bl' = map_branches f bl in
      if b'==b && iv'==iv && p'==p && bl'==bl && pms'==pms then c
      else mkCase (ci, u, pms', p', iv', b', bl')
  | Wrap.Fix { fix = (ln,(lna,tl,bl)); _ } ->
      let tl' = Array.Smart.map f tl in
      let bl' = Array.Smart.map f bl in
      if tl'==tl && bl'==bl then c
      else mkFix (ln,(lna,tl',bl'))
  | Wrap.CoFix { cofix = (ln,(lna,tl,bl)); _ } ->
      let tl' = Array.Smart.map f tl in
      let bl' = Array.Smart.map f bl in
      if tl'==tl && bl'==bl then c
      else mkCoFix (ln,(lna,tl',bl'))
  | Wrap.Array { instance = u; values = t; default = def; typ = ty; _ } ->
    let t' = Array.Smart.map f t in
    let def' = f def in
    let ty' = f ty in
    if def'==def && t==t' && ty==ty' then c
    else mkArray(u,t',def',ty')

(* Like {!map} but with an accumulator. *)

let fold_map_invert f acc = function
  | NoInvert -> acc, NoInvert
  | CaseInvert {indices;} as orig ->
    let acc, indices' = Array.Smart.fold_left_map f acc indices in
    if indices==indices' then acc, orig
    else acc, CaseInvert {indices=indices';}

let fold_map_under_context f accu d =
  let (nas, p) = d in
  let accu, p' = f accu p in
  if p' == p then accu, d else accu, (nas, p')

let fold_map_branches f accu bl =
  let accu, bl' = Array.Smart.fold_left_map (fold_map_under_context f) accu bl in
  if Array.for_all2 (==) bl' bl then accu, bl else accu, bl'

let fold_map_return_predicate f accu (p,r as v) =
  let accu, p' = fold_map_under_context f accu p in
  let v = if p == p' then v else p', r in
  accu, v

let fold_map f accu c = match unT c with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> accu, c
  | Wrap.Cast { term = b; kind = k; typ = t; _ } ->
      let accu, b' = f accu b in
      let accu, t' = f accu t in
      if b'==b && t' == t then accu, c
      else accu, mkCast (b', k, t')
  | Wrap.Prod { binder = na; typ = t; body = b; _ } ->
      let accu, b' = f accu b in
      let accu, t' = f accu t in
      if b'==b && t' == t then accu, c
      else accu, mkProd (na, t', b')
  | Wrap.Lambda { binder = na; typ = t; body = b; _ } ->
      let accu, b' = f accu b in
      let accu, t' = f accu t in
      if b'==b && t' == t then accu, c
      else accu, mkLambda (na, t', b')
  | Wrap.LetIn { binder = na; value = b; typ = t; body = k; _ } ->
      let accu, b' = f accu b in
      let accu, t' = f accu t in
      let accu, k' = f accu k in
      if b'==b && t' == t && k'==k then accu, c
      else accu, mkLetIn (na, b', t', k')
  | Wrap.App { head = b; args = l; _ } ->
      let accu, b' = f accu b in
      let accu, l' = Array.Smart.fold_left_map f accu l in
      if b'==b && l'==l then accu, c
      else accu, mkApp (b', l')
  | Wrap.Proj { proj = p; relevance = r; term = t; _ } ->
      let accu, t' = f accu t in
      if t' == t then accu, c
      else accu, mkProj (p, r, t')
  | Wrap.Evar { evar = (e,l); _ } ->
      let accu, l' = SList.Smart.fold_left_map f accu l in
      if l'==l then accu, c
      else accu, mkEvar (e, l')
  | Wrap.Case { info = ci; instance = u; params = pms; predicate = p;
      invert = iv; scrutinee = b; branches = bl; _ } ->
      let accu, pms' = Array.Smart.fold_left_map f accu pms in
      let accu, p' = fold_map_return_predicate f accu p in
      let accu, iv' = fold_map_invert f accu iv in
      let accu, b' = f accu b in
      let accu, bl' = fold_map_branches f accu bl in
      if pms'==pms && p'==p && iv'==iv && b'==b && bl'==bl then accu, c
      else accu, mkCase (ci, u, pms', p', iv', b', bl')
  | Wrap.Fix { fix = (ln,(lna,tl,bl)); _ } ->
      let accu, tl' = Array.Smart.fold_left_map f accu tl in
      let accu, bl' = Array.Smart.fold_left_map f accu bl in
      if tl'==tl && bl'==bl then accu, c
      else accu, mkFix (ln,(lna,tl',bl'))
  | Wrap.CoFix { cofix = (ln,(lna,tl,bl)); _ } ->
      let accu, tl' = Array.Smart.fold_left_map f accu tl in
      let accu, bl' = Array.Smart.fold_left_map f accu bl in
      if tl'==tl && bl'==bl then accu, c
      else accu, mkCoFix (ln,(lna,tl',bl'))
  | Wrap.Array { instance = u; values = t; default = def; typ = ty; _ } ->
    let accu, t' = Array.Smart.fold_left_map f accu t in
    let accu, def' = f accu def in
    let accu, ty' = f accu ty in
    if def'==def && t==t' && ty==ty' then accu, c
    else accu, mkArray(u,t',def',ty')

(* [map_with_binders g f n c] maps [f n] on the immediate
   subterms of [c]; it carries an extra data [n] (typically a lift
   index) which is processed by [g] (which typically add 1 to [n]) at
   each binder traversal; it is not recursive and the order with which
   subterms are processed is not specified *)

let map_with_binders g f l c0 = match unT c0 with
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _   | Wrap.Sort _ | Wrap.Const _ | Wrap.Ind _
    | Wrap.Construct _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _) -> c0
  | Wrap.Cast { term = c; kind = k; typ = t; _ } ->
    let c' = f l c in
    let t' = f l t in
    if c' == c && t' == t then c0
    else mkCast (c', k, t')
  | Wrap.Prod { binder = na; typ = t; body = c; _ } ->
    let t' = f l t in
    let c' = f (g l) c in
    if t' == t && c' == c then c0
    else mkProd (na, t', c')
  | Wrap.Lambda { binder = na; typ = t; body = c; _ } ->
    let t' = f l t in
    let c' = f (g l) c in
    if t' == t && c' == c then c0
    else mkLambda (na, t', c')
  | Wrap.LetIn { binder = na; value = b; typ = t; body = c; _ } ->
    let b' = f l b in
    let t' = f l t in
    let c' = f (g l) c in
    if b' == b && t' == t && c' == c then c0
    else mkLetIn (na, b', t', c')
  | Wrap.App { head = c; args = al; _ } ->
    let c' = f l c in
    let al' = Array.Fun1.Smart.map f l al in
    if c' == c && al' == al then c0
    else mkApp (c', al')
  | Wrap.Proj { proj = p; relevance = r; term = t; _ } ->
    let t' = f l t in
    if t' == t then c0
    else mkProj (p, r, t')
  | Wrap.Evar { evar = (e, al); _ } ->
    let al' = SList.Smart.map (fun c -> f l c) al in
    if al' == al then c0
    else mkEvar (e, al')
  | Wrap.Case { info = ci; instance = u; params = pms; predicate = p;
      invert = iv; scrutinee = c; branches = bl; _ } ->
    let pms' = Array.Fun1.Smart.map f l pms in
    let p' = map_return_predicate_with_binders g f l p in
    let iv' = map_invert (f l) iv in
    let c' = f l c in
    let bl' = map_branches_with_binders g f l bl in
    if pms' == pms && p' == p && iv' == iv && c' == c && bl' == bl then c0
    else mkCase (ci, u, pms', p', iv', c', bl')
  | Wrap.Fix { fix = (ln, (lna, tl, bl)); _ } ->
    let tl' = Array.Fun1.Smart.map f l tl in
    let l' = iterate g (Array.length tl) l in
    let bl' = Array.Fun1.Smart.map f l' bl in
    if tl' == tl && bl' == bl then c0
    else mkFix (ln,(lna,tl',bl'))
  | Wrap.CoFix { cofix = (ln,(lna,tl,bl)); _ } ->
    let tl' = Array.Fun1.Smart.map f l tl in
    let l' = iterate g (Array.length tl) l in
    let bl' = Array.Fun1.Smart.map f l' bl in
    mkCoFix (ln,(lna,tl',bl'))
  | Wrap.Array { instance = u; values = t; default = def; typ = ty; _ } ->
    let t' = Array.Fun1.Smart.map f l t in
    let def' = f l def in
    let ty' = f l ty in
    if def'==def && t==t' && ty==ty' then c0
    else mkArray(u,t',def',ty')

(*********************)
(*      Lifting      *)
(*********************)

(* The generic lifting function *)
let rec exliftn el c =
  let open Esubst in
  match unT c with
  | Wrap.Rel { index = i; _ } ->
    let j = reloc_rel i el in
    if Int.equal i j then c else mkRel j
  | _ ->
    (* a term without free de Bruijn indices is not affected *)
    if definitely_closedn 0 c then c
    else map_with_binders el_lift exliftn el c

(* [liftrec n k c] lifts by [n] the indices of [c] greater than [k], for
   [k >= 0].  As with [exliftn], when [k] is [0] at the root, an index found
   there is shifted even if it is not positive. *)
let rec liftrec n k c =
  if definitely_closedn k c then c
  else match unT c with
  | Wrap.Rel { index = i; _ } -> if i > k || Int.equal k 0 then mkRel (i + n) else c
  | _ -> map_with_binders succ (liftrec n) k c

(* Lifting the binding depth across k bindings *)

let liftn n k c =
  let open Esubst in
  match el_liftn (pred k) (el_shft n el_id) with
  | ELID -> c
  | el -> if k >= 1 then liftrec n (pred k) c else exliftn el c

let lift n = liftn n 1

type 'univs instance_compare_fn = (GlobRef.t * int) option ->
  'univs -> 'univs -> bool

type 'constr constr_compare_fn = int -> 'constr -> 'constr -> bool

(* [compare_head_gen_evar k1 k2 u s e eq leq c1 c2] compare [c1] and
   [c2] (using [k1] to expose the structure of [c1] and [k2] to expose
   the structure [c2]) using [eq] to compare the immediate subterms of
   [c1] of [c2] for conversion if needed, [leq] for cumulativity, [u]
   to compare universe instances, and [s] to compare sorts; Cast's,
   application associativity, binders name and Cases annotations are
   not taken into account. Note that as [kind1] and [kind2] are
   potentially different, we cannot use, in recursive case, the
   optimisation that physically equal arrays are equals (hence the
   calls to {!Array.equal_norefl}). *)

let eq_invert eq iv1 iv2 =
  match iv1, iv2 with
  | NoInvert, NoInvert -> true
  | NoInvert, CaseInvert _ | CaseInvert _, NoInvert -> false
  | CaseInvert {indices}, CaseInvert iv2 ->
    Array.equal eq indices iv2.indices

let eq_under_context eq (_nas1, p1) (_nas2, p2) =
  eq p1 p2

let eq_cast k1 k2 = match k1, k2 with
| VMcast, VMcast -> true
| NATIVEcast, NATIVEcast -> true
| DEFAULTcast, DEFAULTcast -> true
| (VMcast | NATIVEcast | DEFAULTcast), _ -> false

let compare_head_gen_leq_with kind1 kind2 leq_universes leq_sorts eq_evars eq leq nargs t1 t2 =
  match kind1 t1, kind2 t2 with
  | Rel n1, Rel n2 -> Int.equal n1 n2
  | Meta m1, Meta m2 -> Int.equal m1 m2
  | Var id1, Var id2 -> Id.equal id1 id2
  | Int i1, Int i2 -> Uint63.equal i1 i2
  | Float f1, Float f2 -> Float64.equal f1 f2
  | String s1, String s2 -> Pstring.equal s1 s2
  | Sort s1, Sort s2 -> leq_sorts s1 s2
  | Cast (c1, k1, t1), Cast (c2, k2, t2) ->
    leq nargs c1 c2 && eq_cast k1 k2 && leq 0 t1 t2
  | Prod (_,t1,c1), Prod (_,t2,c2) -> eq 0 t1 t2 && leq 0 c1 c2
  | Lambda (_,t1,c1), Lambda (_,t2,c2) -> eq 0 t1 t2 && eq 0 c1 c2
  | LetIn (_,b1,t1,c1), LetIn (_,b2,t2,c2) -> eq 0 b1 b2 && eq 0 t1 t2 && leq nargs c1 c2
  | App (c1, l1), App (c2, l2) ->
    let len = Array.length l1 in
    Int.equal len (Array.length l2) &&
    leq (nargs+len) c1 c2 && Array.equal_norefl (eq 0) l1 l2
  | Proj (p1,_,c1), Proj (p2,_,c2) ->
    Projection.CanOrd.equal p1 p2 && eq 0 c1 c2
  | Evar (e1,l1), Evar (e2,l2) -> eq_evars (e1, l1) (e2, l2)
  | Const (c1,u1), Const (c2,u2) ->
    (* The args length currently isn't used but may as well pass it. *)
    Constant.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.ConstRef c1, nargs)) u1 u2
  | Ind (c1,u1), Ind (c2,u2) -> Ind.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.IndRef c1, nargs)) u1 u2
  | Construct (c1,u1), Construct (c2,u2) ->
    Construct.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.ConstructRef c1, nargs)) u1 u2
  | Case (ci1,u1,pms1,(p1,_r1),iv1,c1,bl1), Case (ci2,u2,pms2,(p2,_r2),iv2,c2,bl2) ->
    (* Ignore _r1/_r2: implied by comparing p1/p2 *)
    (** FIXME: what are we doing with u1 = u2 ? *)
    Ind.CanOrd.equal ci1.ci_ind ci2.ci_ind && leq_universes (Some (GlobRef.IndRef ci1.ci_ind, 0)) u1 u2 &&
    Array.equal (eq 0) pms1 pms2 && eq_under_context (eq 0) p1 p2 &&
    eq_invert (eq 0) iv1 iv2 &&
    eq 0 c1 c2 && Array.equal (eq_under_context (eq 0)) bl1 bl2
  | Fix ((ln1, i1),(_,tl1,bl1)), Fix ((ln2, i2),(_,tl2,bl2)) ->
    Int.equal i1 i2 && Array.equal Int.equal ln1 ln2
    && Array.equal_norefl (eq 0) tl1 tl2 && Array.equal_norefl (eq 0) bl1 bl2
  | CoFix(ln1,(_,tl1,bl1)), CoFix(ln2,(_,tl2,bl2)) ->
    Int.equal ln1 ln2 && Array.equal_norefl (eq 0) tl1 tl2 && Array.equal_norefl (eq 0) bl1 bl2
  | Array(u1,t1,def1,ty1), Array(u2,t2,def2,ty2) ->
    leq_universes None u1 u2 &&
    Array.equal_norefl (eq 0) t1 t2 &&
    eq 0 def1 def2 && eq 0 ty1 ty2
  | (Rel _ | Meta _ | Var _ | Sort _ | Cast _ | Prod _ | Lambda _ | LetIn _ | App _
    | Proj _ | Evar _ | Const _ | Ind _ | Construct _ | Case _ | Fix _
    | CoFix _ | Int _ | Float _ | String _ | Array _), _ -> false

(* The same on nodes: [node1] and [node2] expose the nodes of the terms, and
   no view is allocated. *)
let compare_head_nodes_leq_with node1 node2 leq_universes leq_sorts eq_evars eq leq nargs t1 t2 =
  match node1 t1, node2 t2 with
  | Wrap.Rel { index = n1; _ }, Wrap.Rel { index = n2; _ } -> Int.equal n1 n2
  | Wrap.Meta { meta = m1; _ }, Wrap.Meta { meta = m2; _ } -> Int.equal m1 m2
  | Wrap.Var { id = id1; _ }, Wrap.Var { id = id2; _ } -> Id.equal id1 id2
  | Wrap.Int { value = i1; _ }, Wrap.Int { value = i2; _ } -> Uint63.equal i1 i2
  | Wrap.Float { value = f1; _ }, Wrap.Float { value = f2; _ } -> Float64.equal f1 f2
  | Wrap.String { value = s1; _ }, Wrap.String { value = s2; _ } -> Pstring.equal s1 s2
  | Wrap.Sort { sort = s1; _ }, Wrap.Sort { sort = s2; _ } -> leq_sorts s1 s2
  | Wrap.Cast { term = c1; kind = k1; typ = t1; _ }, Wrap.Cast { term = c2; kind = k2; typ = t2; _ } ->
    leq nargs c1 c2 && eq_cast k1 k2 && leq 0 t1 t2
  | Wrap.Prod { typ = t1; body = c1; _ }, Wrap.Prod { typ = t2; body = c2; _ } ->
    eq 0 t1 t2 && leq 0 c1 c2
  | Wrap.Lambda { typ = t1; body = c1; _ }, Wrap.Lambda { typ = t2; body = c2; _ } ->
    eq 0 t1 t2 && eq 0 c1 c2
  | Wrap.LetIn { value = b1; typ = t1; body = c1; _ },
    Wrap.LetIn { value = b2; typ = t2; body = c2; _ } ->
    eq 0 b1 b2 && eq 0 t1 t2 && leq nargs c1 c2
  | Wrap.App { head = c1; args = l1; _ }, Wrap.App { head = c2; args = l2; _ } ->
    let len = Array.length l1 in
    Int.equal len (Array.length l2) &&
    leq (nargs+len) c1 c2 && Array.equal_norefl (eq 0) l1 l2
  | Wrap.Proj { proj = p1; term = c1; _ }, Wrap.Proj { proj = p2; term = c2; _ } ->
    Projection.CanOrd.equal p1 p2 && eq 0 c1 c2
  | Wrap.Evar { evar = (e1,l1); _ }, Wrap.Evar { evar = (e2,l2); _ } -> eq_evars (e1, l1) (e2, l2)
  | Wrap.Const { constant = (c1,u1); _ }, Wrap.Const { constant = (c2,u2); _ } ->
    (* The args length currently isn't used but may as well pass it. *)
    Constant.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.ConstRef c1, nargs)) u1 u2
  | Wrap.Ind { inductive = (c1,u1); _ }, Wrap.Ind { inductive = (c2,u2); _ } ->
    Ind.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.IndRef c1, nargs)) u1 u2
  | Wrap.Construct { constructor = (c1,u1); _ }, Wrap.Construct { constructor = (c2,u2); _ } ->
    Construct.CanOrd.equal c1 c2 && leq_universes (Some (GlobRef.ConstructRef c1, nargs)) u1 u2
  | Wrap.Case { info = ci1; instance = u1; params = pms1; predicate = (p1,_r1);
      invert = iv1; scrutinee = c1; branches = bl1; _ },
      Wrap.Case { info = ci2; instance = u2; params = pms2; predicate = (p2,_r2);
      invert = iv2; scrutinee = c2; branches = bl2; _ } ->
    (* Ignore _r1/_r2: implied by comparing p1/p2 *)
    (** FIXME: what are we doing with u1 = u2 ? *)
    Ind.CanOrd.equal ci1.ci_ind ci2.ci_ind && leq_universes (Some (GlobRef.IndRef ci1.ci_ind, 0)) u1 u2 &&
    Array.equal (eq 0) pms1 pms2 && eq_under_context (eq 0) p1 p2 &&
    eq_invert (eq 0) iv1 iv2 &&
    eq 0 c1 c2 && Array.equal (eq_under_context (eq 0)) bl1 bl2
  | Wrap.Fix { fix = ((ln1, i1),(_,tl1,bl1)); _ }, Wrap.Fix { fix = ((ln2, i2),(_,tl2,bl2)); _ } ->
    Int.equal i1 i2 && Array.equal Int.equal ln1 ln2
    && Array.equal_norefl (eq 0) tl1 tl2 && Array.equal_norefl (eq 0) bl1 bl2
  | Wrap.CoFix { cofix = (ln1,(_,tl1,bl1)); _ }, Wrap.CoFix { cofix = (ln2,(_,tl2,bl2)); _ } ->
    Int.equal ln1 ln2 && Array.equal_norefl (eq 0) tl1 tl2 && Array.equal_norefl (eq 0) bl1 bl2
  | Wrap.Array { instance = u1; values = t1; default = def1; typ = ty1; _ },
    Wrap.Array { instance = u2; values = t2; default = def2; typ = ty2; _ } ->
    leq_universes None u1 u2 &&
    Array.equal_norefl (eq 0) t1 t2 &&
    eq 0 def1 def2 && eq 0 ty1 ty2
  | (Wrap.Rel _ | Wrap.Meta _ | Wrap.Var _ | Wrap.Sort _ | Wrap.Cast _ | Wrap.Prod _ | Wrap.Lambda _ | Wrap.LetIn _ | Wrap.App _
    | Wrap.Proj _ | Wrap.Evar _ | Wrap.Const _ | Wrap.Ind _ | Wrap.Construct _ | Wrap.Case _ | Wrap.Fix _
    | Wrap.CoFix _ | Wrap.Int _ | Wrap.Float _ | Wrap.String _ | Wrap.Array _), _ -> false

(* [compare_head_gen u s f c1 c2] compare [c1] and [c2] using [f] to
   compare the immediate subterms of [c1] of [c2] if needed, [u] to
   compare universe instances and [s] to compare sorts; Cast's,
   application associativity, binders name and Cases annotations are
   not taken into account.

   [compare_head_gen_with] is a variant taking kind-of-term functions,
   to expose subterms of [c1] and [c2], as arguments. *)

let compare_head_gen eq_universes eq_sorts eq_evars eq t1 t2 =
  compare_head_nodes_leq_with unT unT eq_universes eq_sorts eq_evars eq eq t1 t2

(*******************************)
(*  alpha conversion functions *)
(*******************************)

(* alpha conversion : ignore print names and casts *)

let eq_existential eq (evk1, args1) (evk2, args2) =
  Evar.equal evk1 evk2 && SList.equal eq args1 args2

let rec eq_constr nargs m n =
  (m == n) || compare_head_gen (fun _ -> Instance.equal) Sorts.equal (eq_existential (eq_constr 0)) eq_constr nargs m n

let equal n m =
  n == m || (not (hash_differs n m) && eq_constr 0 m n)

let eq_constr_univs univs m n =
  if m == n then true
  else if hash_differs m n then false
  else
    let eq_universes _ = UGraph.check_eq_instances Sorts.Quality.equal univs in
    let eq_sorts s1 s2 = s1 == s2 || UGraph.check_eq_sort Sorts.Quality.equal univs s1 s2 in
    let rec eq_constr' nargs m n =
      m == n ||	compare_head_gen eq_universes eq_sorts (eq_existential (eq_constr' 0)) eq_constr' nargs m n
    in compare_head_gen eq_universes eq_sorts (eq_existential (eq_constr' 0)) eq_constr' 0 m n

let leq_constr_univs univs m n =
  if m == n then true
  else if hash_differs m n then false
  else
    let eq_universes _ = UGraph.check_eq_instances Sorts.Quality.equal univs in
    let eq_sorts s1 s2 = s1 == s2 ||
      UGraph.check_eq_sort Sorts.Quality.equal univs s1 s2 in
    let leq_sorts s1 s2 = s1 == s2 ||
      UGraph.check_leq_sort Sorts.Quality.equal univs s1 s2 in
    let rec eq_constr' nargs m n =
      m == n || compare_head_gen eq_universes eq_sorts (eq_existential (eq_constr' 0)) eq_constr' nargs m n
    in
    let rec compare_leq nargs m n =
      compare_head_nodes_leq_with unT unT eq_universes leq_sorts (eq_existential (eq_constr' 0)) eq_constr' leq_constr' nargs m n
    and leq_constr' nargs m n = m == n || compare_leq nargs m n in
    compare_leq 0 m n

(*******************)
(*  hash-consing   *)
(*******************)

(* Hash-consing of [constr] does not use the module [Hashcons] because
   [Hashcons] is not efficient on deep tree-like data
   structures. Indeed, [Hashcons] is based the (very efficient)
   generic hash function [Hashtbl.hash], which computes the hash key
   through a depth bounded traversal of the data structure to be
   hashed. As a consequence, for a deep [constr] like the natural
   number 1000 (S (S (... (S O)))), the same hash is assigned to all
   the sub [constr]s greater than the maximal depth handled by
   [Hashtbl.hash]. This entails a huge number of collisions in the
   hash table and leads to cubic hash-consing in this worst-case.

   In order to compute a hash key that is independent of the data
   structure depth while being constant-time, an incremental hashing
   function must be devised. A standard implementation creates a cache
   of the hashing function by decorating each node of the hash-consed
   data structure with its hash key. In that case, the hash function
   can deduce the hash key of a toplevel data structure by a local
   computation based on the cache held on its substructures.
   Unfortunately, this simple implementation introduces a space
   overhead that is damageable for the hash-consing of small [constr]s
   (the most common case). One can think of an heterogeneous
   distribution of caches on smartly chosen nodes, but this is forbidden
   by the use of generic equality in Rocq source code. (Indeed, this forces
   each [constr] to have a unique canonical representation.)

   Given that hash-consing proceeds inductively, we can nonetheless
   computes the hash key incrementally during hash-consing by changing
   a little the signature of the hash-consing function: it now returns
   both the hash-consed term and its hash key. This simple solution is
   implemented in the following code: it does not introduce a space
   overhead in [constr], that's why the efficiency is unchanged for
   small [constr]s. Besides, it does handle deep [constr]s without
   introducing an unreasonable number of collisions in the hash table.
   Some benchmarks make us think that this implementation of
   hash-consing is linear in the size of the hash-consed data
   structure for our daily use of Rocq.
*)

let array_eqeq t1 t2 =
  t1 == t2 ||
  (Int.equal (Array.length t1) (Array.length t2) &&
   let rec aux i =
     (Int.equal i (Array.length t1)) || (t1.(i) == t2.(i) && aux (i + 1))
   in aux 0)

let invert_eqeq iv1 iv2 =
  match iv1, iv2 with
  | NoInvert, NoInvert -> true
  | NoInvert, CaseInvert _ | CaseInvert _, NoInvert -> false
  | CaseInvert {indices=i1}, CaseInvert {indices=i2} ->
    i1 == i2

let hasheq_ctx (nas1, c1) (nas2, c2) =
  array_eqeq nas1 nas2 && c1 == c2

let hasheq_kind t1 t2 =
  match t1, t2 with
    | Rel n1, Rel n2 -> n1 == n2
    | Meta m1, Meta m2 -> m1 == m2
    | Var id1, Var id2 -> id1 == id2
    | Sort s1, Sort s2 -> s1 == s2
    | Cast (c1,k1,t1), Cast (c2,k2,t2) -> c1 == c2 && k1 == k2 && t1 == t2
    | Prod (n1,t1,c1), Prod (n2,t2,c2) -> n1 == n2 && t1 == t2 && c1 == c2
    | Lambda (n1,t1,c1), Lambda (n2,t2,c2) -> n1 == n2 && t1 == t2 && c1 == c2
    | LetIn (n1,b1,t1,c1), LetIn (n2,b2,t2,c2) ->
      n1 == n2 && b1 == b2 && t1 == t2 && c1 == c2
    | App (c1,l1), App (c2,l2) -> c1 == c2 && array_eqeq l1 l2
    | Proj (p1,r1,c1), Proj(p2,r2,c2) -> p1 == p2 && r1 == r2 && c1 == c2
    | Evar (e1,l1), Evar (e2,l2) -> e1 == e2 && SList.equal (==) l1 l2
    | Const (c1,u1), Const (c2,u2) -> c1 == c2 && u1 == u2
    | Ind (ind1,u1), Ind (ind2,u2) -> ind1 == ind2 && u1 == u2
    | Construct (cstr1,u1), Construct (cstr2,u2) -> cstr1 == cstr2 && u1 == u2
    | Case (ci1,u1,pms1,(p1,r1),iv1,c1,bl1), Case (ci2,u2,pms2,(p2,r2),iv2,c2,bl2) ->
      (** FIXME: use deeper equality for contexts *)
      u1 == u2 && array_eqeq pms1 pms2 &&
      ci1 == ci2 && hasheq_ctx p1 p2 && r1 == r2 &&
      invert_eqeq iv1 iv2 && c1 == c2 && Array.equal hasheq_ctx bl1 bl2
    | Fix ((ln1, i1),(lna1,tl1,bl1)), Fix ((ln2, i2),(lna2,tl2,bl2)) ->
      Int.equal i1 i2
      && Array.equal Int.equal ln1 ln2
      && array_eqeq lna1 lna2
      && array_eqeq tl1 tl2
      && array_eqeq bl1 bl2
    | CoFix(ln1,(lna1,tl1,bl1)), CoFix(ln2,(lna2,tl2,bl2)) ->
      Int.equal ln1 ln2
      && array_eqeq lna1 lna2
      && array_eqeq tl1 tl2
      && array_eqeq bl1 bl2
    | Int i1, Int i2 -> i1 == i2
    | Float f1, Float f2 -> Float64.equal f1 f2
    | String s1, String s2 -> Pstring.equal s1 s2
    | Array(u1,t1,def1,ty1), Array(u2,t2,def2,ty2) ->
      u1 == u2 && def1 == def2 && ty1 == ty2 && array_eqeq t1 t2
    | (Rel _ | Meta _ | Var _ | Sort _ | Cast _ | Prod _ | Lambda _ | LetIn _
      | App _ | Proj _ | Evar _ | Const _ | Ind _ | Construct _ | Case _
      | Fix _ | CoFix _ | Int _ | Float _ | String _ | Array _), _ -> false

let hasheq t1 t2 = hasheq_kind (kind t1) (kind t2)

(** Note that the following Make has the side effect of creating
    once and for all the table we'll use for hash-consing all constr *)

module HashsetTerm =
  Hashset.Make(struct type t = constr let eq = hasheq end)

module HashsetTermArray =
  Hashset.Make(struct type t = constr array let eq = array_eqeq end)

let term_table = HashsetTerm.create 19991
(* The associative table to hashcons terms. *)

let term_array_table = HashsetTermArray.create 4999
(* The associative table to hashcons term arrays. *)

open Hashset.Combine

let hash_cast_kind = function
| VMcast -> 0
| NATIVEcast -> 1
| DEFAULTcast -> 2

module CaseinfoHash =
struct
  type t = case_info
  open Hashset.Combine
  let hash_pp_info info =
    let h1 = match info.style with
    | LetStyle -> 0
    | IfStyle -> 1
    | LetPatternStyle -> 2
    | MatchStyle -> 3
    in
    h1
  let hash ~hind ci =
    let h1 = hind in
    let h2 = Int.hash ci.ci_npar in
    let h3 = Array.fold_left combine 0 ci.ci_cstr_ndecls in
    let h4 = Array.fold_left combine 0 ci.ci_cstr_nargs in
    let h5 = hash_pp_info ci.ci_pp_info in
    combine5 h1 h2 h3 h4 h5
  let hashcons ci =
    let hind, ind = hcons_ind ci.ci_ind in
    hash ~hind ci, { ci with ci_ind = ind }
  let pp_info_equal info1 info2 =
    info1.style == info2.style
  let eq ci ci' =
    ci.ci_ind == ci'.ci_ind &&
    Int.equal ci.ci_npar ci'.ci_npar &&
    Array.equal Int.equal ci.ci_cstr_ndecls ci'.ci_cstr_ndecls && (* we use [Array.equal] on purpose *)
    Array.equal Int.equal ci.ci_cstr_nargs ci'.ci_cstr_nargs && (* we use [Array.equal] on purpose *)
    pp_info_equal ci.ci_pp_info ci'.ci_pp_info  (* we use (=) on purpose *)
end

module Hcaseinfo = Hashcons.Make(CaseinfoHash)

let hcons_caseinfo = Hashcons.simple_hcons Hcaseinfo.generate Hcaseinfo.hcons ()

module Hannotinfo = struct
    type t = Name.t binder_annot
    let eq = eq_annot (fun na1 na2 -> na1 == na2) Sorts.relevance_equal
    let hashcons {binder_name=na;binder_relevance=r} =
      let hna, na = Name.hcons na in
      let h = Hashset.Combine.combinesmall (Sorts.relevance_hash r) hna in
      h, {binder_name=na;binder_relevance=r}
  end
module Hannot = Hashcons.Make(Hannotinfo)

let hcons_annot = Hashcons.simple_hcons Hannot.generate Hannot.hcons ()

let dbg = CDebug.create ~name:"hcons" ()

module GenHCons(C:sig
    type t
    val kind : t -> (t, t, Sorts.t, Instance.t, Sorts.relevance) kind_of_term
    val self : t -> constr
    val refcount : t -> int

    val via_hconstr : bool

    module Tbl : sig
      val find_opt : t -> (int * constr) option
      val add : t -> int * constr -> unit
    end
  end) = struct
open C

let steps = ref 0

let hashcons_array2 hcons a a' =
  assert (Array.length a = Array.length a');
  CArray.Smart.fold_left_map_i (fun i h _ ->
      let hx, x = hcons (Array.unsafe_get a' i) in
      combine hx h, x)
    0
    a

let rec hash_term (t : t) : int * (constr,constr,_,_,_) kind_of_term =
  match kind t with
  | Var i ->
    let hi, i = Id.hcons i in
    (combinesmall 1 hi, Var i)
  | Sort s ->
    let hs, s = Sorts.hcons s in
    (combinesmall 2 hs, Sort s)
  | Cast (c, k, t) ->
    let hc, c = sh_rec c in
    let ht, t = sh_rec t in
    (combinesmall 3 (combine3 hc (hash_cast_kind k) ht), Cast (c, k, t))
  | Prod (na,t,c) ->
    let hna, na = hcons_annot na
    and ht, t = sh_rec t
    and hc, c = sh_rec c in
    (combinesmall 4 (combine3 hna ht hc), Prod (na, t, c))
  | Lambda (na,t,c) ->
    let hna, na = hcons_annot na
    and ht, t = sh_rec t
    and hc, c = sh_rec c in
    (combinesmall 5 (combine3 hna ht hc), Lambda (na, t, c))
  | LetIn (na,b,t,c) ->
    let hna, na = hcons_annot na
    and hb, b = sh_rec b
    and ht, t = sh_rec t
    and hc, c = sh_rec c in
    (combinesmall 6 (combine4 hna hb ht hc), LetIn (na, b, t, c))
  | App (c,l) ->
    let _, cl = destApp (self t) in
    let hc, c = sh_rec c in
    let hl, l = hash_term_array cl l in
    (combinesmall 7 (combine hl hc), App (c,l))
  | Evar _ -> assert false
  | Const (c,u) ->
    let hc, c' = hcons_con c in
    let hu, u' = Instance.hcons u in
    (combinesmall 9 (combine hc hu), Const (c', u'))
  | Ind (ind,u) ->
    let hind, ind' = hcons_ind ind in
    let hu, u' = Instance.hcons u in
    (combinesmall 10 (combine hind hu), Ind (ind', u'))
  | Construct (c,u) ->
    let hc, c' = hcons_construct c in
    let hu, u' = Instance.hcons u in
    (combinesmall 11 (combine hc hu), Construct (c', u'))
  | Case (ci,u,pms,(p,r),iv,c,bl) ->
    (** FIXME: use a dedicated hashconsing structure *)
    let hcons_ctx (lna, c) =
      let hna, lna = hashcons_array2 hcons_annot lna lna in
      let hc, c = sh_rec c in
      combine hna hc, (lna, c)
    in
    (* XXX use hci? *)
    let _hci, ci = hcons_caseinfo ci in
    let hu, u = Instance.hcons u in
    let _,_,cpms,_,civ,_,cbl = destCase (self t) in
    let hpms,pms = hash_term_array cpms pms in
    let hp, p = hcons_ctx p in
    let hiv, iv = sh_invert civ iv in
    let hc, c = sh_rec c in
    let hbl, cbl = hashcons_array2 hcons_ctx cbl bl in
    let hbl = combine (combine hc (combine hiv (combine hpms (combine hu hp)))) hbl in
    (combinesmall 12 hbl, Case (ci, u, pms, (p,r), iv, c, cbl))
  | Fix (ln,(lna,tl,bl)) ->
    let _, (_,ctl,cbl) = destFix (self t) in
    let hbl,bl = hash_term_array cbl bl in
    let htl,tl = hash_term_array ctl tl in
    let hna, lna = Hashcons.hashcons_array hcons_annot lna in
    let h = combine3 hna hbl htl in
    (combinesmall 13 h, Fix (ln,(lna,tl,bl)))
  | CoFix(ln,(lna,tl,bl)) ->
    let _, (_,ctl,cbl) = destCoFix (self t) in
    let hbl,bl = hash_term_array cbl bl in
    let htl,tl = hash_term_array ctl tl in
    let hna, lna = Hashcons.hashcons_array hcons_annot lna in
    let h = combine3 hna hbl htl in
    (combinesmall 14 h, CoFix (ln,(lna,tl,bl)))
  | Meta n as t ->
    (combinesmall 15 n, t)
  | Rel n as t ->
    (combinesmall 16 n, t)
  | Proj (p,r,c) ->
    let hc, c' = sh_rec c in
    let hp, p' = Projection.hcons p in
    (combinesmall 17 (combine hp hc), Proj (p', r, c'))
  | Int i as t ->
    let (h,l) = Uint63.to_int2 i in
    (combinesmall 18 (combine h l), t)
  | Float f as t -> (combinesmall 19 (Float64.hash f), t)
  | String s as t -> (combinesmall 20 (Pstring.hash s), t)
  | Array (u,ar,def,ty) ->
    let _,car,_,_ = destArray (self t) in
    let hu, u = Instance.hcons u in
    let ht, t = hash_term_array car ar in
    let hdef, def = sh_rec def in
    let hty, ty = sh_rec ty in
    let h = combine4 hu ht hdef hty in
    (combinesmall 21 h, Array(u,t,def,ty))

and sh_invert civ iv = match civ, iv with
  | NoInvert, NoInvert -> 0, NoInvert
  | CaseInvert {indices=cindices}, CaseInvert {indices;} ->
    let ha, indices = hash_term_array cindices indices in
    combinesmall 1 ha, CaseInvert {indices;}
  | (NoInvert | CaseInvert _), _ -> assert false

and sh_rec_main t =
  let (h, y) = hash_term t in
  (h, HashsetTerm.repr h (T ((View.wrap [@inlined never]) y)) term_table)

and sh_rec t =
  incr steps;
  if refcount t = 1 then sh_rec_main t
  else match Tbl.find_opt t with
    | Some res -> res
    | None ->
      let res = sh_rec_main t in
      Tbl.add t res;
      res

(* Note : During hash-cons of arrays, we modify them *in place* *)

and hash_term_array ct t =
  let h, ct = hashcons_array2 sh_rec ct t in
  (h, HashsetTermArray.repr h ct term_array_table)

let hcons t = NewProfile.profile "Constr.hcons" (fun () -> sh_rec t) ()

let hcons t =
  steps := 0;
  let t = hcons t in
  dbg Pp.(fun () ->
      let open Hashset in
      let stats = HashsetTerm.stats term_table in
      v 0 (
        str "via hconstr = " ++ bool via_hconstr ++ spc() ++
        str "steps = " ++ int !steps ++ spc() ++
        str "num_bindings = " ++ int stats.num_bindings ++ spc() ++
        str "num_buckets = " ++ int stats.num_buckets ++ spc() ++
        str "max_bucket_length = " ++ int stats.max_bucket_length
      )
    );
  t

end

module HCons = GenHCons(struct
    type t = constr
    let kind = kind
    let self x = x
    let refcount _ = 1

    let via_hconstr = false

    module Tbl = struct
      let find_opt _ = None
      let add _ _ : unit = assert false
    end
  end)

  (* Make sure our statically allocated Rels (1 to 16) are considered
     as canonical, and hence hash-consed to themselves *)
let () = ignore (HCons.hash_term_array rels rels)

let hcons = HCons.hcons

(* let hcons_types = hcons_constr *)

type rel_declaration = (constr, types, Sorts.relevance) Context.Rel.Declaration.pt
type named_declaration = (constr, types, Sorts.relevance) Context.Named.Declaration.pt
type rel_context = rel_declaration list
type named_context = named_declaration list

(** Minimalistic constr printer, typically for debugging *)

let debug_print_fix pr_constr ((t,i),(lna,tl,bl)) =
  let open Pp in
  let fixl = Array.mapi (fun i na -> (na.binder_name,t.(i),tl.(i),bl.(i))) lna in
  hov 1
      (str"fix " ++ int i ++ spc() ++  str"{" ++
         v 0 (prlist_with_sep spc (fun (na,i,ty,bd) ->
           Name.print na ++ str"/" ++ int i ++ str":" ++ pr_constr ty ++
           cut() ++ str":=" ++ pr_constr bd) (Array.to_list fixl)) ++
         str"}")

let pr_puniverses p u =
  if UVars.Instance.is_empty u then p
  else Pp.(p ++ str"(*" ++ UVars.Instance.pr Sorts.raw_printer u ++ str"*)")

let rec debug_print c =
  let open Pp in
  match kind c with
  | Rel n -> str "#"++int n
  | Meta n -> str "Meta(" ++ int n ++ str ")"
  | Var id -> Id.print id
  | Sort s -> Sorts.debug_print s
  | Cast (c,_, t) -> hov 1
      (str"(" ++ debug_print c ++ cut() ++
       str":" ++ debug_print t ++ str")")
  | Prod (na,t,c) -> hov 1
      (str"forall " ++ Name.print na.binder_name ++ str" :" ++
       spc() ++ debug_print t ++ str"," ++ spc() ++ debug_print c)
  | Lambda (na,t,c) -> hov 1
      (str"fun " ++ Name.print na.binder_name ++ str" :" ++
       spc() ++ debug_print t ++ str" =>" ++ spc() ++ debug_print c)
  | LetIn (na,b,t,c) -> hov 0
      (str"let " ++ Name.print na.binder_name ++ str " :" ++
        spc() ++ debug_print t ++ str":=" ++ spc() ++
        debug_print b ++ str" in" ++ brk(1,2) ++ debug_print c)
  | App (c,l) ->  hov 1
      (str"(" ++ debug_print c ++ spc() ++
       prlist_with_sep spc debug_print (Array.to_list l) ++ str")")
  | Evar (e,l) ->
    let pro = function None -> str "?" | Some c -> debug_print c in
    hov 1
      (str"Evar#" ++ int (Evar.repr e) ++ str"{" ++
       prlist_with_sep spc pro (SList.to_list l) ++str"}")
  | Const (c,u) -> str"Cst(" ++ pr_puniverses (Constant.debug_print c) u ++ str")"
  | Ind ((sp,i),u) -> str"Ind(" ++ pr_puniverses (MutInd.print sp ++ str"," ++ int i) u ++ str")"
  | Construct (((sp,i),j),u) ->
      str"Constr(" ++ pr_puniverses (MutInd.print sp ++ str"," ++ int i ++ str"," ++ int j) u ++ str")"
  | Proj (p,_r,c) ->
    str"Proj(" ++ Projection.debug_print p ++ str"," ++ debug_print c ++ str")"
  | Case (_ci,_u,pms,(p,_),iv,c,bl) ->
    let pr_ctx (nas, c) =
      hov 2 (hov 0 (prvect (fun na -> Name.print na.binder_name ++ spc ()) nas ++ str "|-") ++ spc () ++
        debug_print c)
    in
    v 0 (hv 0 (str"Case" ++ brk (1,1) ++
             debug_print c ++ spc () ++ str "params" ++ brk (1,1) ++ prvect (fun x -> spc () ++ debug_print x) pms ++
             spc () ++ str"return"++ brk (1,1) ++ pr_ctx p ++ debug_invert iv ++ spc () ++ str"with") ++
       prvect (fun b -> spc () ++ pr_ctx b) bl ++
       spc () ++ str"end")
  | Fix f -> debug_print_fix debug_print f
  | CoFix(i,(lna,tl,bl)) ->
      let fixl = Array.mapi (fun i na -> (na,tl.(i),bl.(i))) lna in
      hov 1
        (str"cofix " ++ int i ++ spc() ++  str"{" ++
         v 0 (prlist_with_sep spc (fun (na,ty,bd) ->
           Name.print na.binder_name ++ str":" ++ debug_print ty ++
           cut() ++ str":=" ++ debug_print bd) (Array.to_list fixl)) ++
         str"}")
  | Int i -> str"Int("++str (Uint63.to_string i) ++ str")"
  | Float i -> str"Float("++str (Float64.to_string i) ++ str")"
  | String s -> str"String("++str (Printf.sprintf "%S" (Pstring.to_string s)) ++ str")"
  | Array(u,t,def,ty) -> str"Array(" ++ prlist_with_sep pr_comma debug_print (Array.to_list t) ++ str" | "
      ++ debug_print def ++ str " : " ++ debug_print ty
      ++ str")@{" ++ UVars.Instance.pr Sorts.raw_printer u ++ str"}"

and debug_invert = let open Pp in function
  | NoInvert -> mt()
  | CaseInvert {indices;} ->
    spc() ++ str"Invert {indices=" ++
    prlist_with_sep spc debug_print (Array.to_list indices) ++ str "} "
