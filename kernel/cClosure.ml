(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(* Created by Bruno Barras with Benjamin Werner's account to implement
   a call-by-value conversion algorithm and a lazy reduction machine
   with sharing, Nov 1996 *)
(* Addition of zeta-reduction (let-in contraction) by Hugo Herbelin, Oct 2000 *)
(* Call-by-value machine moved to cbv.ml, Mar 01 *)
(* Additional tools for module subtyping by Jacek Chrzaszcz, Aug 2002 *)
(* Extension with closure optimization by Bruno Barras, Aug 2003 *)
(* Support for evar reduction by Bruno Barras, Feb 2009 *)
(* Miscellaneous other improvements by Bruno Barras, 1997-2009 *)

(* This file implements a lazy reduction for the Calculus of Inductive
   Constructions *)

[@@@ocaml.warning "+4"]

open CErrors
open Util
open Names
open Constr
open Declarations
open Context
open Environ
open Vars
open Esubst
open RedFlags

module RelDecl = Context.Rel.Declaration
module NamedDecl = Context.Named.Declaration

type mode = Conversion | Reduction
(* In conversion mode we can introduce FIrrelevant terms.
   Invariants of the conversion mode:
   - the only irrelevant terms as returned by [knr] are either [FIrrelevant],
     [FLambda], [FFlex] or [FRel].
   - the stack never contains irrelevant-producing nodes i.e. [Zproj], [ZFix]
     and [ZcaseT] are all relevant
*)

(**********************************************************************)
(* Lazy reduction: the one used in kernel operations                  *)

(* type of shared terms. fconstr and frterm are mutually recursive.
 * Clone of the constr structure, but completely mutable, and
 * annotated with reduction state (reducible or not).
 *  - FLIFT is a delayed shift; allows sharing between 2 lifted copies
 *    of a given term.
 *  - FCLOS is a delayed substitution applied to a constr
 *  - FLOCKED is used to erase the content of a reference that must
 *    be updated. This is to allow the garbage collector to work
 *    before the term is computed.
 *)

(* Ntrl means the term is in βιδζ head normal form and cannot create a redex
     when substituted
   Cstr means the term is in βιδζ head normal form and that it can
     create a redex when substituted (i.e. constructor, fix, lambda)
   Red is used for terms that might be reduced
*)
type red_state = Ntrl | Cstr | Red

let neutr = function Ntrl -> Ntrl | Red | Cstr -> Red
let is_red = function Red -> true | Ntrl | Cstr -> false

type table_key = Constant.t UVars.puniverses tableKey

type evar_repack = Evar.t * constr list -> constr

(* XXX why option? currently Some [] is invalid so if we use just list
   [] would mean what None currently means *)
type current_context = GlobRef.t list option
(* seems not to matter sometimes, particularly on FApp terms?
   seems to matter for flambda, zcase, zfix (or I guess the ffix in zfix)

   probably incorrect in rewrite rule code (RedPattern)
*)

type fid = int
(* Id for for fresh [fconstr]s : they don't appear in any cache entry yet. *)
let default_fid = 0

module type FConstrT = sig
  type 't t
  val mkf : current_context -> red_state -> 't -> 't t
  val fmark : _ t -> red_state
  val set_fmark : _ t -> red_state -> unit
  val fterm : 't t -> 't
  val set_fterm : 't t -> 't -> unit
  val with_term : _ t -> 't -> 't t
  val fctx : _ t -> current_context
  val set_fctx : _ t -> current_context -> unit

  (* Stable cell id for the conversion cache; Conv.default_fid = unassigned.
     Preserved by in-place [update], reset by copies. *)
  val fid : _ t -> fid
  val set_fid : _ t -> fid -> unit
  type 'a withctx
  val cval : 'a withctx -> 'a
  val cctx : _ withctx -> current_context
  val mkc : current_context -> 'a -> 'a withctx
end

module FConstrNoProf : FConstrT = struct
  type 't t = {
    mutable mark : red_state;
    mutable term: 't;
    mutable fid : fid;
  }

  let[@inline] mkf _ctx mark term = { mark; term; fid = default_fid }
  let[@inline] fmark x = x.mark
  let[@inline] set_fmark x m = x.mark <- m
  let[@inline] fterm x = x.term
  let[@inline] set_fterm x t = x.term <- t
  let[@inline] with_term x t = { x with term = t; fid = default_fid }
  let[@inline] fctx _ = None
  let[@inline] set_fctx _ _ = ()
  let[@inline] fid x = x.fid
  let[@inline] set_fid x f = x.fid <- f

  type 'a withctx = 'a
  let[@inline] cval x = x
  let[@inline] cctx _ = None
  let[@inline] mkc _ x = x
end

module FConstrProf : FConstrT = struct
  type 't t = {
    mutable mark : red_state;
    mutable term: 't;
    mutable ctx : current_context;
    mutable fid : fid;
  }

  let[@inline] mkf ctx mark term = { ctx; mark; term; fid = default_fid }
  let[@inline] fmark x = x.mark
  let[@inline] set_fmark x m = x.mark <- m
  let[@inline] fterm x = x.term
  let[@inline] set_fterm x t = x.term <- t
  let[@inline] with_term x t = { x with term = t; fid = default_fid }
  let[@inline] fctx x = x.ctx
  let[@inline] set_fctx x c = x.ctx <- c
  let[@inline] fid x = x.fid
  let[@inline] set_fid x f = x.fid <- f

  type 'a withctx = current_context * 'a
  let[@inline] cval (_,x) = x
  let[@inline] cctx (c,_) = c
  let[@inline] mkc c x = (c, x)
end

module FConstr0 =
  (val if Coq_config.lazy_profile then
      (module FConstrProf : FConstrT)
    else (module FConstrNoProf : FConstrT))

open FConstr0

type 'a withctx = 'a FConstr0.withctx
let cctx = cctx
let cval = cval
let mkc = mkc

type fconstr = fterm FConstr0.t

and fterm =
  | FRel of int
  | FAtom of constr (* Metas and Sorts *)
  | FFlex of table_key
  | FInd of pinductive
  | FConstruct of pconstructor * fconstr array
  | FApp of fconstr * fconstr array
  | FProj of Projection.t * Sorts.relevance * fconstr
  | FFix of fixpoint * usubs
  | FCoFix of cofixpoint * usubs
  | FCaseT of case_info * UVars.Instance.t * constr array * case_return * fconstr * case_branch array * usubs (* predicate and branches are closures *)
  | FCaseInvert of case_info * UVars.Instance.t * constr array * case_return * finvert * fconstr * case_branch array * usubs
  | FLambda of int * (Name.t binder_annot * constr) list * constr * usubs
  | FProd of Name.t binder_annot * fconstr * constr * usubs
  | FLetIn of Name.t binder_annot * fconstr * fconstr * constr * usubs
  | FEvar of Evar.t * constr list * usubs * evar_repack
  | FInt of Uint63.t
  | FFloat of Float64.t
  | FString of Pstring.t
  | FArray of UVars.Instance.t * fconstr Parray.t * fconstr * int (* lift *)
  | FLIFT of int * fconstr
  | FCLOS of constr * usubs
  | FIrrelevant
  | FLOCKED

and subs_content =
  | Regular of fconstr
  | HigherOrder of int * fconstr

and usubs = subs_content subs UVars.puniverses

and finvert = fconstr array

let get_invert fiv = fiv

let fterm_of = fterm
let set_ntrl v = set_fmark v Ntrl

(* Could issue a warning if no is still Red, pointing out that we loose
   sharing. *)
let update v1 mark ctx t =
  set_fmark v1 mark; set_fterm v1 t; set_fctx v1 ctx

let update_with v1 v2 =
  update v1 (fmark v2) (fctx v2) (fterm v2)

let rec strip_flift k v = match fterm_of v with
| FLIFT (n, v') -> strip_flift (k + n) v'
| FRel _ | FAtom _ | FFlex _ | FInd _ | FConstruct _ | FApp _ | FProj _
| FFix _ | FCoFix _ | FCaseT _ | FCaseInvert _ | FLambda _ | FProd _
| FLetIn _ | FEvar _ | FInt _ | FFloat _ | FString _ | FArray _
| FCLOS _ | FIrrelevant | FLOCKED -> (k, v)

module LiftTbl = Hashtbl.Make(struct
  type t = lift
  let equal = eq_lift
  let hash = hash_lift

end)

module type ConvCache = sig
  type t

  type cache_res = CSuccess | CFailure | CAbsent
  type conv_pb = Conv | Cumul

  val make : ?size:int -> ?max_size:int -> unit -> t
  val find : t -> fconstr -> lift -> fconstr -> lift -> conv_pb -> cache_res
  val insert : t -> fconstr -> lift -> fconstr -> lift -> conv_pb -> cache_res -> unit
end

(* Dummy Impl. for 32-bit machines : [find] always returns [CAbsent], which
   forces [Conversion.ccnv] to always compute the conversion problem. *)
module ConvCache32 : ConvCache = struct
  type t = unit

  type cache_res = CSuccess | CFailure | CAbsent
  type conv_pb = Conv | Cumul

  let make ?size:_ ?max_size:_ () = ()
  let find _ _ _ _ _ _ = CAbsent
  let insert _ _ _ _ _ _ _ = ()
end

module ConvCache64 : ConvCache = struct

  type t = {
    (* [gen] identifies the cache instance. It is included in
       [fid]s given to [fconstr]s. This is used to detect global cells
       that persist across conversion problems, so that a new cache
       instance can assign a fresh id to avoid unsound cache hits. *)
    gen : int;
    (* Cell id counter. Holds the last assigned [fid]. *)
    mutable nfid : fid;
    (* Maximum [fid] stored in the cache. *)
    mutable max_fid : fid;
    (* key.(i) = (fid1 lsl 31) lor fid2; 0 = empty slot *)
    mutable key : int array;
    (* meta.(i) = (lid1 lsl 18) lor (lid2 lsl 3) lor (pb lsl 1) lor result *)
    mutable meta : int array;
    mutable cnt : int;
    max_size : int;
    lifts : int LiftTbl.t;
    mutable nlifts : int;
  }

  type cache_res = CSuccess | CFailure | CAbsent
  type conv_pb = Conv | Cumul
  exception OutOfPackingRange

  let id_bits = 31
  let id_mask = (1 lsl id_bits) - 1
  let max_gen = max_int lsr id_bits

  let generation = ref 0

  let get_gen () =
    if !generation < max_gen then
      let () = incr generation in
      !generation
    else -1

  let make ?(size = 256) ?(max_size = max_int) () =
    {
      gen = get_gen ();
      nfid = default_fid;
      max_fid = default_fid;
      key = Array.make size 0;
      meta = Array.make size 0;
      cnt = 0;
      max_size = max_size;
      lifts = LiftTbl.create 16;
      nlifts = 1;
    }

  let get_fid cache v =
    (* [gen] is never 0, so this check is also false for cells with
       the [default_fid]. *)
    if fid v lsr id_bits == cache.gen then fid v land id_mask
    else
      let fresh_id = cache.nfid + 1 in
      if cache.gen < 0 || fresh_id > id_mask then raise OutOfPackingRange
      else
        let () = cache.nfid <- fresh_id in
        (* The [fconstr] stores the full id: cache stamp + fid. *)
        let () = set_fid v ((cache.gen lsl id_bits) lor fresh_id) in
        (* The cache entries only use the actual [fid] (i.e. lower 31 bits) *)
        fresh_id

  let intern_lift cache l =
    match l with
    | ELID -> 0
    | ELLFT _ | ELSHFT _ ->
      match LiftTbl.find_opt cache.lifts l with
      | Some id -> id
      | None ->
        let id = cache.nlifts in
        if id >= 1 lsl 15 then -1
        else begin
          cache.nlifts <- id + 1;
          LiftTbl.add cache.lifts l id;
          id
        end

  (* We compute the 64-bit constants so that the code also compiles
     in 32-bit machines *)
  let golden = (0x13C6EF37 lsl 31) lor 0x17F4A7C1
  let split_mix = (0x3F58476D lsl 32) lor 0x1CE4E5B9

  (* [mix] is used to produce the initial index where a cache entry
     will be stored in the arrays. The function uses hashing voodoo to
     try to minimize collisions.
     TODO: Maybe choose a better name *)
  let mix pk m =
    let h = pk + m * golden in
    let h = h lxor (h lsr 29) in
    let h = h * split_mix in
    h lxor (h lsr 32)

  let pack_entries cache f1 l1 f2 l2 pb =
    let (k1, v1) = strip_flift 0 f1 in
    let (k2, v2) = strip_flift 0 f2 in
    let fid1 = get_fid cache v1 in
    let fid2 = get_fid cache v2 in
    let lid1 = intern_lift cache (el_shft k1 l1) in
    let lid2 = if lid1 < 0 then -1 else intern_lift cache (el_shft k2 l2) in
    if lid2 < 0 || fid1 >= 1 lsl 31 || fid2 >= 1 lsl 31 then
      raise OutOfPackingRange
    else
      let pk = (fid1 lsl 31) lor fid2 in
      let pb = match pb with Conv -> 0 | Cumul -> 1 in
      let meta0 = (lid1 lsl 18) lor (lid2 lsl 3) lor (pb lsl 1) in
      (pk, meta0)

  let unpack_fids pk = (pk lsr 31, pk land 0x7fffffff)

  (* -1 = absent, 0 = cached failure, 1 = cached success.
   [meta0] must have the result bit clear. *)
  let find_raw cache pk meta0 =
    let (fid1, fid2) = unpack_fids pk in
    if fid1 > cache.max_fid || fid2 > cache.max_fid then -1
    else
    let mask = Array.length cache.key - 1 in
    let rec go i =
      let k = Array.unsafe_get cache.key i in
      if k == 0 then -1
      else if k == pk
          && (Array.unsafe_get cache.meta i) lor 1 == meta0 lor 1 then
        (Array.unsafe_get cache.meta i) land 1
      else go ((i + 1) land mask)
    in
    go ((mix pk meta0) land mask)

  let find cache f1 l1 f2 l2 pb =
    try
      let (pk, meta0) = pack_entries cache f1 l1 f2 l2 pb in
      match find_raw cache pk meta0 with
      | 1 -> CSuccess
      | 0 -> CFailure
      | _ -> CAbsent
    (* NOTE: An alternative is to let the user handle the exception to
             avoid calling [insert] after running the conversion. *)
    with OutOfPackingRange -> CAbsent

  let insert_into key meta pk m =
    let mask = Array.length key - 1 in
    let rec go i =
      if Array.unsafe_get key i == 0 then begin
        Array.unsafe_set key i pk;
        Array.unsafe_set meta i m
      end else go ((i + 1) land mask)
    in
    go ((mix pk (m land lnot 1)) land mask)

  let insert_raw cache pk m =
    let (fid1, fid2) = unpack_fids pk in
    let max_fid = if fid1 > fid2 then fid1 else fid2 in
    let () = if max_fid > cache.max_fid then cache.max_fid <- max_fid in
    insert_into cache.key cache.meta pk m

  let resize cache =
    let old_k = cache.key and old_m = cache.meta in
    let n = Array.length old_k * 2 in
    let key = Array.make n 0 and meta = Array.make n 0 in
    for i = 0 to Array.length old_k - 1 do
      let pk = Array.unsafe_get old_k i in
      if pk != 0 then insert_into key meta pk (Array.unsafe_get old_m i)
    done;
    cache.key <- key;
    cache.meta <- meta

  let insert cache f1 l1 f2 l2 pb res =
    try
      let (pk, meta0) = pack_entries cache f1 l1 f2 l2 pb in
      let raw_res = match res with
        | CSuccess -> 1
        | CFailure -> 0
        | CAbsent -> anomaly (Pp.str "Trying to store an absence in the conversion cache.")
      in
      if cache.cnt < cache.max_size then begin
        if 2 * (cache.cnt + 1) > Array.length cache.key then
          resize cache;
        cache.cnt <- cache.cnt + 1;
        insert_raw cache pk (meta0 lor raw_res)
      end
    with OutOfPackingRange -> ()

end

(* Choose the correct implementation for the machine's arch. *)
let cache_impl : (module ConvCache) =
  if Sys.word_size = 64 then (module ConvCache64) else (module ConvCache32)

module ConvCache = (val cache_impl : ConvCache)


type 'a evar_expansion =
| EvarDefined of 'a
| EvarUndefined of Evar.t * 'a list

type evar_handler = {
  evar_expand : constr pexistential -> constr evar_expansion;
  evar_repack : Evar.t * constr list -> constr;
  evar_irrelevant : constr pexistential -> bool;
  qvar_irrelevant : Sorts.QVar.t -> bool;
  qual_equal : Sorts.Quality.t -> Sorts.Quality.t -> bool;
  abstr_const : Constant.t -> (unit, (unit -> Vmemitcodes.to_patch) Vmemitcodes.pbody_code) Declarations.pconstant_body;
}

let default_evar_handler env = {
  evar_expand = (fun _ -> assert false);
  evar_repack = (fun _ -> assert false);
  evar_irrelevant = (fun _ -> assert false);
  qvar_irrelevant = (fun q ->
      assert (QGraph.mem (QVar q) (Environ.qualities env));
      false);
  qual_equal = Sorts.Quality.equal;
  abstr_const = fun _ -> assert false;
}

let drop_opaque = function
| OpaqueDef _ -> OpaqueDef ()
| Def _ | Undef _ | Primitive _ | Symbol _ as body -> body

let drop_code env = function
| Vmemitcodes.BCdefined (mask, idx, patch) ->
  let code () = Environ.lookup_vm_code idx env in
  Vmemitcodes.BCdefined (mask, code, patch)
| (BCalias _ | BCconstant | BCuncompiled as code) -> code

let lookup_constant_handler env sigma cst = match lookup_constant_opt cst env with
| None -> sigma.abstr_const cst
| Some cb ->
  let const_body = drop_opaque cb.const_body in
  let const_body_code = drop_code env cb.const_body_code in
  { cb with const_body; const_body_code }

(** Reduction cache *)
type infos_cache = {
  i_env : env;
  i_sigma : evar_handler;
  i_share : bool;
  i_univs : UGraph.t;
  i_mode : mode;
}

type clos_infos = {
  i_flags : reds;
  i_relevances : Sorts.relevance Range.t;
  i_cache : infos_cache }

let info_flags info = info.i_flags
let info_env info = info.i_cache.i_env
let info_univs info = info.i_cache.i_univs

let push_relevance infos x =
  { infos with i_relevances = Range.cons x.binder_relevance infos.i_relevances }

let push_relevances infos nas =
  { infos with
    i_relevances =
      Array.fold_left (fun l x -> Range.cons x.binder_relevance l)
        infos.i_relevances nas }

let set_info_relevances info r = { info with i_relevances = r }

let info_relevances info = info.i_relevances

(**********************************************************************)
(* The type of (machine) stacks (= lambda-bar-calculus' contexts)     *)
type 'a next_native_args = (CPrimitives.arg_kind * 'a) list

type stack_member =
  | Zapp of fconstr array
  | ZcaseT of case_info withctx * UVars.Instance.t * constr array * case_return * case_branch array * usubs
  | Zproj of Projection.Repr.t withctx * Sorts.relevance
  | Zfix of fconstr * stack
  | Zprimitive of CPrimitives.t withctx * pconstant * fconstr list * fconstr next_native_args
       (* operator, constr def, arguments already seen (in rev order), next arguments *)
  | Zshift of int
  | Zupdate of fconstr

and stack = stack_member list

let empty_stack = []
let append_stack v s =
  if Int.equal (Array.length v) 0 then s else
  match s with
  | Zapp l :: s -> Zapp (Array.append v l) :: s
  | (ZcaseT _ | Zproj _ | Zfix _ | Zshift _ | Zupdate _ | Zprimitive _) :: _ | [] ->
    Zapp v :: s

(* Collapse the shifts in the stack *)
let zshift n s =
  match (n,s) with
      (0,_) -> s
    | (_,Zshift(k)::s) -> Zshift(n+k)::s
    | (_,(ZcaseT _ | Zproj _ | Zfix _ | Zapp _ | Zupdate _ | Zprimitive _) :: _) | _,[] -> Zshift(n)::s

let rec stack_args_size = function
  | Zapp v :: s -> Array.length v + stack_args_size s
  | Zshift(_)::s -> stack_args_size s
  | Zupdate(_)::s -> stack_args_size s
  | (ZcaseT _ | Zproj _ | Zfix _ | Zprimitive _) :: _ | [] -> 0

let usubs_shft (n,(e,u)) = subs_shft (n, e), u

let usubs_lift (e,u) = subs_lift e, u

let usubs_liftn n (e,u) = subs_liftn n e, u

(* Lifting. Preserves sharing (useful only for cell with norm=Red).
   lft_fconstr always create a new cell, while lift_fconstr avoids it
   when the lift is 0. *)
let rec lft_fconstr n ft =
  match fterm ft with
    | (FInd _|FConstruct (_,[||])|FFlex(ConstKey _|VarKey _)|FInt _|FFloat _|FString _|FIrrelevant) -> ft
    | FRel i -> mkf (fctx ft) (fmark ft) @@ FRel(i+n)
    | FLambda(k,tys,f,e) -> mkf (fctx ft) Cstr @@ FLambda(k,tys,f,usubs_shft(n,e))
    | FFix(fx,e) ->
      mkf (fctx ft) Cstr @@ FFix(fx,usubs_shft(n,e))
    | FCoFix(cfx,e) ->
      mkf (fctx ft) Cstr @@ FCoFix(cfx,usubs_shft(n,e))
    | FLIFT(k,m) -> lft_fconstr (n+k) m
    | FConstruct (c,args) -> mkf (fctx ft) Cstr @@ FConstruct(c,Array.Fun1.map lft_fconstr n args)
    | FArray (u,ar,ty,l) -> mkf (fctx ft) Cstr @@ FArray(u,ar,ty,l+n)
    | FLOCKED -> assert false
    | FFlex (RelKey _) | FAtom _ | FApp _ | FProj _ | FCaseT _ | FCaseInvert _ | FProd _
    | FLetIn _ | FEvar _ | FCLOS _ -> mkf (fctx ft) (fmark ft) @@ FLIFT(n,ft)
let lift_fconstr k f =
  if Int.equal k 0 then f else lft_fconstr k f

let rec relift_fconstr el v =
  match fterm v with
  | FRel i ->
    with_term v @@ FRel (reloc_rel i el)
  | FFlex (RelKey p) ->
    lift_fconstr (reloc_rel p el - p) v
  | FApp (f,ve) ->
    with_term v @@
    FApp (relift_fconstr el f,
          Array.Fun1.map relift_fconstr el ve)
  | FCaseT (ci, u, pms, p, c, ve, env) ->
    let env = lift_subs el env in
    with_term v @@ FCaseT (ci, u, pms, p, relift_fconstr el c, ve, env)
  | FCaseInvert (ci, u, pms, p, indices, c, ve, env) ->
    let env = lift_subs el env in
    let indices = Array.Fun1.map relift_fconstr el indices in
    with_term v @@ FCaseInvert (ci, u, pms, p, indices, relift_fconstr el c, ve, env)
  | FFix (fx, e) ->
    let e = lift_subs el e in
    with_term v @@ FFix (fx, e)
  | FCoFix (cfx, e) ->
    let e = lift_subs el e in
    with_term v @@ FCoFix (cfx, e)
  | FProj (p, r, c) ->
    with_term v @@
    FProj (p, r, relift_fconstr el c)
  | FLambda (len, tys, f, e) ->
    let e = lift_subs el e in
    with_term v @@ FLambda (len, tys, f, e)
  | FProd (n, t, c, e) ->
    let e = lift_subs el e in
    with_term v @@ FProd (n, relift_fconstr el t, c, e)
  | FLetIn (n, b, t, f, e) ->
    let e = lift_subs el e in
    with_term v @@ FLetIn (n, relift_fconstr el b, relift_fconstr el t, f, e)
  | FEvar (ev, args, env, repack) ->
    let env = lift_subs el env in
    with_term v @@ FEvar (ev, args, env, repack)
  | FLIFT (lft, a) ->
    relift_fconstr (el_shft lft el) a

  | FArray (u, t, ty, lft) ->
    let el = el_shft lft el in
    let t = Parray.map (relift_fconstr el) t in
    let ty = relift_fconstr el ty in
    with_term v @@ FArray (u, t, ty, 0)

  | FConstruct (c, args) ->
    with_term v @@ FConstruct (c, Array.Fun1.map relift_fconstr el args)

  | FCLOS (t,env) ->
    let env = lift_subs el env in
    with_term v @@ FCLOS (t, env)

  | FFlex (ConstKey _ | VarKey _) | FInd _ | FAtom _ | FInt _ | FFloat _ | FString _ -> v

  | FIrrelevant -> v (* Stable under substitution and lifts *)
  | FLOCKED -> assert (!Flags.in_debugger); v

and lift_subs el (s, u) =
  lift_subst relift_subs_content el s, u

and relift_subs_content el = function
  | Regular v -> Regular (relift_fconstr el v)
  | HigherOrder (n, v) -> HigherOrder (n, relift_fconstr (el_liftn n el) v)

let clos_rel e i =
  match expand_rel i e with
    | Inl (n, (Regular mt | HigherOrder (0, mt))) -> Regular (lift_fconstr n mt)
    | Inl (n, HigherOrder (nargs, mt)) -> HigherOrder (nargs, relift_fconstr (el_liftn nargs (el_shft n el_id)) mt)
    | Inr (k, None) -> Regular (mkf None Ntrl @@ FRel k)
    | Inr (k, Some p) ->
      Regular (lift_fconstr (k-p) (mkf None Red @@ FFlex(RelKey p)))

(* since the head may be reducible, we might introduce lifts of 0 *)
let rec compact_stack_strip_rec head depth = function
  | Zshift(k)::s -> compact_stack_strip_rec head (depth+k) s
  | Zupdate(m)::s ->
      (* Be sure to create a new cell otherwise sharing would be
         lost by the update operation *)
      let h' = lft_fconstr depth head in
      (** The stack contains [Zupdate] marks only if in sharing mode *)
      let () = update_with m h' in
      compact_stack_strip_rec head depth s
  | ((ZcaseT _ | Zproj _ | Zfix _ | Zapp _ | Zprimitive _) :: _ | []) as stk -> zshift depth stk

let compact_stack head stk =
  compact_stack_strip_rec head 0 stk

(* Put an update mark in the stack, only if needed *)
let zupdate info m s =
  let share = info.i_cache.i_share in
  if share && is_red (fmark m) then
    let s' = compact_stack m s in
    let () = set_fterm m FLOCKED in
    Zupdate(m)::s'
  else s

(* We use empty as a special identity value, if we don't check
   subst_instance_instance will raise array out of bounds. *)
let usubst_instance (_,u) u' =
  if UVars.Instance.is_empty u then u'
  else UVars.subst_instance_instance u u'

let usubst_punivs (_,u) (v,u' as orig) =
  if UVars.Instance.is_empty u then orig
  else v, UVars.subst_instance_instance u u'

let usubst_sort (_,u) s =
  if UVars.Instance.is_empty u then s
  else UVars.subst_instance_sort u s

let usubst_relevance (_,u) r =
  if UVars.Instance.is_empty u then r
  else UVars.subst_instance_relevance u r

let usubst_binder e x =
  let r = x.binder_relevance in
  let r' = usubst_relevance e r in
  if r == r' then x else { x with binder_relevance = r' }

let mk_lambda env t =
  let (rvars,t') = Term.decompose_lambda t in
  FLambda(List.length rvars, List.rev rvars, t', env)

(* t must be a FLambda and binding list cannot be empty *)
(* Optimization: do not enclose variables in a closure.
   Makes variable access much faster *)
let mk_clos ctx (e:usubs) t =
  match Constr.repr_node t with
    | Rel { index = i; _ } ->
      (* shortcut ignores the current ctx to use the one in the subst *)
      begin match clos_rel (fst e) i with
      | Regular v -> v
      | HigherOrder _ -> CErrors.anomaly Pp.(str "Uncaught pattern variable")
      end
    | Var { id = x; _ } -> mkf ctx Red @@ FFlex (VarKey x)
    | Const { constant = c; _ } -> mkf ctx Red @@ FFlex (ConstKey (usubst_punivs e c))
    | Sort { sort = s; _ } ->
      let s = usubst_sort e s in
      mkf ctx Ntrl @@ FAtom (mkSort s)
    | Meta _ -> mkf ctx Ntrl @@ FAtom t
    | Ind { inductive = kn; _ } -> mkf ctx Ntrl @@ FInd (usubst_punivs e kn)
    | Construct { constructor = kn; _ } -> mkf ctx Cstr @@ FConstruct (usubst_punivs e kn, [||])
    | Int { value = i; _ } -> mkf ctx Cstr @@ FInt i
    | Float { value = f; _ } -> mkf ctx Cstr @@ FFloat f
    | String { value = s; _ } -> mkf ctx Cstr @@ FString s
    | (CoFix _|Lambda _|Fix _|Prod _|Evar _|App _|Case _|Cast _|LetIn _|Proj _|Array _) ->
        mkf ctx Red @@ FCLOS(t,e)
  (* Invariant, pattern variables under apps are deferred to knht by being wrapped in FCLOS *)

(* t must be a FLambda and binding list cannot be empty *)
let destFLambda t =
  match [@ocaml.warning "-4"] fterm t with
  | FLambda(_,[(na,ty)],b,e) ->
    (usubst_binder e na,mk_clos (fctx t) e ty,mk_clos (fctx t) (usubs_lift e) b)
  | FLambda(n,(na,ty)::tys,b,e) ->
    (usubst_binder e na,mk_clos (fctx t) e ty,mkf (fctx t) (fmark t) @@ FLambda(n-1,tys,b,usubs_lift e))
  | _ -> assert false

let injectu src c u = mk_clos src (subs_id 0, u) c

let inject src c = injectu src c UVars.Instance.empty

let mk_irrelevant = mkf None Cstr FIrrelevant

let is_irrelevant info r = match info.i_cache.i_mode with
| Reduction -> false
| Conversion -> match r with
  | Sorts.Irrelevant -> true
  | Sorts.RelevanceVar q -> info.i_cache.i_sigma.qvar_irrelevant q
  | Sorts.Relevant -> false

let eq_quality info q1 q2 =
  info.i_cache.i_sigma.qual_equal q1 q2

(************************************************************************)

type table_val = (fconstr * bool array, Empty.t, UVars.Instance.t * bool * machine_rewrite_rule list) constant_def

module Table : sig
  type t
  val create : unit -> t
  val lookup : clos_infos -> t -> table_key -> table_val
end = struct
  module Table = Hashtbl.Make(struct
    type t = table_key
    let equal = eq_table_key (eq_pair eq_constant_key UVars.Instance.equal)
    let hash = hash_table_key (fun (c, _) -> Constant.UserOrd.hash c)
  end)

  type t = table_val Table.t

  let create () = Table.create 17

  exception Irrelevant

  let shortcut_irrelevant info r =
    if is_irrelevant info r then raise Irrelevant

  let assoc_defined d =
    match d with
    | NamedDecl.LocalDef (_, c, _) -> inject None c
    | NamedDecl.LocalAssum (_, _) -> raise Not_found

  let constant_value_in u = function
    | Def b -> injectu None b u
    | OpaqueDef _ -> raise (NotEvaluableConst Opaque)
    | Undef _ -> raise (NotEvaluableConst NoBody)
    | Primitive p -> raise (NotEvaluableConst (IsPrimitive (u,p)))
    | Symbol _ -> assert false
    (*  Should already be dealt with *)

  let value_of info ref =
    try
      let env = info.i_cache.i_env in
      match ref with
      | RelKey n ->
        let d = Environ.lookup_rel n env in
        shortcut_irrelevant info (RelDecl.get_relevance d);
        let body =
          match d with
          | RelDecl.LocalAssum _ -> raise Not_found
          | RelDecl.LocalDef (_, t, _) -> lift n t
        in
        Def (inject None body, [||])
      | VarKey id ->
        let def = Environ.lookup_named id env in
        shortcut_irrelevant info
          (binder_relevance (NamedDecl.get_annot def));
        let ts = RedFlags.red_transparent info.i_flags in
        if TransparentState.is_transparent_variable ts id then
          Def (assoc_defined def, [||])
        else
          raise Not_found
      | ConstKey (cst,u) ->
        let cb = match lookup_constant_opt cst env with
        | Some cb -> { cb with const_body = drop_opaque cb.const_body; const_body_code = drop_code env cb.const_body_code }
        | None -> info.i_cache.i_sigma.abstr_const cst
        in
        shortcut_irrelevant info (UVars.subst_instance_relevance u cb.const_relevance);
        let ts = RedFlags.red_transparent info.i_flags in
        if TransparentState.is_transparent_constant ts cst then match cb.const_body with
        | Undef _ | Def _ | OpaqueDef _ | Primitive _ ->
          let mask = match cb.const_body_code with
          | (Vmemitcodes.BCalias _ | Vmemitcodes.BCconstant | BCuncompiled) -> [||]
          | (Vmemitcodes.BCdefined (mask, _, _)) -> mask
          in
          Def (constant_value_in u cb.const_body, mask)
        | Symbol b ->
          let r = match lookup_rewrite_rules cst env with
          | exception Not_found -> assert false
          | r -> r
          in
          raise (NotEvaluableConst (HasRules (u, b, r)))
        else
          raise Not_found
    with
    | Irrelevant -> Def (mk_irrelevant, [||])
    | NotEvaluableConst (IsPrimitive (_u,op)) (* Const *) -> Primitive op
    | NotEvaluableConst (HasRules (u, b, r)) -> Symbol (u, b, r)
    | Not_found (* List.assoc *)
    | NotEvaluableConst _ (* Const *) -> Undef None

  let lookup info tab ref =
    try Table.find tab ref with Not_found ->
    let v = value_of info ref in
    Table.add tab ref v; v
end

type step_kind = Beta | Delta | Match | Fix

module RedContext = struct
  type t = current_context

  let equal (a:t) (b:t) = Option.equal (List.equal GlobRef.UserOrd.equal) a b

  let rec hash_list subhash acc = function
    | [] -> acc
    | x :: tl -> hash_list subhash (Hashset.Combine.combine acc (subhash x)) tl

  let hash (a:t) = Option.hash (hash_list GlobRef.UserOrd.hash 0) a
end

module RedContextTbl = Hashtbl.Make(RedContext)

type recorded_steps = {
  mutable betas : int;
  mutable deltas : int;
  mutable matches : int;
  mutable fixpoints : int;
  mutable seconds : float;
}

let empty_recorded_steps () = {
  betas = 0;
  deltas = 0;
  matches = 0;
  fixpoints = 0;
  seconds = 0.;
}

let add_step record : step_kind -> unit = function
  | Beta -> record.betas <- 1 + record.betas
  | Delta -> record.deltas <- 1 + record.deltas
  | Match -> record.matches <- 1 + record.matches
  | Fix -> record.fixpoints <- 1 + record.fixpoints

let global_steps = ref None

type clos_tab = {
  tab : Table.t;
  recorded_steps : recorded_steps RedContextTbl.t option;
  last_time : (current_context * float) ref option;
}

let gettime = Unix.gettimeofday

type profile_mode = StepsOnly | StepsAndTime

let create_tab ?profiling () = {
  tab = Table.create ();
  recorded_steps = if Option.has_some profiling then Some (RedContextTbl.create 17) else None;
  last_time = (match profiling with
      | None | Some StepsOnly -> None
      | Some StepsAndTime -> Some (ref (None, gettime())));
}

let sample_rate = ref (1,1)

let update_time ?(force=false) tab ctx =
  if Coq_config.lazy_profile then
  match tab.last_time with
  | None -> ()
  | Some last_time ->
    let ctx0, t0 = !last_time in
    let should_update = if force then true
      else
        let num, denum = !sample_rate in
        (num = denum || Random.int denum < num)
        && not (ctx0 == ctx || RedContext.equal ctx0 ctx)
    in
    if not should_update then ()
    else begin
      let records = Option.get tab.recorded_steps in
      let record = match RedContextTbl.find_opt records ctx0 with
        | Some record -> record
        | None ->
          let record = empty_recorded_steps () in
          RedContextTbl.add records ctx0 record;
          record
      in
      let t1 = gettime () in
      record.seconds <- record.seconds +. (t1 -. t0);
      last_time := (ctx, t1)
    end

module RecordedSteps = struct
  (* immutable version for the API *)
  type t = {
    betas : int;
    deltas : int;
    matches : int;
    fixpoints : int;
    seconds : float;
  }

  let copy (steps:recorded_steps) : t = {
    betas = steps.betas;
    deltas = steps.deltas;
    matches = steps.matches;
    fixpoints = steps.fixpoints;
    seconds = steps.seconds;
  }

  let empty_steps : t = {
    betas = 0;
    deltas = 0;
    matches = 0;
    fixpoints = 0;
    seconds = 0.;
  }

  let add_steps (a:t) (b:t) : t = {
    betas = a.betas + b.betas;
    deltas = a.deltas + b.deltas;
    matches = a.matches + b.matches;
    fixpoints = a.fixpoints + b.fixpoints;
    seconds = a.seconds +. b.seconds;
  }

  let has_recorded_steps tab =
    match tab.recorded_steps with
    | None -> false
    | Some record -> RedContextTbl.length record > 0

  let globally_record_steps () = global_steps := Some (RedContextTbl.create 57)

  let get_global_steps () =
    match !global_steps with
    | None -> []
    | Some record -> RedContextTbl.to_seq record |> Seq.map (on_snd copy) |> List.of_seq

  let get_recorded_steps tab =
    match tab.recorded_steps with
    | None -> []
    | Some record -> RedContextTbl.to_seq record |> Seq.map (on_snd copy) |> List.of_seq

  let sample_rate = sample_rate

end

(************************************************************************)

(** Hand-unrolling of the map function to bypass the call to the generic array
    allocation *)
let mk_clos_vect ctx env v = match v with
| [||] -> [||]
| [|v0|] -> [|mk_clos ctx env v0|]
| [|v0; v1|] -> [|mk_clos ctx env v0; mk_clos ctx env v1|]
| [|v0; v1; v2|] -> [|mk_clos ctx env v0; mk_clos ctx env v1; mk_clos ctx env v2|]
| [|v0; v1; v2; v3|] ->
  [|mk_clos ctx env v0; mk_clos ctx env v1; mk_clos ctx env v2; mk_clos ctx env v3|]
| v -> Array.Fun1.map (fun (ctx,env) v -> mk_clos ctx env v) (ctx,env) v

let rec subst_constr (subst,usubst as e) c =
  if Constr.definitely_closedn 0 c
     && (not (Constr.may_have_univ c) || UVars.Instance.is_empty usubst)
  then c else
  let c = Vars.map_constr_relevance (usubst_relevance e) c in
  match [@ocaml.warning "-4"] Constr.repr_node c with
| App { head = f; args; _ } ->
  let args = Array.Fun1.map subst_constr e args in
  begin match [@ocaml.warning "-4"] Constr.repr_node f with
  | Rel { index = i; _ } ->
    begin match expand_rel i subst with
    | Inl (k, Inl lazy v) -> mkApp (Vars.lift_substituend k v, args)
    | Inr (m, _) -> mkApp (mkRel m, args)
    | Inl (k, Inr (nargs, term)) ->
      let term = Vars.liftn k (nargs + 1) term in
      let subs', args = Array.chop nargs args in
      let head = Vars.substl (Array.rev_to_list subs') term in
      mkApp (head, args)
    end
  | _ -> mkApp (subst_constr e f, args)
  end
| Rel { index = i; _ } ->
  begin match expand_rel i subst with
  | Inl (k, Inl lazy v) -> Vars.lift_substituend k v
  | Inl (k, Inr (nargs, term)) -> assert (Int.equal nargs 0); Vars.lift k term
  | Inr (m, _) -> mkRel m
  end
| Const _ | Ind _ | Construct _ | Sort _ -> subst_instance_constr usubst c
| Case { info = ci; instance = u; params = pms; predicate = p;
    invert = iv; scrutinee = discr; branches = br; _ } ->
  let u' = usubst_instance e u in
  let c = if u == u' then c else mkCase (ci, u', pms, p, iv, discr, br) in
  Constr.map_with_binders usubs_lift subst_constr e c
| Array { instance = u; values = elems; default = def; typ = ty; _ } ->
  let u' = usubst_instance e u in
  let c = if u == u' then c else mkArray (u',elems,def,ty) in
  Constr.map_with_binders usubs_lift subst_constr e c
| _ ->
  Constr.map_with_binders usubs_lift subst_constr e c

(** The inverse of mk_clos: move back to constr
    Assuming [Γ ⊢ lfts : Δ] and [Δ ⊢ v],
    we get [Γ ⊢ to_constr lfts v]

    Crucially, in the case of [FLIFT]s which are the sole reason
    why lifts are needed here, we have the following:
    assuming [Γ ⊢ lfts : Δ, Δ'] and [Δ, Δ' ⊢ FLIFT(|Δ'|, v)] (i.e. [Δ ⊢ v])
    we get [Γ ⊢ el_shft n lfts : Δ]; so [Γ ⊢ to_constr (el_shftn n lfts) v]

    In cases like [FCLOS(t, σ)] where substitutions happen,
    we have [Γ ⊢ lfts : Δ], [Δ ⊢ σ : Ξ] and [Ξ ⊢ v]
    so we compute [Γ ⊢ comp_subs lfts σ : Ξ]
    where [comp_subs lfts σ] returns a constr substitution,
    that can be applied to [v] *)
let rec to_constr lfts v =
  match fterm v with
    | FRel i -> mkRel (reloc_rel i lfts)
    | FFlex (RelKey p) -> mkRel (reloc_rel p lfts)
    | FFlex (VarKey x) -> mkVar x
    | FAtom c -> exliftn lfts c
    | FFlex (ConstKey op) -> mkConstU op
    | FInd op -> mkIndU op
    | FConstruct (op,args) -> mkApp (mkConstructU op, Array.Fun1.map to_constr lfts args)
    | FCaseT (ci, u, pms, p, c, ve, env) ->
      to_constr_case lfts ci u pms p NoInvert c ve env
    | FCaseInvert (ci, u, pms, p, indices, c, ve, env) ->
      let iv = CaseInvert {indices} in
      to_constr_case lfts ci u pms p iv c ve env
    | FFix ((op,(lna,tys,bds)) as fx, e) ->
      if is_subs_id (fst e) && is_lift_id lfts then
        subst_instance_constr (snd e) (mkFix fx)
      else
        let n = Array.length bds in
        let subs_ty = comp_subs lfts e in
        let subs_bd = comp_subs (el_liftn n lfts) (on_fst (subs_liftn n) e) in
        let lna = Array.Fun1.map usubst_binder subs_ty lna in
        let tys = Array.Fun1.map subst_constr subs_ty tys in
        let bds = Array.Fun1.map subst_constr subs_bd bds in
        mkFix (op, (lna, tys, bds))
    | FCoFix ((op,(lna,tys,bds)) as cfx, e) ->
      if is_subs_id (fst e) && is_lift_id lfts then
        subst_instance_constr (snd e) (mkCoFix cfx)
      else
        let n = Array.length bds in
        let subs_ty = comp_subs lfts e in
        let subs_bd = comp_subs (el_liftn n lfts) (on_fst (subs_liftn n) e) in
        let lna = Array.Fun1.map usubst_binder subs_ty lna in
        let tys = Array.Fun1.map subst_constr subs_ty tys in
        let bds = Array.Fun1.map subst_constr subs_bd bds in
        mkCoFix (op, (lna, tys, bds))
    | FApp (f,ve) ->
        mkApp (to_constr lfts f,
               Array.Fun1.map to_constr lfts ve)
    | FProj (p,r,c) ->
        mkProj (p,r,to_constr lfts c)

    | FLambda (len, tys, f, e) ->
      if is_subs_id (fst e) && is_lift_id lfts then
        subst_instance_constr (snd e) (Term.compose_lam (List.rev tys) f)
      else
        let subs = comp_subs lfts e in
        let tys = List.mapi (fun i (na, c) ->
            usubst_binder subs na, subst_constr (usubs_liftn i subs) c)
            tys
        in
        let f = subst_constr (usubs_liftn len subs) f in
        Term.compose_lam (List.rev tys) f
    | FProd (n, t, c, e) ->
      if is_subs_id (fst e) && is_lift_id lfts then
        mkProd (usubst_binder e n, to_constr lfts t, subst_instance_constr (snd e) c)
      else
        let subs' = comp_subs lfts e in
        mkProd (usubst_binder subs' n,
                to_constr lfts t,
                subst_constr (usubs_lift subs') c)
    | FLetIn (n,b,t,f,e) ->
      let subs = comp_subs (el_lift lfts) (usubs_lift e) in
      mkLetIn (usubst_binder subs n,
               to_constr lfts b,
               to_constr lfts t,
               subst_constr subs f)
    | FEvar (ev, args, env, repack) ->
      let subs = comp_subs lfts env in
      repack (ev, List.map (fun a -> subst_constr subs a) args)
    | FLIFT (k,a) -> to_constr (el_shft k lfts) a

    | FInt i ->
       Constr.mkInt i
    | FFloat f ->
        Constr.mkFloat f
    | FString s ->
        Constr.mkString s

    | FArray (u,t,ty,lft) ->
      let lfts = el_shft lft lfts in
      let def = to_constr lfts (Parray.default t) in
      let t = Array.init (Parray.length_int t) (fun i ->
          to_constr lfts (Parray.get t (Uint63.of_int i)))
      in
      let ty = to_constr lfts ty in
      mkArray(u, t, def,ty)

    | FCLOS (t,env) ->
      if Constr.definitely_closedn 0 t || (is_subs_id (fst env) && is_lift_id lfts) then
        subst_instance_constr (snd env) t
      else
        let subs = comp_subs lfts env in
        subst_constr subs t

    | FIrrelevant -> assert (!Flags.in_debugger); mkVar(Id.of_string"_IRRELEVANT_")
    | FLOCKED -> assert (!Flags.in_debugger); mkVar(Id.of_string"_LOCKED_")

and to_constr_case lfts ci u pms (p,r) iv c ve env =
  let subs = comp_subs lfts env in
  let r = usubst_relevance subs r in
  if is_subs_id (fst env) && is_lift_id lfts then
    let f_ctx (nas, c as o) =
      let c' = subst_instance_constr (snd env) c in
      if c == c' then o else nas, c'
    in
    mkCase (ci, usubst_instance subs u,
            Array.Smart.map (subst_instance_constr (snd env)) pms,
            (f_ctx p,r),
            to_constr_invert lfts iv,
            to_constr lfts c,
            Array.Smart.map f_ctx ve)
  else
    let f_ctx (nas, c) =
      let nas = Array.map (usubst_binder subs) nas in
      let c = subst_constr (usubs_liftn (Array.length nas) subs) c in
      (nas, c)
    in
    mkCase (ci,
            usubst_instance subs u,
            Array.map (fun c -> subst_constr subs c) pms,
            (f_ctx p,r),
            to_constr_invert lfts iv,
            to_constr lfts c,
            Array.map f_ctx ve)

and to_constr_invert lfts = function
  | NoInvert -> NoInvert
  | CaseInvert {indices} -> CaseInvert {indices=Array.Fun1.map to_constr lfts indices}

and lift_to_constr el = function
  | Regular c -> Inl (lazy (Vars.make_substituend @@ to_constr el c))
  | HigherOrder (n, v) -> Inr (n, to_constr (el_liftn n el) v)

and comp_subs el (s,u') =
  Esubst.lift_subst lift_to_constr el s, u'

(* This function defines the correspondence between constr and
   fconstr. When we find a closure whose substitution is the identity,
   then we directly return the constr to avoid possibly huge
   reallocation. *)
let term_of_fconstr c = to_constr el_id c

let lift_union k = function
  | Regular v -> Regular (lift_fconstr k v)
  | HigherOrder (n, v) -> HigherOrder (n, relift_fconstr (el_liftn n (el_shft k el_id)) v)

let rec resubst subs v =
  match fterm v with
  | FRel i ->
    begin match clos_rel subs i with
    | Regular v -> v
    | HigherOrder _ -> CErrors.anomaly Pp.(str "Uncaught pattern variable")
    end
  | FApp (f,ve) ->
    begin match [@ocaml.warning "-4"] fterm f with
    | FRel i ->
      let args = Array.Fun1.map resubst subs ve in
      begin match clos_rel subs i with
      | Regular t -> with_term v @@ FApp (t, args)
      | HigherOrder (nargs, term) ->
        let subs', args = Array.chop nargs args in
        let subs' = Array.fold_left (fun s v -> subs_cons (Regular v) s) (subs_id 0) subs' in
        let head = resubst subs' term in
        with_term v @@ FApp (head, args)
      end
    | _ ->
      with_term v @@ FApp (resubst subs f,
                Array.Fun1.map resubst subs ve)
    end
  | FCaseT (ci, u, pms, p, c, ve, env) ->
    let env = comp_subs subs env in
    with_term v @@ FCaseT (ci, u, pms, p, resubst subs c, ve, env)
  | FCaseInvert (ci, u, pms, p, indices, c, ve, env) ->
    let env = comp_subs subs env in
    let indices = Array.Fun1.map resubst subs indices in
    with_term v @@ FCaseInvert (ci, u, pms, p, indices, resubst subs c, ve, env)
  | FFix (fx, e) ->
    let e = comp_subs subs e in
    with_term v @@ FFix (fx, e)
  | FCoFix (cfx, e) ->
    let e = comp_subs subs e in
    with_term v @@ FCoFix (cfx, e)
  | FProj (p, r, c) ->
    with_term v @@ FProj (p, r, resubst subs c)
  | FLambda (len, tys, f, e) ->
    let e = comp_subs subs e in
    with_term v @@ FLambda (len, tys, f, e)
  | FProd (n, t, c, e) ->
    let e = comp_subs subs e in
    with_term v @@ FProd (n, resubst subs t, c, e)
  | FLetIn (n, b, t, f, e) ->
    let e = comp_subs subs e in
    with_term v @@ FLetIn (n, resubst subs b, resubst subs t, f, e)
  | FEvar (ev, args, env, repack) ->
    let env = comp_subs subs env in
    with_term v @@ FEvar (ev, args, env, repack)
  | FLIFT (k, a) ->
    resubst (subs_popn k subs) a

  | FArray (u, t, ty, lft) ->
    let subs = subs_popn lft subs in
    let t = Parray.map (resubst subs) t in
    let ty = resubst subs ty in
    with_term v @@ FArray (u, t, ty, 0)

  | FConstruct (c, args) ->
    with_term v @@ FConstruct (c, Array.Fun1.map resubst subs args)

  | FCLOS (t,env) ->
    let env = comp_subs subs env in
    with_term v @@ FCLOS (t, env)

  | FFlex (RelKey _) -> v (* outside the substitution *)
  | FFlex (ConstKey _ | VarKey _) | FInd _ | FAtom _ | FInt _ | FFloat _ | FString _ -> v

  | FIrrelevant -> v (* Stable under substitution and lifts *)
  | FLOCKED -> assert (!Flags.in_debugger); v

and resubst_union subs = function
  | Regular v -> Regular (resubst subs v)
  | HigherOrder _ -> assert false

and comp_subs subs s =
  on_fst (Esubst.comp resubst_union lift_union subs) s

(* fstrong applies unfreeze_fun recursively on the (freeze) term and
 * yields a term.  Assumes that the unfreeze_fun never returns a
 * FCLOS term.
let rec fstrong unfreeze_fun lfts v =
  to_constr (fstrong unfreeze_fun) lfts (unfreeze_fun v)
*)

let mkFApp h args =
  if CArray.is_empty args then h
  else match[@warning "-4"] fterm h with
    | FConstruct (c, args0) ->
      let args = if CArray.is_empty args0 then args else Array.append args0 args in
      mkf None Cstr @@ FConstruct(c, args)
    | _ ->
      (* don't bother collapsing FApp nodes *)
      mkf None (neutr (fmark h)) @@ FApp(h,args)

let rec zip m stk =
  match stk with
    | [] -> m
    | Zapp args :: s -> zip (mkFApp m args) s
    | ZcaseT(ci, u, pms, p, br, e)::s ->
        let t = FCaseT(cval ci, u, pms, p, m, br, e) in
        let mark = (neutr (fmark m)) in
        zip (mkf (cctx ci) mark t) s
    | Zproj (p,r) :: s ->
        let mark = (neutr (fmark m)) in
        zip (mkf (cctx p) mark @@ FProj(Projection.make (cval p) true,r,m)) s
    | Zfix(fx,par)::s ->
        zip fx (par @ append_stack [|m|] s)
    | Zshift(n)::s ->
        zip (lift_fconstr n m) s
    | Zupdate(rf)::s ->
      (** The stack contains [Zupdate] marks only if in sharing mode *)
        let () = update_with rf m in
        zip rf s
    | Zprimitive(op,c,rargs,kargs)::s ->
      let args = List.rev_append rargs (m::List.map snd kargs) in
      let f = mkf (cctx op) Red @@ FFlex (ConstKey c) in
      (* don't need to mkFApp because not a constructor *)
      zip (mkf (cctx op) (neutr (fmark m)) @@ FApp (f, Array.of_list args)) s

let fapp_stack (m,stk) = zip m stk

let term_of_process c stk = term_of_fconstr (zip c stk)

(*********************************************************************)

(* The assertions in the functions below are granted because they are
   called only when m is a constructor, a cofix
   (strip_update_shift_app), a fix (get_nth_arg) or an abstraction
   (strip_update_shift, through get_arg). *)

(* when we don't need to return the depth & initial part of the stack,
   with only the rebuilt term sufficing
   (typically head is a fconstruct so we return a fconstruct with added args) *)
let strip_update_shift_absorb_app head stk =
  let rec strip_rec h = function
    | Zshift(k) :: s ->
        strip_rec (lift_fconstr k h) s
    | (Zapp args :: s) ->
        strip_rec (mkFApp h args) s
    | Zupdate(m)::s ->
      (** The stack contains [Zupdate] marks only if in sharing mode *)
        let () = update_with m h in
        strip_rec m s
    | ((ZcaseT _ | Zproj _ | Zfix _ | Zprimitive _) :: _ | []) as stk ->
      (* depth and rstk only matter for cofix *)
      (h, stk)
  in
  strip_rec head stk

let strip_update_shift (head, stk) =
  let rec strip_rec h = function
    | (Zapp args as z) :: s ->
      let n, s = strip_rec (zip h [z]) s in
      n, Zapp (Array.Fun1.map lift_fconstr n args) :: s
    | (ZcaseT (ci, u, pms, p, br, e) as z) :: s ->
      let n, s = strip_rec (zip h [z]) s in
      n, ZcaseT (ci, u, pms, p, br, usubs_shft (n, e)) :: s
    | (Zproj _ as z) :: s ->
      let n, s = strip_rec (zip h [z]) s in
      n, z :: s
    | Zshift k :: s ->
      let n, s = strip_rec (lift_fconstr k h) s in
      n + k, s
    | Zupdate m :: s ->
      let () = update_with m h in
      strip_rec m s
    | Zprimitive (ctxop, c, rargs, kargs) as z :: s ->
      let n, s = strip_rec (zip h [z]) s in
      let rargs = List.map (lift_fconstr n) rargs in
      let kargs = List.map (fun (kd, arg) -> kd, lift_fconstr n arg) kargs in
      n, Zprimitive (ctxop, c, rargs, kargs) :: s
    | (Zfix _ :: _ | []) as s -> 0, s
      (* We can reduce under a fix using the regular mechanism,
         so no need to remove lifts after them. *)
  in
  (* Apply a lift on a head (result of knh),
     such that rewrite rule head matcher finds shape. *)
  let lift_head n h = match fterm h with
    | FInd _ | FFlex (ConstKey _ | VarKey _) | FAtom _
    | FInt _ | FFloat _ | FString _ | FIrrelevant -> h
    | FConstruct _ | FRel _ | FLambda _
    | FFlex (RelKey _) | FLetIn _ | FEvar _ | FCaseInvert _
    | FFix _ | FCoFix _ | FProj _ -> lift_fconstr n h
    | FProd (na, ty, c, e) ->
      with_term h @@ FProd (na, lift_fconstr n ty, c, usubs_shft (n, e))
    | FArray (u, t, ty, lft) ->
      let n = n + lft in
      if Int.equal n 0 then
        h
      else
        let t = Parray.map (lft_fconstr n) t in
        let ty = lft_fconstr n ty in
        with_term h @@ FArray (u, t, ty, 0)
    | FLOCKED | FCLOS _ | FApp _ | FCaseT _ | FLIFT _ -> assert false
  in
  let n, stk = strip_rec head stk in
  lift_head n head, stk

(* optimised for the case where there are no shifts... *)
let strip_update_shift_app_red head stk =
  let rec strip_rec rstk h depth = function
    | Zshift(k) as e :: s ->
        strip_rec (e::rstk) (lift_fconstr k h) (depth+k) s
    | (Zapp args :: s) ->
        strip_rec (Zapp args :: rstk) (mkFApp h args) depth s
    | Zupdate(m)::s ->
      (** The stack contains [Zupdate] marks only if in sharing mode *)
        let () = update_with m h in
        strip_rec rstk m depth s
    | ((ZcaseT _ | Zproj _ | Zfix _ | Zprimitive _) :: _ | []) as stk ->
      (* depth and rstk only matter for cofix *)
      (depth,h,List.rev rstk, stk)
  in
  strip_rec [] head 0 stk

let strip_update_shift_app head stack =
  assert (not (is_red (fmark head)));
  strip_update_shift_app_red head stack

let get_nth_arg head n stk =
  assert (not (is_red (fmark head)));
  let rec strip_rec rstk h n = function
    | Zshift(k) as e :: s ->
        strip_rec (e::rstk) (lift_fconstr k h) n s
    | Zapp args::s' ->
        let q = Array.length args in
        if n >= q
        then
          strip_rec (Zapp args::rstk) (mkFApp h args) (n-q) s'
        else
          let bef = Array.sub args 0 n in
          let aft = Array.sub args (n+1) (q-n-1) in
          let stk' =
            List.rev (if Int.equal n 0 then rstk else (Zapp bef :: rstk)) in
          (Some (stk', args.(n)), append_stack aft s')
    | Zupdate(m)::s ->
        (** The stack contains [Zupdate] mark only if in sharing mode *)
        let () = update_with m h in
        strip_rec rstk m n s
    | ((ZcaseT _ | Zproj _ | Zfix _ | Zprimitive _) :: _ | []) as s -> (None, List.rev rstk @ s) in
  strip_rec [] head n stk

let usubs_cons x (s,u) = subs_cons (Regular x) s, u

let rec subs_consn v i n s =
  if Int.equal i n then s
  else subs_consn v (i + 1) n (subs_cons (Regular v.(i)) s)

let usubs_consn v i n s = on_fst (subs_consn v i n) s

let usubs_consv v s =
  usubs_consn v 0 (Array.length v) s

(* Beta reduction: look for an applied argument in the stack.
   Since the encountered update marks are removed, h must be a whnf *)
let rec get_args ctx n tys f e = function
    | Zupdate r :: s ->
        (** The stack contains [Zupdate] mark only if in sharing mode *)
        let () = update r Cstr ctx (FLambda(n,tys,f,e)) in
        get_args ctx n tys f e s
    | Zshift k :: s ->
        get_args ctx n tys f (usubs_shft (k,e)) s
    | Zapp l :: s ->
        let na = Array.length l in
        if n == na then (Inl (usubs_consn l 0 na e), s)
        else if n < na then (* more arguments *)
          let eargs = Array.sub l n (na-n) in
          (Inl (usubs_consn l 0 n e), Zapp eargs :: s)
        else (* more lambdas *)
          let etys = List.skipn na tys in
          get_args ctx (n-na) etys f (usubs_consn l 0 na e) s
    | ((ZcaseT _ | Zproj _ | Zfix _ | Zprimitive _) :: _ | []) as stk ->
      (Inr (mkf ctx Cstr @@ FLambda(n,tys,f,e)), stk)

(* Eta expansion: add a reference to implicit surrounding lambda at end of stack *)
let rec eta_expand_stack info na = function
  | (Zapp _ | Zfix _ | ZcaseT _ | Zproj _
        | Zshift _ | Zupdate _ | Zprimitive _ as e) :: s ->
      e :: eta_expand_stack info na s
  | [] ->
    let arg =
      if is_irrelevant info na.binder_relevance then mk_irrelevant
      else mkf None Ntrl @@ FRel 1
    in
    [Zshift 1; Zapp [|arg|]]

(* Get the arguments of a native operator *)
let rec skip_native_args rargs nargs =
  match nargs with
  | (kd, a) :: nargs' ->
      if kd = CPrimitives.Kwhnf then rargs, nargs
      else skip_native_args (a::rargs) nargs'
  | [] -> rargs, []

let get_native_args op c stk =
  let kargs = CPrimitives.kind op in
  let rec get_args rnargs kargs args =
    match kargs, args with
    | kd::kargs, a::args -> get_args ((kd,a)::rnargs) kargs args
    | _, _ -> rnargs, kargs, args in
  let rec strip_rec rnargs h depth kargs = function
    | Zshift k :: s ->
      strip_rec (List.map (fun (kd,f) -> kd,lift_fconstr k f) rnargs)
        (lift_fconstr k h) (depth+k) kargs s
    | Zapp args :: s' ->
      begin match get_args rnargs kargs (Array.to_list args) with
        | rnargs, [], [] ->
          (skip_native_args [] (List.rev rnargs), s')
        | rnargs, [], eargs ->
          (skip_native_args [] (List.rev rnargs),
           Zapp (Array.of_list eargs) :: s')
        | rnargs, kargs, _ ->
          (* head of h is not constructor -> no need to mkFApp *)
          strip_rec rnargs (mkf None (fmark h) @@ FApp(h, args)) depth kargs s'
      end
    | Zupdate(m) :: s ->
      let () = update_with m h in
      strip_rec rnargs m depth  kargs s
    | (Zprimitive _ | ZcaseT _ | Zproj _ | Zfix _) :: _ | [] -> assert false
  in strip_rec [] (mkf None Red @@ FFlex(ConstKey c)) 0 kargs stk
(* not sure about ctx=None here *)

let get_native_args1 op c stk =
  match get_native_args op c stk with
  | ((rargs, (kd,a):: nargs), stk) ->
      assert (kd = CPrimitives.Kwhnf);
      (rargs, a, nargs, stk)
  | _ -> assert false

let check_native_args op stk =
  let nargs = CPrimitives.arity op in
  let rargs = stack_args_size stk in
  nargs <= rargs


let try_drop_parameters n args =
  let q = Array.length args in
  if n > q then raise Not_found
  else if q = 0 then [||]
  else Array.sub args n (q - n)

let drop_parameters n args =
  try try_drop_parameters n args
  with Not_found ->
  (* we know that n < stack_args_size(argstk) (if well-typed term) *)
  anomaly (Pp.str "ill-typed term: found a match on a partially applied constructor.")

let inductive_subst mib u pms =
  let rec mk_pms i ctx = match ctx with
  | [] -> subs_id 0
  | RelDecl.LocalAssum _ :: ctx ->
    let subs = mk_pms (i - 1) ctx in
    subs_cons (Regular pms.(i)) subs
  | RelDecl.LocalDef (_, c, _) :: ctx ->
    let subs = mk_pms i ctx in
    subs_cons (Regular (mk_clos None (subs,u) c)) subs
  in
  mk_pms (Array.length pms - 1) mib.mind_params_ctxt, u

let args_subst ind_subst ctx args e =
  let rec aux args_subst ind_subst i = function
    | [] ->
      assert (Int.equal (Array.length args) i);
      args_subst
    | RelDecl.LocalAssum _ :: ctx ->
      let c = args.(i) in
      aux (usubs_cons c args_subst) (usubs_cons c ind_subst) (succ i) ctx
    | RelDecl.LocalDef (_, b, _) :: ctx ->
      let c = mk_clos None ind_subst b in
      aux (usubs_cons c args_subst) (usubs_cons c ind_subst) i ctx
  in
  aux e ind_subst 0 (List.rev ctx)

let esubst_of_context ctx args e =
  let rec aux lft e args ctx = match ctx with
  | [] -> lft, e
  | None :: ctx -> aux (lft + 1) (usubs_lift e) (usubs_lift args) ctx
  | Some c :: ctx ->
    let c = mk_clos None args c in
    aux lft (usubs_cons c e) (usubs_cons c args) ctx
  in
  aux 0 e args (List.rev ctx)

(* Iota-reduction: feed the arguments of the constructor to the branch *)
let get_branch infos ci pms ((ind, c), u) args br e =
  let i = c - 1 in
  let args = drop_parameters ci.ci_npar args in
  let (_nas, br) = br.(i) in
  if Int.equal ci.ci_cstr_ndecls.(i) ci.ci_cstr_nargs.(i) then
    (* No let-bindings in the constructor, we don't have to fetch the
      environment to know the value of the branch. *)
    let e = usubs_consv args e in
    (br, e)
  else
    (* The constructor contains let-bindings, but they are not physically
        present in the match, so we fetch them in the environment. *)
    let env = info_env infos in
    let mib = Environ.lookup_mind (fst ind) env in
    let mip = mib.mind_packets.(snd ind) in
    let (ctx, _) = mip.mind_nf_lc.(i) in
    let ctx, _ = List.chop mip.mind_consnrealdecls.(i) ctx in
    let ind_subst = inductive_subst mib u (Array.map (mk_clos None e) pms) in
    let e = args_subst ind_subst ctx args e in
    (br, e)

(** [eta_expand_ind_stack env ind args t] computes stacks corresponding
    to the conversion of the eta expansion of t, considered as an inhabitant
    of ind, and the constructor of this inductive type applied to arguments args.
    @assumes [t] is a rigid term, and not a constructor;
    that [args] are valid arguments for the constructor of inductive [ind].
    @raise Not_found if the inductive is not a primitive record, or if the
    constructor is partially applied.
 *)
let eta_expand_ind_stack env (ind,u) args m' =
  let open Declarations in
  let mib = lookup_mind (fst ind) env in
  let specif = mib, mib.mind_packets.(snd ind) in
  (* disallow eta-exp for non-primitive records, also check postponed eta *)
  let () = if not (Declareops.is_record_with_eta specif u) then
    raise Not_found
  in
  match Declareops.inductive_make_projections ind mib with
  | None -> assert false
  | Some projs ->
    (* (Construct, pars1 .. parsm :: arg1...argn :: []) ~= m' ->
           arg1..argn ~= (proj1 t...projn t) where t = zip m' *)
    let pars = mib.Declarations.mind_nparams in
    let right = fapp_stack m' in
    (** Try to drop the params, might fail on partially applied constructors. *)
    let argss = try_drop_parameters pars args in
    let () = if not @@ Int.equal (Array.length projs) (Array.length argss)
      then raise Not_found (* partially applied constructor (missing non-param arguments) *)
    in
    let hstack = Array.map (fun (p,r) ->
        mkf (fctx @@ fst m') (* not sure about ctx here *)
          Red (* right can't be a constructor though *)
        @@ FProj (Projection.make p true, UVars.subst_instance_relevance u r, right))
        projs
    in
    [Zapp argss], [Zapp hstack]

(* Iota reduction: expansion of a fixpoint.
 * Given a fixpoint and a substitution, returns the corresponding
 * fixpoint body, and the substitution in which it should be
 * evaluated: its first variables are the fixpoint bodies
 *
 * FCLOS(fix Fi {F0 := T0 .. Fn-1 := Tn-1}, S)
 *    -> (S. FCLOS(F0,S) . ... . FCLOS(Fn-1,S), Ti)
 *)
(* does not deal with FLIFT *)
let contract_fix_vect ctx fix =
  let (thisbody, make_body, env, nfix) =
    match [@ocaml.warning "-4"] fix with
      | FFix (((reci,i),(_,_,bds as rdcl)),env) ->
          (bds.(i),
           (fun j -> mkf ctx Cstr @@ FFix (((reci,j),rdcl),env)),
           env, Array.length bds)
      | FCoFix ((i,(_,_,bds as rdcl)),env) ->
          (bds.(i),
           (fun j -> mkf ctx Cstr @@ FCoFix ((j,rdcl),env)),
           env, Array.length bds)
      | _ -> assert false
  in
  let rec mk_subs env i =
    if Int.equal i nfix then env
    else mk_subs (subs_cons (Regular (make_body i)) env) (i + 1)
  in
  (on_fst (fun env -> mk_subs env 0) env, thisbody)

let unfold_projection info ctx p r =
  if red_projection info.i_flags p
  then
    Some (Zproj (mkc ctx @@ Projection.repr p, r))
  else None

(************************************************************************)
(* Reduction of Native operators                                        *)

open Primred

module FNativeEntries =
  struct
    type elem = fconstr
    type args = fconstr array
    type evd = unit
    type uinstance = UVars.Instance.t
    type lft = int

    let mk_construct c =
      (* All constructors used in primitive functions are relevant *)
      mkf None Cstr @@ FConstruct (UVars.in_punivs c, [||])

    let get = Array.get

    let get_int () e =
      match [@ocaml.warning "-4"] fterm e with
      | FInt i -> i
      | _ -> assert false

    let get_float () e =
      match [@ocaml.warning "-4"] fterm e with
      | FFloat f -> f
      | _ -> assert false

    let get_string () e =
      match [@ocaml.warning "-4"] fterm e with
      | FString s -> s
      | _ -> assert false

    let get_parray () e =
      match [@ocaml.warning "-4"] fterm e with
      | FArray (_u,t,_ty,lft) -> lft, t
      | _ -> assert false

    let trivial_lift n = Int.equal n 0

    let lift n e = lift_fconstr n e

    let dummy = mkf None Ntrl @@ FRel 0

    let current_retro = ref Retroknowledge.empty
    let defined_int = ref false
    let fint = ref dummy

    let init_int retro =
      match retro.Retroknowledge.retro_int63 with
      | Some c ->
        defined_int := true;
        fint := mkf None Ntrl @@ FFlex (ConstKey (UVars.in_punivs c))
      | None -> defined_int := false

    let defined_float = ref false
    let ffloat = ref dummy

    let init_float retro =
      match retro.Retroknowledge.retro_float64 with
      | Some c ->
        defined_float := true;
        ffloat := mkf None Ntrl @@ FFlex (ConstKey (UVars.in_punivs c))
      | None -> defined_float := false

    let defined_string = ref false
    let fstring = ref dummy

    let init_string retro =
      match retro.Retroknowledge.retro_string with
      | Some c ->
        defined_string := true;
        fstring := mkf None Ntrl @@ FFlex (ConstKey (UVars.in_punivs c))
      | None -> defined_string := false

    let defined_bool = ref false
    let ftrue = ref dummy
    let ffalse = ref dummy

    let init_bool retro =
      match retro.Retroknowledge.retro_bool with
      | Some (ct,cf) ->
        defined_bool := true;
        ftrue := mk_construct ct;
        ffalse := mk_construct cf;
      | None -> defined_bool :=false

    let defined_carry = ref false
    let fC0 = ref dummy
    let fC1 = ref dummy

    let init_carry retro =
      match retro.Retroknowledge.retro_carry with
      | Some(c0,c1) ->
        defined_carry := true;
        fC0 := mk_construct c0;
        fC1 := mk_construct c1;
      | None -> defined_carry := false

    let defined_pair = ref false
    let fPair = ref dummy

    let init_pair retro =
      match retro.Retroknowledge.retro_pair with
      | Some c ->
        defined_pair := true;
        fPair := mk_construct c;
      | None -> defined_pair := false

    let defined_cmp = ref false
    let fEq = ref dummy
    let fLt = ref dummy
    let fGt = ref dummy
    let fcmp = ref dummy

    let init_cmp retro =
      match retro.Retroknowledge.retro_cmp with
      | Some (cEq, cLt, cGt) ->
        defined_cmp := true;
        fEq := mk_construct cEq;
        fLt := mk_construct cLt;
        fGt := mk_construct cGt;
        let (icmp, _) = cEq in
        fcmp := mkf None Ntrl @@ FInd (UVars.in_punivs icmp)
      | None -> defined_cmp := false

    let defined_f_cmp = ref false
    let fFEq = ref dummy
    let fFLt = ref dummy
    let fFGt = ref dummy
    let fFNotComparable = ref dummy

    let init_f_cmp retro =
      match retro.Retroknowledge.retro_f_cmp with
      | Some (cFEq, cFLt, cFGt, cFNotComparable) ->
        defined_f_cmp := true;
        fFEq := mk_construct cFEq;
        fFLt := mk_construct cFLt;
        fFGt := mk_construct cFGt;
        fFNotComparable := mk_construct cFNotComparable;
      | None -> defined_f_cmp := false

    let defined_f_class = ref false
    let fPNormal = ref dummy
    let fNNormal = ref dummy
    let fPSubn = ref dummy
    let fNSubn = ref dummy
    let fPZero = ref dummy
    let fNZero = ref dummy
    let fPInf = ref dummy
    let fNInf = ref dummy
    let fNaN = ref dummy

    let init_f_class retro =
      match retro.Retroknowledge.retro_f_class with
      | Some (cPNormal, cNNormal, cPSubn, cNSubn, cPZero, cNZero,
              cPInf, cNInf, cNaN) ->
        defined_f_class := true;
        fPNormal := mk_construct cPNormal;
        fNNormal := mk_construct cNNormal;
        fPSubn := mk_construct cPSubn;
        fNSubn := mk_construct cNSubn;
        fPZero := mk_construct cPZero;
        fNZero := mk_construct cNZero;
        fPInf := mk_construct cPInf;
        fNInf := mk_construct cNInf;
        fNaN := mk_construct cNaN;
      | None -> defined_f_class := false

    let defined_array = ref false

    let init_array retro =
      defined_array := Option.has_some retro.Retroknowledge.retro_array

    let init env =
      current_retro := Environ.retroknowledge env;
      init_int !current_retro;
      init_float !current_retro;
      init_string !current_retro;
      init_bool !current_retro;
      init_carry !current_retro;
      init_pair !current_retro;
      init_cmp !current_retro;
      init_f_cmp !current_retro;
      init_f_class !current_retro;
      init_array !current_retro

    let check_env env =
      if not (!current_retro == Environ.retroknowledge env) then init env

    let check_int env =
      check_env env;
      assert (!defined_int)

    let check_float env =
      check_env env;
      assert (!defined_float)

    let check_string env =
      check_env env;
      assert (!defined_string)

    let check_bool env =
      check_env env;
      assert (!defined_bool)

    let check_carry env =
      check_env env;
      assert (!defined_carry && !defined_int)

    let check_pair env =
      check_env env;
      assert (!defined_pair && !defined_int)

    let check_cmp env =
      check_env env;
      assert (!defined_cmp)

    let check_f_cmp env =
      check_env env;
      assert (!defined_f_cmp)

    let check_f_class env =
      check_env env;
      assert (!defined_f_class)

    let check_array env =
      check_env env;
      assert (!defined_array)

    let mkInt env i =
      check_int env;
      mkf None Cstr @@ FInt i

    let mkFloat env f =
      check_float env;
      mkf None Cstr @@ FFloat f

    let mkString env s =
      check_string env;
      mkf None Cstr @@ FString s

    let mkBool env b =
      check_bool env;
      if b then !ftrue else !ffalse

    let mkCarry env b e =
      check_carry env;
      mkFApp (if b then !fC1 else !fC0) [|!fint;e|]

    let mkIntPair env e1 e2 =
      check_pair env;
      mkFApp !fPair [|!fint;!fint;e1;e2|]

    let mkFloatIntPair env f i =
      check_pair env;
      check_float env;
      mkFApp !fPair [|!ffloat;!fint;f;i|]

    let mkLt env =
      check_cmp env;
      !fLt

    let mkEq env =
      check_cmp env;
      !fEq

    let mkGt env =
      check_cmp env;
      !fGt

    let mkFLt env =
      check_f_cmp env;
      !fFLt

    let mkFEq env =
      check_f_cmp env;
      !fFEq

    let mkFGt env =
      check_f_cmp env;
      !fFGt

    let mkFNotComparable env =
      check_f_cmp env;
      !fFNotComparable

    let mkPNormal env =
      check_f_class env;
      !fPNormal

    let mkNNormal env =
      check_f_class env;
      !fNNormal

    let mkPSubn env =
      check_f_class env;
      !fPSubn

    let mkNSubn env =
      check_f_class env;
      !fNSubn

    let mkPZero env =
      check_f_class env;
      !fPZero

    let mkNZero env =
      check_f_class env;
      !fNZero

    let mkPInf env =
      check_f_class env;
      !fPInf

    let mkNInf env =
      check_f_class env;
      !fNInf

    let mkNaN env =
      check_f_class env;
      !fNaN

    let mkArray env u t ty =
      check_array env;
      mkf None Cstr @@ FArray (u,t,ty,0)

  end

module FredNative = RedNative(FNativeEntries)

let rec skip_irrelevant_stack info stk = match stk with
| [] -> []
| (Zshift _ | Zapp _) :: s -> skip_irrelevant_stack info s
| (Zfix _ | Zproj _) :: s ->
  (* Typing rules ensure that fix / proj over SProp is irrelevant *)
  skip_irrelevant_stack info s
| ZcaseT (_, _, _, (_,r), _, e) :: s ->
  let r = usubst_relevance e r in
  if is_irrelevant info r then skip_irrelevant_stack info s
  else stk
| Zprimitive _ :: _ -> assert false (* no irrelevant primitives so far *)
| Zupdate m :: s ->
  (** The stack contains [Zupdate] marks only if in sharing mode *)
  let () = update m Cstr None FIrrelevant in
  skip_irrelevant_stack info s

let is_irrelevant_constructor infos ((ind,_),u) =
  is_irrelevant infos @@ UVars.subst_instance_relevance u @@ ind_relevance ind (info_env infos)

(*********************************************************************)
(* A machine that inspects the head of a term until it finds an
   atom or a subterm that may produce a redex (abstraction,
   constructor, cofix, letin, constant), or a neutral term (product,
   inductive) *)
let rec knh info tab m stk =
  let () = update_time tab (fctx m) in
  match fterm m with
    | FLIFT(k,a) -> knh info tab a (zshift k stk)
    | FCLOS(t,e) -> knht info tab e (fctx m) t (zupdate info m stk)
    | FLOCKED -> assert false
    | FApp(a,b) -> knh info tab a (append_stack b (zupdate info m stk))
    | FCaseT(ci,u,pms,(_,r as p),t,br,e) ->
      let r' = usubst_relevance e r in
      if is_irrelevant info r' then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        knh info tab t (ZcaseT(mkc (fctx m) ci,u,pms,p,br,e)::zupdate info m stk)
    | FFix (((ri, n), (lna, _, _)), e) ->
      if is_irrelevant info (usubst_relevance e (lna.(n)).binder_relevance) then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        (match get_nth_arg m ri.(n) stk with
             (Some(pars,arg),stk') -> knh info tab arg (Zfix(m,pars)::stk')
           | (None, stk') -> (m,stk'))
    | FProj (p,r,c) ->
      if is_irrelevant info r then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
      (match unfold_projection info (fctx m) p r with
       | None -> (m, stk)
       | Some s -> knh info tab c (s :: zupdate info m stk))
    | FConstruct _ -> strip_update_shift_absorb_app m stk

(* cases where knh stops *)
    | (FFlex _|FLetIn _|FEvar _|FCaseInvert _|FIrrelevant|
       FCoFix _|FLambda _|FRel _|FAtom _|FInd _|FProd _|FInt _|FFloat _|
       FString _|FArray _) ->
        (m, stk)

(* The same for pure terms *)
and knht info tab e ctx t stk =
  let () = update_time tab ctx in
  match Constr.repr_node t with
  | Rel { index = n; _ } ->
    begin match clos_rel (fst e) n with
    | Regular v -> knh info tab v stk
    | HigherOrder _ -> CErrors.anomaly Pp.(str "Uncaught pattern variable")
    end
  | App { head = f; args; _ } ->
    begin match [@ocaml.warning "-4"] Constr.repr_node f with
    | Rel { index = n; _ } ->
      let args = mk_clos_vect ctx e args in
      begin match clos_rel (fst e) n with
      | Regular t -> knh info tab t (append_stack args stk)
      | HigherOrder (nargs, term) ->
        let subs', args = Array.chop nargs args in
        let id = subs_id (Range.length info.i_relevances) in
        let subs' = Array.fold_left (fun s v -> subs_cons (Regular v) s) id subs' in
        let head = resubst subs' term in
        knh info tab head (append_stack args stk)
      end
    | _ -> knht info tab e ctx f (append_stack (mk_clos_vect ctx e args) stk)
    end
    | Case { info = ci; instance = u; params = pms; predicate = (_,r as p);
        invert = NoInvert; scrutinee = t; branches = br; _ } ->
      if is_irrelevant info (usubst_relevance e r) then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        knht info tab e ctx t (ZcaseT(mkc ctx ci, u, pms, p, br, e)::stk)
    | Case { info = ci; instance = u; params = pms; predicate = (_,r as p);
        invert = CaseInvert{indices}; scrutinee = t; branches = br; _ } ->
      if is_irrelevant info (usubst_relevance e r) then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        let term = FCaseInvert (ci, u, pms, p, (Array.map (mk_clos ctx e) indices), mk_clos ctx e t, br, e) in
        mkf ctx Red term, stk
    | Fix { fix = (((_, n), (lna, _, _)) as fx); _ } ->
      if is_irrelevant info (usubst_relevance e (lna.(n)).binder_relevance) then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        knh info tab (mkf ctx Cstr @@ FFix (fx, e)) stk
    | Cast { term = a; _ } -> knht info tab e ctx a stk
    | Proj { proj = p; relevance = r; term = c; _ } ->
      let r = usubst_relevance e r in
      if is_irrelevant info r then
        (mk_irrelevant, skip_irrelevant_stack info stk)
      else begin match unfold_projection info ctx p r with
      | None -> (mkf ctx Red @@ FProj (p, r, mk_clos ctx e c), stk)
      | Some s -> knht info tab e ctx c (s :: stk)
      end
    | Construct _ -> knh info tab (mk_clos ctx e t) stk
    | (Ind _|Const _|Var _|Meta _ | Sort _ | Int _|Float _|String _) -> (mk_clos ctx e t, stk)
    | CoFix { cofix = cfx; _ } ->
      mkf ctx Cstr @@ FCoFix (cfx,e), stk
    | Lambda _ -> mkf ctx Cstr @@ mk_lambda e t, stk
    | Prod { binder = n; typ = t; body = c; _ } ->
      mkf ctx Ntrl @@ FProd (n, mk_clos ctx e t, c, e), stk
    | LetIn { binder = n; value = b; typ = t; body = c; _ } ->
      mkf ctx Red @@ FLetIn (n, mk_clos ctx e b, mk_clos ctx e t, c, e), stk
    | Evar { evar = ev; _ } ->
      begin match info.i_cache.i_sigma.evar_expand ev with
      | EvarDefined c -> knht info tab e ctx c stk
      | EvarUndefined (evk, args) ->
        assert (UVars.Instance.is_empty (snd e));
        if info.i_cache.i_mode = Conversion && info.i_cache.i_sigma.evar_irrelevant ev then
          (mk_irrelevant, skip_irrelevant_stack info stk)
        else
          let repack = info.i_cache.i_sigma.evar_repack in
          mkf ctx Ntrl @@ FEvar (evk, args, e, repack), stk
      end
    | Array { instance = u; values = t; default = def; typ = ty; _ } ->
      let u = usubst_instance e u in
      let len = Array.length t in
      let ty = mk_clos ctx e ty in
      let t = Parray.init (Uint63.of_int len) (fun i -> mk_clos ctx e t.(i)) (mk_clos ctx e def) in
      let term = FArray (u,t,ty,0) in
      knh info tab (mkf ctx Cstr term) stk

(************************************************************************)

let conv : (clos_infos -> clos_tab -> fconstr -> fconstr -> bool) ref
  = ref (fun _ _ _ _ -> (assert false : bool))
let set_conv f = conv := f

type ('a, 'b) reduction = {
  red_ret : clos_infos -> clos_tab -> pat_state:'b -> ?failed:bool -> (fconstr * stack) -> 'a;
  red_kni : clos_infos -> clos_tab -> pat_state:'b -> fconstr -> stack -> 'a;
  red_knit : clos_infos -> clos_tab -> pat_state:'b -> usubs -> current_context -> Constr.t -> stack -> 'a;
}

type (_, _) escape =
  | No:  ('i, 'i) escape
  | Yes: ('a, 'a option) escape

module RedPattern :
sig

type resume_state

type _ depth =
  | Nil: (fconstr * stack, 'ret) escape -> 'ret depth
  | Cons: resume_state * 'ret depth -> 'ret depth

val match_symbol : ('a, 'a depth) reduction -> clos_infos -> clos_tab ->
  pat_state:'a depth -> table_key -> UVars.Instance.t * bool * machine_rewrite_rule list -> stack -> 'a

val match_head : ('a, 'a depth) reduction -> clos_infos -> clos_tab ->
  pat_state:'a depth -> resume_state -> fconstr -> stack -> 'a

end =
struct

type partial_subst = {
  subst: (int * fconstr, Sorts.Quality.t, Univ.Level.t) Partial_subst.t;
  rhs: constr;
}

type subst_status = Dead | Live of partial_subst

type 'a status =
  | Check of 'a
  | Ignore

module Status = struct
  let split_array n = function
  | Check a when Array.length a <> n -> invalid_arg "Status.split_array"
  | Check a -> Array.init n (fun i -> Check (Array.unsafe_get a i))
  | Ignore as p -> Array.make n p

  let fold_left f a = function Check b -> f a b | Ignore -> a
end

type ('a, 'b) next =
  | Continue of 'a
  | Return of 'b

type state =
  | LocStart of {
      elims: pattern_elimination list status array;
      depth: int;
      stack: stack;
      next: state_next;
    }
  | LocArg of {
      patterns: pattern_argument status array;
      depth: int;
      arg: fconstr;
      next: state;
    }

and state_next = (state, bool * fconstr * stack) next

type resume_state = {
  states: subst_status array;
  depth: int;
  patterns: head_elimination status array;
  next: state;
}

type _ depth =
  | Nil: (fconstr * stack, 'ret) escape -> 'ret depth
  | Cons: resume_state * 'ret depth -> 'ret depth

let extract_or_kill filter a status =
  let step elim status =
    match elim, status with
    | Ignore, s -> s
    | _, Dead -> Dead
    | Check e, Live s -> match filter (e, s) with
      | None -> Dead
      | Some s -> Live s
  in
  Array.map2 step a status

let extract_or_kill2 filter a status =
  let step elim status =
    match elim, status with
   | Ignore, s -> Ignore, s
   | _, Dead -> Ignore, Dead
   | Check e, Live s -> match filter (e, s) with
      | None -> Ignore, Dead
      | Some (p, s) -> Check p, Live s
  in
  Array.split @@ Array.map2 step a status

let extract_or_kill3 filter a status =
  let step elim status =
    match elim, status with
    | Ignore, s -> Ignore, Ignore, s
    | _, Dead -> Ignore, Ignore, Dead
    | Check e, Live s -> match filter (e, s) with
      | None -> Ignore, Ignore, Dead
      | Some (p1, p2, s) -> Check p1, Check p2, Live s
  in
  Array.split3 @@ Array.map2 step a status

let extract_or_kill4 filter a status =
  let step elim status =
    match elim, status with
    | Ignore, s -> Ignore, Ignore, Ignore, s
    | _, Dead -> Ignore, Ignore, Ignore, Dead
    | Check e, Live s -> match filter (e, s) with
      | None -> Ignore, Ignore, Ignore, Dead
      | Some (p1, p2, p3, s) -> Check p1, Check p2, Check p3, Live s
  in
  Array.split4 @@ Array.map2 step a status

let rec match_main : type a. (a, a depth) reduction -> _ -> _ -> pat_state:a depth -> _ -> _ -> a =
  fun red info tab ~pat_state states loc ->
  if Array.for_all (function Dead -> true | Live _ -> false) states then match_kill red info tab ~pat_state loc else
  match [@ocaml.warning "-4"] loc with
  | LocStart { elims; depth; stack; next = Return _ as next } ->
    begin match Array.find2_map (fun state elim -> match state, elim with Live s, Check [] -> Some s | _ -> None) states elims with
    | Some { subst; rhs } ->
        let subst, qsubst, usubst = Partial_subst.to_arrays subst in
        let subst = Array.fold_right (fun (n, v) s -> subs_cons (HigherOrder (n, v)) s) subst (subs_id 0) in
        let usubst = UVars.Instance.of_array (qsubst, usubst) in
        let m' = mk_clos None (subst, usubst) rhs in
        begin match pat_state with
        | Nil Yes -> Some (m', stack)
        | _ -> red.red_kni info tab ~pat_state m' stack
        end
    | None -> match_elim red info tab ~pat_state next depth states elims stack
    end
  | LocArg { patterns; depth; arg; next } ->
      match_arg red info tab ~pat_state next depth states patterns arg
  | LocStart { elims; depth; stack; next } ->
      match_elim red info tab ~pat_state next depth states elims stack

and match_kill : 'a. ('a, 'a depth) reduction -> _ -> _ -> pat_state:'a depth -> _ -> 'a =
  fun red info tab ~pat_state -> function
  | LocArg { next; _ } -> match_kill red info tab ~pat_state next
  | LocStart { next; _ } ->
      match next with
      | Continue next -> match_kill red info tab ~pat_state next
      | Return k -> try_unfoldfix red info tab ~pat_state k

and match_endstack red info tab ~pat_state states next =
  match next with
  | Continue next -> match_main red info tab ~pat_state states next
  | Return k ->
      assert (Array.for_all (function Dead -> true | Live _ -> false) states);
      try_unfoldfix red info tab ~pat_state k

and try_unfoldfix red info tab ~pat_state (b, m, stk) =
  if not b then red.red_ret info tab ~pat_state ~failed:true (m, stk) else
  let rarg, stack = strip_update_shift_absorb_app m stk in
  match [@ocaml.warning "-4"] stack with
  | Zfix (fx, par) :: s ->
    let stk' = par @ append_stack [|rarg|] s in
    let (fxe,fxbd) = contract_fix_vect (fctx fx) (fterm fx) in
    red.red_knit info tab ~pat_state fxe (fctx fx) fxbd stk'
  | _ -> red.red_ret info tab ~pat_state ~failed:true (m, stk)

and match_elim : 'a. ('a, 'a depth) reduction -> _ -> _ -> pat_state:'a depth -> _ -> _ -> _ -> _ -> _ -> 'a =
  fun red info tab ~pat_state next depth states elims stk ->
  match stk with
  | Zapp args :: s ->
      let pargselims, states = extract_or_kill2 (function [@ocaml.warning "-4"] PEApp pargs :: es, subst -> Some ((pargs, es), subst) | _ -> None) elims states in
      let na = Array.length args in
      let np = Array.fold_left (Status.fold_left (fun a (pargs, _) -> min a (Array.length pargs))) na pargselims in
      let pargs, elims, states =
        extract_or_kill3 (fun ((pargs, elims), subst) ->
          let npp = Array.length pargs in
          if npp == np then Some (pargs, elims, subst) else
          let fst, lst = Array.chop np pargs in
          Some (fst, PEApp lst :: elims, subst))
          pargselims states
      in
      let args, rest = Array.chop np args in
      let stack = if Array.length rest > 0 then Zapp rest :: s else s in
      let loc = LocStart { elims; depth; stack; next } in
      let loc = Array.fold_right2 (fun patterns arg next -> LocArg { patterns; depth; arg; next }) (Array.transpose (Array.map (Status.split_array np) pargs)) args loc in
      match_main red info tab ~pat_state states loc
  | ZcaseT (ci, u, pms, ((pctx, p), _), brs, e) :: s ->
      let ctx = cctx ci and ci = cval ci in
      let prets, pbrss, elims, states = extract_or_kill4 (function [@ocaml.warning "-4"]
      | PECase (pind, pret, pbrs) :: es, subst ->
        if not @@ QInd.equal (info_env info) pind ci.ci_ind then None else
          Some (pret, pbrs, es, subst)
      | _ -> None)
          elims states
      in
      let mib = Environ.lookup_mind (fst ci.ci_ind) info.i_cache.i_env in
      let mip = mib.mind_packets.(snd ci.ci_ind) in
      let ind_subst = inductive_subst mib u (Array.map (mk_clos ctx e) pms) in
      let loc = LocStart { elims; depth; stack=s; next } in
      let loc = Array.fold_right_i (fun i patterns next ->
        let brctx, br = brs.(i) in
        let brdepth, br_e =
          if Int.equal mip.mind_consnrealdecls.(i) mip.mind_consnrealargs.(i) then
            let brdepth = Array.length brctx in
            brdepth, usubs_liftn brdepth e
          else
            let ctx, _ = List.chop mip.mind_consnrealdecls.(i) (fst mip.mind_nf_lc.(i)) in
            let ctx = List.map Context.Rel.Declaration.get_value ctx in
            esubst_of_context ctx ind_subst e
        in
        LocArg { patterns; depth = brdepth+depth; arg = mk_clos ctx br_e br; next })
        (Array.transpose (Array.map (Status.split_array (Array.length brs)) pbrss)) loc in
      let pdepth, pred_e =
        if Int.equal mip.mind_nrealargs mip.mind_nrealdecls then
          let pdepth = Array.length pctx in
          pdepth, usubs_liftn pdepth e
        else
          let ctx, _ = List.chop mip.mind_nrealdecls mip.mind_arity_ctxt in
          let open Context.Rel.Declaration in
          (* Add the inductive binder *)
          let ctx = None :: List.map get_value ctx in
          esubst_of_context ctx ind_subst e
      in
      let loc = LocArg { patterns = prets; depth = pdepth + depth; arg = mk_clos ctx pred_e p; next = loc } in
      match_main red info tab ~pat_state states loc
  | Zproj (proj', _) :: s ->
      let proj' = cval proj' in
      let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
      | PEProj proj :: es, subst ->
        if not @@ QProjection.Repr.equal (info_env info) proj proj' then None else
        Some (es, subst)
      | _ -> None) elims states
      in
      let loc = LocStart { elims; depth; stack=s; next } in
      match_main red info tab ~pat_state states loc
  | Zfix _ :: _ | Zprimitive _ :: _ ->
      let states = extract_or_kill (fun _ -> None) elims states in
      match_endstack red info tab ~pat_state states next
  | (Zshift _ | Zupdate _) :: _ -> assert false
  | [] ->
      let states = extract_or_kill (function [], subst -> Some subst | _ -> None) elims states in
      match_endstack red info tab ~pat_state states next

and match_arg : 'a. ('a, 'a depth) reduction -> _ -> _ -> pat_state:'a depth -> _ -> _ -> _ -> _ -> _ -> 'a =
  fun red info tab ~pat_state next depth states patterns t ->
  let match_deeper = ref false in
  let t' = depth, t in
  let patterns, states = Array.split @@ Array.map2
    (function Dead -> fun _ -> Ignore, Dead | (Live ({ subst; _ } as psubst) as state) -> function
      | Ignore -> Ignore, state
      | Check EHole i -> Ignore, Live { psubst with subst = Partial_subst.add_term i t' subst }
      | Check EHoleIgnored -> Ignore, state
      | Check ERigid p -> match_deeper := true; Check p, state
    ) states patterns in
  if !match_deeper then
    let pat_state = Cons ({ states; depth; patterns; next }, pat_state) in
    red.red_kni info tab ~pat_state t []
  else
    match_main red info tab ~pat_state states next

and match_head red info tab ~pat_state next depth states patterns t stack =
  match [@ocaml.warning "-4"] fterm t with
  | FInd (ind', u) ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHInd (ind, pu), elims), psubst ->
      if not @@ QInd.equal (info_env info) ind ind' then None else
      let subst = UVars.Instance.pattern_match pu u psubst.subst in
      Option.map (fun subst -> elims, { psubst with subst }) subst
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FConstruct ((constr', u), args) ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHConstr (constr, pu), elims), psubst ->
      if not @@ QConstruct.equal (info_env info) constr constr' then None else
      let subst = UVars.Instance.pattern_match pu u psubst.subst in
      Option.map (fun subst -> elims, { psubst with subst }) subst
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack=append_stack args stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FAtom t' -> begin match [@ocaml.warning "-4"] Constr.repr_node t' with
    | Sort { sort = s; _ } ->
      let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
      | (PHSort ps, elims), psubst ->
        let subst = Sorts.pattern_match ps s psubst.subst in
        Option.map (fun subst -> elims, { psubst with subst }) subst
      | _ -> None) patterns states
      in
      let loc = LocStart { elims; depth; stack; next=Continue next } in
      match_main red info tab ~pat_state states loc
    | Meta _ ->
      let elims, states = extract_or_kill2 (fun _ -> None) patterns states in
      let loc = LocStart { elims; depth; stack; next=Continue next } in
      match_main red info tab ~pat_state states loc
    | _ -> assert false
    end
  | FFlex (ConstKey (c', u)) ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHSymbol (c, pu), elims), psubst ->
      if not @@ QConstant.equal (info_env info) c c' then None else
      let subst = UVars.Instance.pattern_match pu u psubst.subst in
      Option.map (fun subst -> elims, { psubst with subst }) subst
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FRel n ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHRel n', elims), psubst ->
      if not @@ Int.equal n n' then None else
      Some (elims, psubst)
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FInt i' ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHInt i, elims), psubst ->
      if not @@ Uint63.equal i i' then None else
      Some (elims, psubst)
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FFloat f' ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHFloat f, elims), psubst ->
      if not @@ Float64.equal f f' then None else
      Some (elims, psubst)
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FString s' ->
    let elims, states = extract_or_kill2 (function [@ocaml.warning "-4"]
    | (PHString s, elims), psubst ->
      if not @@ Pstring.equal s s' then None else
      Some (elims, psubst)
    | _ -> None) patterns states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    match_main red info tab ~pat_state states loc
  | FProd (_, ty, body, e) ->
    let tysbodyelims, states = extract_or_kill2 (function [@ocaml.warning "-4"] (PHProd (ptys, pbod), es), psubst -> Some ((ptys, pbod, es), psubst) | _ -> None) patterns states in
    let pty, pbody, elims, states = extract_or_kill4 (fun ((ptys, pbod, elims), psubst) ->
        match Array.length ptys with
        | 0 -> assert false
        | 1 -> Some (ptys.(0), pbod, elims, psubst)
        | n ->
          let rem = Array.sub ptys 1 (n-1) in
          Some (ptys.(0), ERigid (PHProd (rem, pbod), []), elims, psubst)
      ) tysbodyelims states
    in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    let loc = LocArg { patterns = pbody; depth = 1 + depth; arg = mk_clos None (usubs_lift e) body; next = loc } in
    let loc = LocArg { patterns = pty; depth; arg = ty; next = loc } in
    match_main red info tab ~pat_state states loc
  | FLambda (na, ntys, body, e) ->
    let tysbodyelims, states = extract_or_kill2 (function [@ocaml.warning "-4"] (PHLambda (ptys, pbod), es), psubst when Array.length ptys <= na -> Some ((ptys, pbod, es), psubst) | _ -> None) patterns states in
    let na = Array.fold_left (Status.fold_left (fun a (p1, _, _) -> min a (Array.length p1))) na tysbodyelims in
    assert (na > 0);
    let ptys, pbody, elims, states = extract_or_kill4 (fun ((ptys, pbod, elims), psubst) ->
      let np = Array.length ptys in
      if np == na then Some (ptys, ERigid pbod, elims, psubst) else
      let fst, lst = Array.chop na ptys in
      Some (fst, ERigid (PHLambda (lst, pbod), []), elims, psubst)
      ) tysbodyelims states
    in
    let ntys, tys' = List.chop na ntys in
    let body = Term.compose_lam (List.rev tys') body in
    let tys = Array.of_list ntys in
    let tys = Array.mapi (fun n (_, t) -> n, mk_clos None (usubs_liftn n e) t) tys in
    let loc = LocStart { elims; depth; stack; next=Continue next } in
    let loc = LocArg { patterns = pbody; depth = Array.length tys + depth; arg = mk_clos None (usubs_liftn na e) body; next = loc } in
    let loc = Array.fold_right2 (fun patterns (ldepth, arg) next -> LocArg { patterns; depth = ldepth + depth; arg; next }) (Array.transpose (Array.map (Status.split_array na) ptys)) tys loc
    in
    match_main red info tab ~pat_state states loc

    (* Valid return values of knh / strip_shift_update *)
  | FFlex (VarKey _) | FIrrelevant | FFlex (RelKey _)
  | FLetIn _ | FEvar _ | FCaseInvert _
  | FFix _ | FCoFix _ | FProj _ | FArray _ | FLIFT _ ->
    let states = extract_or_kill (fun _ -> None) patterns states in
    match_main red info tab ~pat_state states next

  | FLOCKED | FCLOS _ | FApp _ | FCaseT _ -> assert false

let match_symbol red info tab ~pat_state fl (u, b, r) stk =
  let unfold_fix = b && red_set info.i_flags fFIX in
  let states, elims = Array.split @@ Array.map
    (fun r ->
      let pu, es = r.lhs_pat in
      let subst = Partial_subst.make r.nvars in
      let subst = UVars.Instance.pattern_match pu u subst in
      match subst with
      | Some subst -> Live { subst; rhs = r.Declarations.rhs }, Check es
      | None -> Dead, Ignore
    ) (Array.of_list r)
  in
  let m = mkf None Red @@ FFlex fl in
  (* Stack purification is needed before entering the matcher machinery *)
  let _, stack = strip_update_shift (m, stk) in
  let loc = LocStart { elims; depth=0; stack; next = Return (unfold_fix, m, stack) } in
  match_main red info tab ~pat_state states loc

let match_head red info tab ~pat_state { states; depth; patterns; next } m stk =
  match_head red info tab ~pat_state next depth states patterns m stk

end

type 'a depth = 'a RedPattern.depth

let lazy_trace_flag, lazy_trace = CDebug.create_full ~name:"lazy-trace" ()

let pr_step = function
  | Beta  -> "beta "
  | Delta -> "delta"
  | Match -> "match"
  | Fix   -> "fix  "

let lazy_trace flag ctx = lazy_trace Pp.(fun () ->
    hov 2
      (str (pr_step flag) ++ str " in" ++ spc() ++
       match ctx with
       | None | Some [] -> str "top"
       | Some kns -> prlist_with_sep pr_comma GlobRef.print kns))

let record_step_in records flag ctx =
  let record = match RedContextTbl.find_opt records ctx with
    | Some record -> record
    | None ->
      let record = empty_recorded_steps () in
      RedContextTbl.add records ctx record;
      record
  in
  add_step record flag

let record_step tab flag ctx =
  if Coq_config.lazy_profile then begin
    update_time tab ctx;
    let () = match tab.recorded_steps, !global_steps with
      | None, None -> ()
      | Some records, None | None, Some records ->
        let num,denum = !RecordedSteps.sample_rate in
        (* sample [num / denum] of the steps *)
        if num = denum || Random.int denum < num then
          record_step_in records flag ctx
      | Some records1, Some records2 ->
        let num,denum = !RecordedSteps.sample_rate in
        (* sample [num / denum] of the steps *)
        if num = denum || Random.int denum < num then begin
          record_step_in records1 flag ctx;
          record_step_in records2 flag ctx
        end
    in
    lazy_trace flag ctx
  end

let cons_context fl ctx =
  let kn = let open GlobRef in
    match fl with
    | ConstKey (kn,_) -> Some (ConstRef kn)
    | VarKey id -> Some (VarRef id)
    | RelKey _ -> None
  in
  match kn with
  | None -> None
  | Some kn ->
    let ctx = match ctx with
      | None -> Some [kn]
      | Some ctx -> Some (kn::ctx)
    in
    ctx

let push_context fl ctx v =
  match cons_context fl ctx with
  | None -> ()
  | Some _ as ctx ->
    set_fctx v ctx

let push_context tab fl ctx v =
  if Option.is_empty !global_steps &&
     Option.is_empty tab.recorded_steps &&
     not (CDebug.get_flag lazy_trace_flag)
  then ()
  else push_context fl ctx v

(* Computes a weak head normal form from the result of knh. *)
let rec knr info tab ~pat_state m stk =
  match fterm m with
  | FLambda(n,tys,f,e) when red_set info.i_flags fBETA ->
      (match get_args (fctx m) n tys f e stk with
          Inl e', s ->
          (* XXX should we count 1 step or length(args) steps? *)
          record_step tab Beta (fctx m);
          knit info tab ~pat_state e' (fctx m) f s
        | Inr lam, s ->
          (* XXX if we count length(args) above we should do so here too *)
          knr_ret info tab ~pat_state (lam,s))
  | FFlex fl when red_set info.i_flags fDELTA ->
      (* TODO missing record_step for non-Def definitions *)
      (match Table.lookup info tab.tab fl with
        | Def (v, _) ->
          push_context tab fl (fctx m) v;
          record_step tab Delta (fctx v);
          kni info tab ~pat_state v stk
        | Primitive op ->
          if check_native_args op stk then
            let ctx = cons_context fl (fctx m) in
            let () = record_step tab Delta ctx in
            let c = match fl with ConstKey c -> c | RelKey _ | VarKey _ -> assert false in
            let rargs, a, nargs, stk = get_native_args1 op c stk in
            kni info tab ~pat_state a (Zprimitive(mkc ctx op,c,rargs,nargs)::stk)
          else
            (* Similarly to fix, partially applied primitives are not Ntrl! *)
            knr_ret info tab ~pat_state (m, stk)
        | Symbol (u, b, r) ->
          RedPattern.match_symbol knred info tab ~pat_state fl (u, b, r) stk
        | Undef _ | OpaqueDef _ -> (set_ntrl m; knr_ret info tab ~pat_state (m,stk)))
  | FConstruct (c, args) ->
    let use_match = red_set info.i_flags fMATCH in
    let use_fix = red_set info.i_flags fFIX in
    begin match [@ocaml.warning "-4"] stk with
    | (Zshift _ | Zupdate _ | Zapp _) :: _ ->
      assert false (* knh / strip_update_shift_absorb_app *)
    | ZcaseT(ci,_,pms,_,br,e)::s when use_match ->
      let case_ctx = cctx ci and ci = cval ci in
      (* instance on the case and instance on the constructor are compatible by typing *)
      record_step tab Match case_ctx;
      let (br, e) = get_branch info ci pms c args br e in
      knit info tab ~pat_state e case_ctx br s
    | Zfix(fx,par)::s when use_fix ->
      let stk' = par @ append_stack [|m|] s in
      record_step tab Fix (fctx fx);
      let (fxe,fxbd) = contract_fix_vect (fctx fx) (fterm fx) in
      knit info tab ~pat_state fxe (fctx fx) fxbd stk'
    | Zproj (p,_)::s when use_match ->
      let proj_ctx = cctx p and p = cval p in
      let rargs = drop_parameters (Projection.Repr.npars p) args in
      let rarg = rargs.(Projection.Repr.arg p) in
      record_step tab Match proj_ctx;
      kni info tab ~pat_state rarg s
    | _ ->
      if is_irrelevant_constructor info c then
        knr_ret info tab ~pat_state (mk_irrelevant, skip_irrelevant_stack info stk)
      else
        knr_ret info tab ~pat_state (m, stk)
    end
  | FCoFix ((i, (lna, _, _)), e) ->
    if is_irrelevant info (usubst_relevance e (lna.(i)).binder_relevance) then
      knr_ret info tab ~pat_state (mk_irrelevant, skip_irrelevant_stack info stk)
    else if red_set info.i_flags fCOFIX then
      (match strip_update_shift_app m stk with
        | (_, _, args, (((ZcaseT _|Zproj _)::_) as stk')) ->
            let (fxe,fxbd) = contract_fix_vect (fctx m) (fterm m) in
            (* TODO record_step *)
            knit info tab ~pat_state fxe (fctx m) fxbd (args@stk')
        | (_, _, args, ((Zapp _ | Zfix _ | Zshift _ | Zupdate _ | Zprimitive _) :: _ | [] as s)) ->
            knr_ret info tab ~pat_state (m,args@s))
    else knr_ret info tab ~pat_state (m, stk)
  | FLetIn (_,v,_,bd,e) when red_set info.i_flags fZETA ->
      (* TODO record_step *)
      knit info tab ~pat_state (usubs_cons v e) (fctx m) bd stk
  | FInt _ | FFloat _ | FString _ | FArray _ ->
    (match [@ocaml.warning "-4"] strip_update_shift_app m stk with
     | (_, m, _, Zprimitive(ctxop,(_,u as c),rargs,nargs)::s) ->
       let ctx = cctx ctxop and op = cval ctxop in
       let (rargs, nargs) = skip_native_args (m::rargs) nargs in
       begin match nargs with
       | [] ->
           let () = record_step tab Match ctx in
           let args = match rargs with
           | [] -> [||]
           | [a] -> [|a|]
           | [a; b] -> [|b; a|]
           | [a; b; c] -> [|c; b; a|]
           | [a; b; c; d] -> [|d; c; b; a|]
           | _ -> Array.rev_of_list rargs
           in
           begin match FredNative.red_prim (info_env info) () op u args with
            | Some m -> kni info tab ~pat_state m s
            | None -> assert false
           end
         | (kd,a)::nargs ->
           assert (kd = CPrimitives.Kwhnf);
           kni info tab ~pat_state a (Zprimitive(ctxop,c,rargs,nargs)::s)
             end
     | (depth, _, _, stk) -> knr_ret info tab ~pat_state (m,zshift depth stk))
  | FCaseInvert (ci, u, pms, ((_pnas, p), _r), iv, _c, v, env) when red_set info.i_flags fMATCH ->
    (* TODO record_step *)
    begin match case_inversion info tab ci u pms p iv v env with
      | Some c -> knit info tab ~pat_state env (fctx m) c stk
      | None -> knr_ret info tab ~pat_state (m, stk)
    end
  | FIrrelevant ->
    let stk = skip_irrelevant_stack info stk in
    knr_ret info tab ~pat_state (m, stk)
  | FProd _ | FAtom _ | FInd _ (* relevant statically *)
  | FCaseInvert _ | FProj _ | FFix _ | FEvar _ (* relevant because of knh(t) *)
  | FLambda _ | FFlex _ | FRel _ (* irrelevance handled by conversion *)
  | FLetIn _ (* only happens in reduction mode *) ->
    knr_ret info tab ~pat_state (m, stk)
  | FLOCKED | FCLOS _ | FApp _ | FCaseT _ | FLIFT _ ->
    (* ruled out by knh(t) *)
    assert false

and knr_ret : type a. _ -> _ -> pat_state: a depth -> ?failed: _ -> _ -> a =
  fun info tab ~pat_state ?(failed=false) i ->
  match pat_state with
  | RedPattern.Cons (patt, pat_state) ->
      (* Stack purification is needed before entering the matcher machinery *)
      let m, stk = strip_update_shift i in
      RedPattern.match_head knred info tab ~pat_state patt m stk
  | RedPattern.Nil b ->
    let () = update_time ~force:true tab (fctx @@ fst i) in
    match b with No -> i | Yes -> if failed then None else Some i

(* Computes the weak head normal form of a term *)
and kni info tab ~pat_state m stk =
  let (hm,s) = knh info tab m stk in
  knr info tab ~pat_state hm s
and knit info tab ~pat_state e ctx t stk =
  let (ht,s) = knht info tab e ctx t stk in
  knr info tab ~pat_state ht s

and case_inversion info tab ci u pms p indices brs env = match brs with
| [||] -> None (* empty type *)
| [| [||], v |] ->
  (* No binders / lets at all in the unique branch *)
  let open Declarations in
  if Array.is_empty indices then Some v
  else
    let u = usubst_instance env u in
    let pms = mk_clos_vect None env pms in
    let psubst = subs_consn pms 0 ci.ci_npar (subs_id 0) in

    let mib = Environ.lookup_mind (fst ci.ci_ind) (info_env info) in
    let mip = mib.mind_packets.(snd ci.ci_ind) in
    (* indtyping enforces 1 ctor with no letins in the context *)
    let _, indargs = mip.mind_nf_lc.(0) in
    let _, allargs = destApp indargs in
    let _, branch_indices = Array.chop ci.ci_npar allargs in
    let branch_indices = Array.map (fun c -> mk_clos None (psubst, u) c) branch_indices in
    let branch_subs = usubs_cons mk_irrelevant (usubs_consv branch_indices env) in
    let external_subs = usubs_cons mk_irrelevant (usubs_consv indices env) in
    let branch_type = mk_clos None branch_subs p in
    let external_type = mk_clos None external_subs p in

    let tab = if info.i_cache.i_mode == Conversion then tab
      else { tab = Table.create (); recorded_steps = tab.recorded_steps; last_time = tab.last_time }
    in
    let info = {info with i_cache = { info.i_cache with i_mode = Conversion}; i_flags=all} in
    if !conv info tab branch_type external_type
    then Some v else None
| _ -> assert false

and knred : 'a. ('a, 'a RedPattern.depth) reduction = {
  red_kni = kni;
  red_knit = knit;
  red_ret = knr_ret;
}

let kni info tab v stk = kni info tab ~pat_state:(RedPattern.Nil No) v stk
let knit info tab v stk = knit info tab ~pat_state:(RedPattern.Nil No) v stk
let kh info tab v stk = fapp_stack(kni info tab v stk)

(************************************************************************)

(* Computes the strong normal form of a term.
   1- Calls kni
   2- tries to rebuild the term. If a closure still has to be computed,
      calls itself recursively. *)

let is_val v = match fterm v with
| FAtom _ | FRel _   | FInd _ | FConstruct (_,[||]) | FInt _ | FFloat _ | FString _ -> true
| FFlex _ -> fmark v == Ntrl
| FConstruct _ | FApp _ | FProj _ | FFix _ | FCoFix _ | FCaseT _ | FCaseInvert _ | FLambda _
| FProd _ | FLetIn _ | FEvar _ | FArray _ | FLIFT _ | FCLOS _ -> false
| FIrrelevant | FLOCKED -> assert false

let rec kl info tab m =
  let share = info.i_cache.i_share in
  if is_val m then term_of_fconstr m
  else
    let (nm,s) = kni info tab m [] in
    let () = if share then ignore (fapp_stack (nm, s)) in (* to unlock Zupdates! *)
    zip_term info tab (norm_head info tab nm) s

and klt info tab e ctx t =
  (* A subterm without redex which the substitution does not touch is its
     own normal form when nothing can be unfolded. *)
  if info.i_cache.i_mode == Reduction
     && (Constr.is_closed_normal t
         || (Constr.no_redex t
             && (Constr.definitely_closedn 0 t || is_subs_id (fst e))
             && not (RedFlags.red_set info.i_flags RedFlags.fDELTA)
             && TransparentState.is_empty (RedFlags.red_transparent info.i_flags)))
  then subst_instance_constr (snd e) t
  else klt_kind info tab e ctx t

and klt_kind info tab e ctx t = match Constr.repr_node t with
| Rel { index = i; _ } ->
  begin match expand_rel i (fst e) with
  | Inl (n, Regular mt) -> kl info tab @@ lift_fconstr n mt
  | Inl (n, HigherOrder (nargs, term)) -> assert (Int.equal nargs 0); kl info tab @@ lift_fconstr n term
  | Inr (k, None) -> if Int.equal k i then t else mkRel k
  | Inr (k, Some p) -> kl info tab @@ lift_fconstr (k-p) (mkf None Red @@ FFlex(RelKey p))
  end
| App { head = hd; args; _ } ->
  let is_stuck = match Constr.repr_node hd with
  | Rel _ -> false (* For AppRel, in case of a higher-order substitution, knit correctly deals with it *)
  | Ind _ | Construct _ -> true
  | CoFix _ | Lambda _ | Fix _ | Prod _ | Evar _ | Case _
  | Cast _ | LetIn _ | Proj _ | Array _ | Meta _ | Sort _ | Int _
  | Float _ | String _ -> false
  | Const { constant = (cst, _); _ } ->
    let ts = RedFlags.red_transparent info.i_flags in
    not @@ TransparentState.is_transparent_constant ts cst
  | Var { id; _ } ->
    let ts = RedFlags.red_transparent info.i_flags in
    not @@ TransparentState.is_transparent_variable ts id
  | App _ -> assert false
  in
  if is_stuck then
    let args' = Array.Smart.map (fun c -> klt info tab e ctx c) args in
    let hd' = subst_instance_constr (snd e) hd in
    if hd' == hd && args' == args then t
    else mkApp (hd', args')
  else
    let share = info.i_cache.i_share in
    let (nm,s) = knit info tab e ctx t [] in
    let () = if share then ignore (fapp_stack (nm, s)) in (* to unlock Zupdates! *)
    zip_term info tab (norm_head info tab nm) s
| Lambda { binder = na; typ = u; body = c; _ } ->
  let na' = usubst_binder e na in
  let u' = klt info tab e ctx u in
  let c' = klt (push_relevance info na') tab (usubs_lift e) ctx c in
  if na' == na && u' == u && c' == c then t
  else mkLambda (na', u', c')
| Prod { binder = na; typ = u; body = v; _ } ->
  let na' = usubst_binder e na in
  let u' = klt info tab e ctx u in
  let v' = klt (push_relevance info na') tab (usubs_lift e) ctx v in
  if na' == na && u' == u && v' == v then t
  else mkProd (na', u', v')
| Cast { term = t; _ } -> klt info tab e ctx t
| Var _ | Const _ | CoFix _ | Fix _ | Evar _ | Case _ | LetIn _ | Proj _ | Array _ ->
  let share = info.i_cache.i_share in
  let (nm,s) = knit info tab e ctx t [] in
  let () = if share then ignore (fapp_stack (nm, s)) in (* to unlock Zupdates! *)
  zip_term info tab (norm_head info tab nm) s
| Meta _ | Sort _ | Ind _ | Construct _ | Int _ | Float _ | String _ ->
  subst_instance_constr (snd e) t

(* no redex: go up for atoms and already normalized terms, go down
   otherwise. *)
and norm_head info tab m =
  if is_val m then term_of_fconstr m else
    match fterm m with
      | FLambda(_n,tys,f,e) ->
        let fold (e, info, ctxt) (na, ty) =
          let na = usubst_binder e na in
          let ty = klt info tab e (fctx m) ty in
          let info = push_relevance info na in
          (usubs_lift e, info, (na, ty) :: ctxt)
        in
        let (e', info, rvtys) = List.fold_left fold (e,info,[]) tys in
        let bd = klt info tab e' (fctx m) f in
        List.fold_left (fun b (na,ty) -> mkLambda(na,ty,b)) bd rvtys
      | FLetIn(na,a,b,f,e) ->
          let na = usubst_binder e na in
          let c = klt (push_relevance info na) tab (usubs_lift e) (fctx m) f in
          mkLetIn(na, kl info tab a, kl info tab b, c)
      | FProd(na,dom,rng,e) ->
        let na = usubst_binder e na in
        let rng = klt (push_relevance info na) tab (usubs_lift e) (fctx m) rng in
          mkProd(na, kl info tab dom, rng)
      | FCoFix((n,(na,tys,bds)),e) ->
          let na = Array.Smart.map (usubst_binder e) na in
          let infobd = push_relevances info na in
          let ftys = Array.map (fun ty -> klt info tab e (fctx m) ty) tys in
          let fbds = Array.map (fun bd -> klt infobd tab (usubs_liftn (Array.length na) e) (fctx m) bd) bds in
          mkCoFix (n, (na, ftys, fbds))
      | FFix((n,(na,tys,bds)),e) ->
          let na = Array.Smart.map (usubst_binder e) na in
          let infobd = push_relevances info na in
          let ftys = Array.map (fun ty -> klt info tab e (fctx m) ty) tys in
          let fbds = Array.map (fun bd -> klt infobd tab (usubs_liftn (Array.length na) e) (fctx m) bd) bds in
          mkFix (n, (na, ftys, fbds))
      | FEvar(ev, args, env, repack) ->
          repack (ev, List.map (fun a -> klt info tab env (fctx m) a) args)
      | FProj (p,r,c) ->
        mkProj (p, r, kl info tab c)
      | FArray (u, a, ty, lft) ->
        let a, def = Parray.to_array a in
        let a = Array.map (fun a -> kl info tab (lift_fconstr lft a)) a in
        let def = kl info tab (lift_fconstr lft def) in
        let ty = kl info tab (lift_fconstr lft ty) in
        mkArray (u, a, def, ty)
      | FConstruct (c,args) -> mkApp (mkConstructU c, Array.map (kl info tab) args)
      | FLOCKED | FRel _ | FAtom _ | FFlex _ | FInd _
      | FApp _ | FCaseT _ | FCaseInvert _ | FLIFT _ | FCLOS _ | FInt _
      | FFloat _ | FString _ -> term_of_fconstr m
      | FIrrelevant -> assert false (* only introduced when converting *)

and zip_term info tab m stk = match stk with
| [] -> m
| Zapp args :: s ->
    zip_term info tab (mkApp(m, Array.map (kl info tab) args)) s
| ZcaseT(ci, u, pms, (p,r), br, e) :: s ->
  let ctx = cctx ci and ci = cval ci in
  let zip_ctx (nas, c) =
      let nas = Array.map (usubst_binder e) nas in
      let e = usubs_liftn (Array.length nas) e in
      (nas, klt info tab e ctx c)
    in
    let r = usubst_relevance e r in
    let u = usubst_instance e u in
    let t = mkCase(ci, u, Array.map (fun c -> klt info tab e ctx c) pms, (zip_ctx p, r),
      NoInvert, m, Array.map zip_ctx br) in
    zip_term info tab t s
| Zproj (p,r)::s ->
    let p = cval p in
    let t = mkProj (Projection.make p true, r, m) in
    zip_term info tab t s
| Zfix(fx,par)::s ->
    let h = mkApp(zip_term info tab (kl info tab fx) par,[|m|]) in
    zip_term info tab h s
| Zshift(n)::s ->
    zip_term info tab (lift n m) s
| Zupdate(_rf)::s ->
    zip_term info tab m s
| Zprimitive(_,c,rargs, kargs)::s ->
    let kargs = List.map (fun (_,a) -> kl info tab a) kargs in
    let args =
      List.fold_left (fun args a -> kl info tab a ::args) (m::kargs) rargs in
    let h = mkApp (mkConstU c, Array.of_list args) in
    zip_term info tab h s

(* Initialization and then normalization *)

(* weak reduction *)
let whd_val info tab v = term_of_fconstr (kh info tab v [])

(* strong reduction *)
let norm_val info tab v = kl info tab v
let norm_term info tab e t = klt info tab e None t

let whd_stack infos tab m stk = match fmark m with
| Ntrl ->
  (** No need to perform [kni] nor to unlock updates because
      every head subterm of [m] is [Ntrl] *)
  knh infos tab m stk
| Red | Cstr ->
  let k = kni infos tab m stk in
  let () =
    if infos.i_cache.i_share then
      (* to unlock Zupdates! *)
      let (m', stk') = k in
      if not (m == m' && stk == stk') then ignore (zip m' stk')
  in
  k

let create_infos i_mode ?univs ?evars i_flags i_env =
  let evars = Option.default (default_evar_handler i_env) evars in
  let i_univs = Option.default (Environ.universes i_env) univs in
  let i_share = (Environ.typing_flags i_env).Declarations.share_reduction in
  let i_cache = {i_env; i_sigma = evars; i_share; i_univs; i_mode} in
  {i_flags; i_relevances = Range.empty; i_cache}

let create_conv_infos = create_infos Conversion
let create_clos_infos = create_infos Reduction

let oracle_of_infos infos = Environ.oracle infos.i_cache.i_env

let infos_with_reds infos reds =
  { infos with i_flags = reds }

let unfold_ref_with_args infos tab m v =
  let fl = match[@warning "-4"] fterm m with
    | FFlex fl -> fl
    | _ -> assert false
  in
  match Table.lookup infos tab.tab fl with
  | Def (def, _) ->
    push_context tab fl (fctx m) def;
    Some (def, v)
  | Primitive op when check_native_args op v ->
    let c = match [@ocaml.warning "-4"] fl with ConstKey c -> c | _ -> assert false in
    let rargs, a, nargs, v = get_native_args1 op c v in
    Some (a, (Zupdate a::(Zprimitive(mkc (cons_context fl (fctx m)) op,c,rargs,nargs)::v)))
  | Symbol (u, b, r) ->
    RedPattern.match_symbol knred (infos_with_reds infos all) tab ~pat_state:(RedPattern.Nil Yes) fl (u, b, r) v
  | Undef _ | OpaqueDef _ | Primitive _ -> None

let get_ref_mask info tab fl = match Table.lookup info tab.tab fl with
| Def (_, mask) -> mask
| Primitive _ | Symbol _ | Undef _ | OpaqueDef _ -> [||]

let inject c = inject None c

let unfold_projection info p r = unfold_projection info None p r

let record_delta tab m = record_step tab Delta (fctx m)
