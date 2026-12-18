(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Univ
open Sorts

type t =
  | QEq of Quality.t * Quality.t
  | QLeq of Quality.t * Quality.t
  | QElimTo of Quality.t * Quality.t
  | ULe of Sorts.t * Sorts.t
  | UEq of Sorts.t * Sorts.t
  | ULub of UnivConstraint.kind * Level.t * Level.t
  | UWeak of Level.t * Level.t

let is_trivial = function
  | QLeq (QConstant QProp, QConstant QType) -> true
  | QLeq (a, b) | QEq (a, b) -> Quality.equal a b
  | QElimTo (a, b) -> Inductive.raw_eliminates_to a b
  | ULe (u, v) | UEq (u, v) -> Sorts.equal u v
  | ULub ((Eq | Le), u, v) | UWeak (u, v) -> Level.equal u v
  | ULub (Lt, _, _) -> false

let force = function
  | QEq _ | QElimTo _ | QLeq _ | ULe _ | UEq _ | UWeak _ as cst -> cst
  | ULub (Eq, u, v) -> UEq (Sorts.sort_of_univ @@ Universe.make u, Sorts.sort_of_univ @@ Universe.make v)
  | ULub (Le, u, v) -> ULe (Sorts.sort_of_univ @@ Universe.make u, Sorts.sort_of_univ @@ Universe.make v)
  | ULub (Lt, u, v) -> ULe (Sorts.sort_of_univ @@ Universe.super (Universe.make u), Sorts.sort_of_univ @@ Universe.make v)

let check_eq_level g u v = UGraph.check_eq_level g u v

module Set = struct
  module S = Set.Make(
  struct
    type nonrec t = t

    let compare x y =
      let compare_qualities (a, b) (a', b') =
        let i = Quality.compare a a' in
        if i <> 0 then i
        else Quality.compare b b'
      in
      match x, y with
      | QEq (a, b), QEq (a', b')
      | QLeq (a, b), QLeq (a', b')
      | QElimTo (a, b), QElimTo (a', b') -> compare_qualities (a, b) (a', b')
      | ULe (u, v), ULe (u', v') ->
        let i = Sorts.compare u u' in
        if Int.equal i 0 then Sorts.compare v v'
        else i
      | UEq (u, v), UEq (u', v') ->
        let i = Sorts.compare u u' in
        if Int.equal i 0 then Sorts.compare v v'
        else if Sorts.equal u v' && Sorts.equal v u' then 0
        else i
      | ULub (c, u, v), ULub (c', u', v') ->
        let i = UnivConstraint.compare_kind c c' in
        if Int.equal i 0 then
          let i = Level.compare u u' in
          if Int.equal i 0 then Level.compare v v'
          else if c == Eq && Level.equal u v' && Level.equal v u' then 0
          else i
        else i
      | UWeak (u, v), UWeak (u', v') ->
        let i = Level.compare u u' in
        if Int.equal i 0 then Level.compare v v'
        else if Level.equal u v' && Level.equal v u' then 0
        else i
      | QEq _, _ -> -1
      | _, QEq _ -> 1
      | QLeq _, _ -> -1
      | _, QLeq _ -> 1
      | QElimTo _, _ -> -1
      | _, QElimTo _ -> 1
      | ULe _, _ -> -1
      | _, ULe _ -> 1
      | UEq _, _ -> -1
      | _, UEq _ -> 1
      | ULub _, _ -> -1
      | _, ULub _ -> 1
  end)

  include S

  let add cst s =
    if is_trivial cst then s
    else add cst s

  let pr_one = let open Pp in function
    | QEq (a, b) -> Quality.raw_pr a ++ str " = " ++ Quality.raw_pr b
    | QLeq (a, b) -> Quality.raw_pr a ++ str " <= " ++ Quality.raw_pr b
    | QElimTo (a, b) -> Quality.raw_pr a ++ str " -> " ++ Quality.raw_pr b
    | ULe (u, v) -> Sorts.debug_print u ++ str " <= " ++ Sorts.debug_print v
    | UEq (u, v) -> Sorts.debug_print u ++ str " = " ++ Sorts.debug_print v
    | ULub (Eq, u, v) -> Level.raw_pr u ++ str " /\\ " ++ Level.raw_pr v
    | ULub (Le, u, v) -> Level.raw_pr u ++ str " <=fo " ++ Level.raw_pr v
    | ULub (Lt, u, v) -> Level.raw_pr u ++ str " <fo " ++ Level.raw_pr v
    | UWeak (u, v) -> Level.raw_pr u ++ str " ~ " ++ Level.raw_pr v

  let pr c =
    let open Pp in
    fold (fun cst pp_std ->
        pp_std ++ pr_one cst ++ fnl ()) c (str "")

  let equal x y =
    x == y || equal x y

  let force s = map force s
end

type 'a constraint_function = 'a -> 'a -> Set.t -> Set.t

let enforce_eq_instances_univs strict x y c =
  let mkU u = Sorts.sort_of_univ @@ Universe.make u in
  let mk u v = if strict then ULub (Eq, u, v) else UEq (mkU u, mkU v) in
  if not (UVars.eq_sizes (UVars.Instance.length x) (UVars.Instance.length y)) then
    CErrors.anomaly Pp.(str "Invalid argument: enforce_eq_instances_univs called with" ++
                        str " instances of different lengths.");
  let xq, xu = UVars.Instance.to_array x and yq, yu = UVars.Instance.to_array y in
  let c = CArray.fold_left2
      (* TODO strict? *)
      (fun c x y -> if Sorts.Quality.equal x y then c else Set.add (QEq (x,y)) c)
      c xq yq
  in
  let c = CArray.fold_left2
      (fun c x y -> Set.add (mk x y) c)
      c xu yu
  in
  c

let enforce_eq_qualities qs qs' cstrs =
  CArray.fold_left2 (fun c a b ->
      if Sorts.Quality.equal a b then c else Set.add (QEq (a, b)) c)
    cstrs qs qs'

let compare_cumulative_instances ?(flex=false) cv_pb ~nargs variances u u' cstrs =
  let qs, us = UVars.Instance.to_array u
  and qs', us' = UVars.Instance.to_array u' in
  let cstrs = enforce_eq_qualities qs qs' cstrs in
  let mkU u = Sorts.sort_of_univ @@ Universe.make u in
  let mk c u v = if flex then ULub (c, u, v) else
    match c with
    | Eq -> UEq (mkU u, mkU v)
    | Le -> ULe (mkU u, mkU v)
    | Lt -> assert false
  in
  CArray.fold_left3
    (fun cstrs v u u' ->
       let open UVars.Variance in
       let v = UVars.VarianceOccurrence.variance_app nargs v in
       match v.cumul_variance with
       | Irrelevant -> Set.add (UWeak (u,u')) cstrs
       | Covariant ->
         (match cv_pb with
          | Conversion.CONV -> Set.add (mk Eq u u') cstrs
          | Conversion.CUMUL -> Set.add (mk Le u u') cstrs)
       | Contravariant ->
         (match cv_pb with
          | Conversion.CONV -> Set.add (mk Eq u u') cstrs
          | Conversion.CUMUL -> Set.add (mk Le u' u) cstrs)
       | Invariant -> Set.add (mk Eq u u') cstrs)
    cstrs (UVars.Variances.repr variances) us us'
