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
open UVars

type mode = Check | Infer

(** [Infer <= Check] orderring *)
val mode_sup : mode -> mode -> mode

(** Not the same as Type_errors.BadVariance because we don't have the env where we raise. *)
exception BadVariance of Level.t * VariancePos.t * VariancePos.t

type infer_binders = (mode * (VariancePair.t option * int list))

type infer_variance_occurrence =
  { infer_binders : infer_binders;
    infer_topfix_binders : infer_binders;
    infer_term : mode * VariancePair.t option;
    infer_type : mode * VariancePair.t option;
    infer_under_impred_qvars : impred_qvars;
    infer_folded : Variance.t option;
    (** The supremum of the cumulativity variances of the universe in the types of the folded
        subterms where it occurs (instances of constants, inductives and constructors), which
        unification may copy into holes: an algebraic universe is only safe where they are
        covariant. Used by the minimization only, not stored. *)
    infer_folded_type : Variance.t option;
    (** The same, for the folded subterms of the type and the binders of the declaration only,
        which its uses copy into holes without unfolding it: [Set] is only safe where they are
        covariant. *)
  }

val default_occ : infer_variance_occurrence
val make_checked_occ : VariancePos.t -> infer_variance_occurrence

val sup_occs : infer_variance_occurrence -> infer_variance_occurrence -> infer_variance_occurrence

val occurrence_to_variance_pos : infer_variance_occurrence -> mode * VariancePos.t

type pre_variances = (Univ.Level.t * VarianceOccurrence.t option) array

type infer_variance_occurrences = infer_variance_occurrence array

val pr_variance_occurrence : infer_variance_occurrence -> Pp.t

val forget_infer_variance_occurrence : infer_variance_occurrence -> VarianceOccurrence.t

(* The position records the last position in the term where the variable was used relevantly. *)

type variances = infer_variance_occurrence Univ.Level.Map.t

val empty_variances : variances
val is_empty_variances : variances -> bool

val pr_variances : (Univ.Level.t -> Pp.t) -> variances -> Pp.t

val union_variances : variances -> variances -> variances

(* Compute the variance in the binders and term and separately, the variance in the type.
   The last variance represents the supremum of the variances associated to each occurrence
   of the level within the term, useful for determining if a level can be minimized without
  affecting the principal type of the subexpressions. *)
val term_type_variances : infer_variance_occurrence ->
    Variance.t option * Variance.t option * Variance.t option

(* The cumulativity variance in the type of the declaration, i.e. in its binders and its type:
   unlike the typing variances of [term_type_variances], which tell how the universe affects the
   sorts of these types, it tells how it affects the types themselves. E.g. [u] in a binder
   [H : P (A@{u})] for a variable [P] is relevant for cumulativity, but not for typing. *)
val declared_type_cumul_variance : infer_variance_occurrence -> Variance.t option

val of_variance_occurrences : infer_in_type:bool -> pre_variances -> variances

module Inf : sig
  type status

  val pr : (Level.t -> Pp.t) -> status -> Pp.t

  val get_infer_mode : status -> bool
  val set_infer_mode : bool -> status -> status

  val set_position : Position.t -> status -> status

  (** The inductives of the block being defined are the declarations of de Bruijn levels [lo]
      (included) to [hi] (excluded) of the environment of the terms being inferred,
      [(0, 0)] when they are not in scope *)
  val get_block : status -> int * int
  val set_block : int * int -> status -> status

  (** Make invariant the universes which the occurrences of the inductives of the block in
      CONV positions (e.g. nested in [list I]) compare co- or contravariantly *)
  val infer_nested : status -> status

  val start : ?volatile:TransparentState.t -> infer_in_type:bool -> pre_variances -> Position.t -> status
  val start_inference : ?volatile:TransparentState.t -> Level.Set.t -> Position.t -> status
  val start_variances : ?volatile:TransparentState.t -> variances -> Position.t -> status

  val inferred : status -> variances
  val finish : Environ.env -> status -> UVars.variances

  (** [add_irrelevant_type_occurrences ls s] records an irrelevant occurrence in the type for the
      universes of [ls] which do not occur in the type (nor its binders) according to [s]: e.g.
      the universes of [c] in [nodes c], which the inference reduces away. *)
  val add_irrelevant_type_occurrences : Level.Set.t -> status -> status
end

type cumul_pb =
  | Conv (* Invariance/equivariance *)
  | Cumul (* Covariance *)
  | InvCumul (* Contravariance *)

val infer_term
  : cumul_pb * cumul_pb
  -> Environ.env
  (** Environment containing the polymorphic universes *)
  -> evars:CClosure.evar_handler
  -> Inf.status
  -> Constr.t
  -> Inf.status

val infer_body
  : cumul_pb * cumul_pb
  -> Environ.env
  (** Environment containing the polymorphic universes *)
  -> evars:CClosure.evar_handler
  -> shift:int (* Shifting for binder indices in variances *)
  -> Inf.status
  -> Constr.t
  -> Inf.status

val whd_decompose_lambda : Environ.env -> ?evars:CClosure.evar_handler -> Constr.t ->
  Constr.rel_context * Constr.t
(** The binders of a body as [infer_body] finds them: up to beta, iota and zeta reduction, so that
    e.g. a fixpoint under let-ins is the toplevel fixpoint of the body *)

val infer_definition :
  Environ.env ->
  (** Environment containing the polymorphic universes *)
  ?evars : CClosure.evar_handler ->
  (** By default, CClosure.default_evar_handler *)
  ?infer_in_type : bool ->
  (** Infer the universes in the type *)
  in_ctx:Constr.named_context option ->
  (** The section context in which the definition is checked *)
  sec_univs:LevelInstance.t option ->
  (** The section universes in which the inductive declaration is checked *)
  typ:Constr.t ->
  ?body:Constr.t ->
  pre_variances ->
  UVars.Variances.t * UVars.Variances.t option

val infer_inductive
  : env : Environ.env
  (** Environment containing the polymorphic universes *)
  -> env_ar_par : Environ.env
  (** Environment containing the polymorphic universes and the inductives then the parameters. *)
  -> ?evars:CClosure.evar_handler
  (** By default, CClosure.default_evar_handler *)
  -> in_ctx:Constr.named_context
  (** The section context in which the inductive declaration is checked *)
  -> sec_univs:LevelInstance.t option
  (** The section universes in which the inductive declaration is checked *)
  -> params : Constr.rel_context
  -> arities : Constr.t list
  -> ctors : Constr.t list list
  -> pre_variances
  (** Universes whose cumulativity we want to infer or check. *)
  -> UVars.Variances.t * UVars.Variances.t option (* Variances for the inductive universe and optionally for the section universes *)
