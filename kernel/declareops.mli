(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Names
open Declarations
open Mod_subst
open UVars

(** Operations concerning types in [Declarations] :
    [constant_body], [mutual_inductive_body], [module_body] ... *)

val constant_of_decl : KerName.t -> constant_body -> Constant.t

val mind_of_decl : KerName.t -> mutual_inductive_body -> MutInd.t

val empty_universes : universes
val is_empty_universes : universes -> bool

val universes_context : universes -> AbstractContext.t

val universes_variances : universes -> UVars.variances option

val abstract_universes : Entries.universes_entry -> universes

(** {6 Constants} *)

val subst_const_body : substitution -> constant_body -> constant_body

(** Is there a actual body in const_body ? *)

val constant_has_body : ('a, 'b) pconstant_body -> bool

val constant_polymorphic_context : ('a, 'b) pconstant_body -> AbstractContext.t

(** Is the constant polymorpic, i.e. binds sorts or universes? *)
val constant_is_polymorphic : ('a, 'b) pconstant_body -> bool

(** Is the constant cumulative? *)
val constant_is_cumulative : ('a, 'b) pconstant_body -> bool

(** Return the universe context, in case the definition is polymorphic, otherwise
    the context is empty. *)

val is_opaque : ('a, 'b) pconstant_body -> bool

(** {6 Inductive types} *)

val eq_recarg : recarg -> recarg -> bool
val compare_recarg : recarg -> recarg -> int

val pr_recarg : recarg -> Pp.t
val pr_wf_paths : wf_paths -> Pp.t

val subst_recarg : substitution -> recarg -> recarg

val mk_norec : wf_paths
val mk_paths : recarg -> wf_paths list array -> wf_paths
val dest_recarg : wf_paths -> recarg
val dest_subterms : wf_paths -> wf_paths list array

val subst_mind_body : substitution -> mutual_inductive_body -> mutual_inductive_body

val subst_rewrite_rules : substitution -> rewrite_rules_body -> rewrite_rules_body

val mind_ntypes : mutual_inductive_body -> int

val inductive_universes : mutual_inductive_body -> universes

val inductive_polymorphic_context : mutual_inductive_body -> AbstractContext.t

val inductive_variances : mutual_inductive_body -> UVars.Variances.t option

val inductive_template : mutual_inductive_body -> template_universes option

(** Is the inductive polymorphic? *)
val inductive_is_polymorphic : mutual_inductive_body -> bool
(** Is the inductive template polymorphic? *)
val inductive_is_template : mutual_inductive_body -> bool
(** Is the inductive cumulative? *)
val inductive_is_cumulative : mutual_inductive_body -> bool

(** Anomaly when not a primitive record or invalid proj_arg *)
val inductive_make_projection : inductive -> mutual_inductive_body -> proj_arg:int ->
  Projection.Repr.t * Sorts.relevance

val inductive_make_projections : inductive -> mutual_inductive_body ->
  ((Projection.Repr.t * Sorts.relevance) array) option

val is_record_with_eta : mind_specif -> Instance.t -> bool

(** {6 Kernel flags} *)

(** A default, safe set of flags for kernel type-checking *)
val safe_flags : Conv_oracle.oracle -> typing_flags

(** {6 Hash-consing} *)

(** Here, strictly speaking, we don't perform true hash-consing
    of the structure, but simply hash-cons all inner constr
    and other known elements *)

val hcons_const_body : ?hbody:(Constr.t -> Constr.t) ->
  ('a, 'b) pconstant_body -> ('a, 'b) pconstant_body
val hcons_mind : mutual_inductive_body -> mutual_inductive_body
