(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** This file defines universe unification states which are part of evarmaps.
    Most of the API below is reexported in {!Evd}. Consider using higher-level
    primitives when needed. *)

open Names
open Univ
open Sorts

type universes_entry =
| Monomorphic_entry of Univ.ContextSet.t * UVars.universe_level_subst
  (** The context only mentions global levels, the substitution maps the
      unification levels it replaces to them. *)
| Polymorphic_entry of UVars.UContext.t * Entries.variance_entry

exception UniversesDiffer

type t
(** Type of universe unification states. They allow the incremental building of
    universe constraints during an interactive proof. *)

(** {5 Constructors} *)

(** Different ways to create a new universe state *)

val empty : t

val from_env : Environ.env -> t
(** Main entry point at the beginning of a declaration. *)

val from_auctx : ?of_template:bool -> Environ.env -> UVars.AbstractContext.t -> t
(** Main entry point when the universe declaration has already been computed,
    e.g. for printing. *)

val of_names : (UnivNames.universe_binders * UnivNames.rev_binders) -> t
[@@deprecated "(9.3) Use [UState.from_uctx]"]
(** Main entry point when only names matter, e.g. for printing. *)

(** Misc *)

val is_empty : t -> bool

val merge : into:t -> t -> t
(** [merge ~into uctx] adds the universes, sort variables and constraints of [uctx] to
    [into], keeping the namespace of the fresh universes of [into].
    Dangerous API: avoid it when possible. The unification levels and sort variables
    of a state are only meaningful in the lineage of this state: the states of two
    branches forked from a common state can both generate the same fresh levels or
    variables (e.g. ℓ5) for unrelated universes, which [merge] then identifies. In
    general, the fresh levels and variables of the two states must be disjoint, e.g.
    because [uctx] is generated in a worker (see {!UnivGen.Supply}) or in a namespace
    of its own (see {!set_supply_namespace}). When [uctx] extends [into], use it
    instead. *)

val union : t -> t -> t
[@@deprecated "(9.4) Use [UState.merge ~into]"]

(** {5 Projections and other destructors} *)

val universe_context_set : t -> Univ.ContextSet.t

val sort_context_set : t -> UnivGen.sort_context_set
(** The local context of the state, i.e. a set of bound variables together
    with their associated constraints. *)

type universe_opt_subst = UnivFlex.t
(* Reexport because UnivSubst is private *)

val subst : t -> UnivFlex.t
(** The local universes that are unification variables *)

val nf_universes : t -> Constr.t -> Constr.t
(** Apply the local substitution [subst] *)

val ugraph : t -> UGraph.t
(** The current graph extended with the local constraints *)

val elim_graph : t -> QGraph.t
(** The elimination graph for above prop variables *)

val is_above_prop : t -> Sorts.QVar.t -> bool

val is_algebraic : Level.t -> t -> bool
(** Can this universe be instantiated with an algebraic
    universe (ie it appears in inferred types only). *)

val constraints : t -> PConstraints.t
(** Shorthand for {!context_set} composed with {!ContextSet.constraints}. *)

val context : t -> UVars.UContext.t
(** Shorthand for {!context_set} with {!Context_set.to_context}. *)

type named_universes_entry = universes_entry * UnivNames.universe_binders

val univ_entry : poly:PolyFlags.t -> ?variances:Entries.variance_declaration_entry -> t -> named_universes_entry
(** Pick from {!context} or {!context_set} based on [poly]. Variances can only be given
    in the [poly = true] case. A monomorphic
    entry replaces the unification levels by global levels: the ones defined
    to global levels, e.g. by a previous declaration (see
    {!demote_global_univ_entry}), are replaced by them and not declared
    again, the others by fresh global levels. *)

val monomorphic_entry : Univ.ContextSet.t ->
  UnivNames.universe_binders -> named_universes_entry
(** Replace the unification levels of the context by fresh global levels,
    see {!UnivGen.globalize_context_set}. *)

val entry_subst : named_universes_entry -> UVars.universe_level_subst
(** The substitution of a monomorphic entry, empty for a polymorphic one. *)

val universe_binders : t -> UnivNames.universe_binders
(** Return local names of universes. *)

val compute_instance_binders : t -> UVars.Instance.t -> UVars.bound_names

val nf_qvar : t -> QVar.t -> Quality.t
(** Returns the normal form of the sort variable. *)

val nf_quality : t -> Quality.t -> Quality.t

val nf_instance : t -> UVars.Instance.t -> UVars.Instance.t

val nf_level : t -> Level.t -> Level.t
(** Must not be allowed to be algebraic *)

val nf_universe : t -> Universe.t -> Universe.t

val nf_sort : t -> Sorts.t -> Sorts.t
(** Returns the normal form of the sort. *)

val nf_relevance : t -> relevance -> relevance
(** Returns the normal form of the relevance. *)

(** {5 UnivConstraints handling} *)

type constraint_source =
| Internal
| Rigid
| Static
(** On an [Internal] enforcement, checks whether a path is created
    between two ground/global sorts.
    The [Rigid] [constraint_source] should be used for constraints entered by
    the user. It allows to create paths between ground/global sorts, but
    disables path creation between two ground sorts.
    No additional check is performed on a [Static] constraint. *)

val add_univ_constraints : t -> Univ.UnivConstraints.t -> t
(**
  @raise UniversesDiffer when universes differ
*)

val add_poly_constraints : ?src:constraint_source -> t -> PConstraints.t -> t

val add_constraints : ?src:constraint_source -> t -> UnivProblem.Set.t -> t
(**
  @raise UniversesDiffer when universes differ
*)

type above_prop = AboveProp | BelowType

val set_above_prop : QVar.t -> above_prop -> t -> t

val check_elim_constraints : t -> ElimConstraints.t -> bool

val check_constraints : t -> UnivProblem.Set.t -> bool

val check_eq_quality : t -> Sorts.Quality.t -> Sorts.Quality.t -> bool

(** {5 Names} *)

val quality_of_name : t -> Id.t -> Sorts.QVar.t

val universe_of_name : t -> Id.t -> Univ.Level.t
(** Retrieve the universe associated to the name. *)


val name_level : Univ.Level.t -> Id.t -> t -> t
(** Gives a name to the level (making it a binder).
    Asserts the name is not already used by a level *)

(** {5 Unification} *)

(** [restrict_universe_context (univs,csts) keep] restricts [univs] to
   the universes in [keep]. The constraints [csts] are adjusted so
   that transitive constraints between remaining universes (those in
   [keep] and those not in [univs]) are preserved. *)
val restrict_universe_context : Univ.ContextSet.t -> Level.Set.t -> Univ.ContextSet.t

(** [restrict uctx ctx] restricts the local universes of [uctx] to
   [ctx] extended by local named universes and side effect universes
   (from [demote_seff_univs]). Transitive constraints between retained
   universes are preserved. *)
val restrict : t -> Univ.Level.Set.t -> t


(** [restrict_even_binders uctx ctx] restricts the local universes of [uctx] to
   [ctx] extended by side effect universes
   (from [demote_seff_univs]). Transitive constraints between retained
   universes are preserved. *)
val restrict_even_binders : t -> Univ.Level.Set.t -> t

type rigid =
  | UnivRigid
  | UnivFlexible of bool (** Is substitution by an algebraic ok? *)

val univ_rigid : rigid
val univ_flexible : rigid
val univ_flexible_alg : rigid

val merge_sort_context_set : ?loc:Loc.t -> ?sort_rigid:bool -> ?src:constraint_source ->
    sideff:bool -> rigid -> t -> UnivGen.sort_context_set -> t
val merge_universe_context_set : ?loc:Loc.t -> sideff:bool -> rigid -> t -> Univ.ContextSet.t -> t

val demote_global_univs : Univ.ContextSet.t -> t -> t
(** After declaring global universes, call this if you want to keep using the UState.

    Removes from the uctx_local part of the UState the universes
    that are present in the input constraint set (supposedly the global ones),
    and adds any new universes and constraints to the UGraph part of the UState.
*)

val demote_global_univ_entry : universes_entry -> t -> t
(** After declaring a global, call this with its universe entry
    if you want to keep using the ustate instead of restarting it
    with [from_env (Global.env())] or using the slow
    [update_sigma_univs _ (Environ.universes (Global/env()))].

    - In the monomorphic case, the global levels of the context are demoted
      (see [demote_global_univs]), and the local unification levels replaced
      by global levels become flexible levels defined to them: further
      entries reuse these global levels (see {!univ_entry}).
    - In the polymorphic case, do nothing.
*)

val emit_side_effects : Safe_typing.private_constants -> t -> t
(** Calls [demote_global_univs] for the private constant universes. *)

val new_quality_variable : ?loc:Loc.t -> ?sort_rigid:bool -> ?name:Id.t ->
  t -> t * QVar.t
(** Declare a new local sort. *)

val new_univ_level_variable : ?loc:Loc.t -> rigid -> Id.t option -> t -> t * Univ.Level.t
(** Declare a new local universe; use rigid if a global or bound
    universe; use flexible for a universe existential variable; use
    univ_flexible_alg for a universe existential variable allowed to
    be instantiated with an algebraic universe *)

val add_forgotten_univ : t -> Univ.Level.t -> t
(** Don't use this, it only exists for funind *)

val globalize_levels : Univ.Level.Set.t -> t -> t * UVars.universe_level_subst
(** [globalize_levels ls uctx] replaces the undefined local unification levels of
    [ls] by fresh global levels, which become local rigid levels of [uctx]: the
    unification levels become flexible levels defined to them, as after a
    declaration (see {!demote_global_univ_entry}). Returns the substitution of the
    replaced levels. This is for clients that need names for the levels of a term
    that stay meaningful outside of the lineage of [uctx], e.g. printed names. *)

val with_supply : t -> (UnivGen.Supply.t -> UnivGen.Supply.t * 'a) -> t * 'a
(** Generate unification levels or sort variables using the supply of the
    state, so that they do not clash with the ones it already contains. *)

val supply_namespace : t -> string

val set_supply_namespace : string -> t -> t
(** The namespace of the fresh levels and sort variables of the state, see
    {!UnivGen.Supply.set_namespace}. *)

val with_fresh_context : rigid -> t ->
  (UnivGen.Supply.t -> UnivGen.Supply.t * 'a UnivGen.in_sort_context_set) -> t * 'a
(** Generate an object with the supply of the state, and add its context to the state. *)

val fresh_instance : rigid -> t -> UVars.AbstractContext.t -> t * UVars.Instance.t
(** A fresh instance of the abstract context, whose variables and constraints are
    added to the state. *)

val make_nonalgebraic_variable : t -> Univ.Level.t -> t
(** cf UnivFlex *)

val make_flexible_nonalgebraic : t -> t
(** cf UnivFlex *)

val normalize_variables : t -> t

val constrain_variables : Univ.Level.Set.t -> t -> t

val fix_undefined_variables : t -> t
(** cf UnivFlex *)

(** Universe minimization *)
val minimize : t -> t

(** Variances *)

val get_variances : t -> InferCumulativity.variances option
(** The registered variances, merged on the levels defined since their registration *)

val set_variances : t -> InferCumulativity.variances -> t

val collapse_sort_variables : ?except:QVar.Set.t -> only_above_prop:bool -> t -> t

type ('a, 'b, 'c, 'd, 'e) gen_universe_decl = {
  univdecl_qualities : 'a;
  univdecl_extensible_qualities : bool;
  univdecl_elim_constraints : 'b;
  univdecl_instance : 'c; (* Declared universes *)
  univdecl_extensible_instance : bool; (* Can new universes be added *)
  univdecl_variances : 'd; (* Universe variance information *)
  univdecl_univ_constraints : 'e; (* Declared univ constraints *)
  univdecl_extensible_constraints : bool; (* Can new constraints (elim or univ) be added *) }

type pre_variances = UVars.Variance.t option list option

type universe_decl =
  (QVar.t list, Sorts.ElimConstraints.t, Level.t list, pre_variances, Univ.UnivConstraints.t) gen_universe_decl

val default_univ_decl : universe_decl

(** [check_poly_decl ctx decl]

   If non extensible in [decl], check that the local universes (resp.
   universe constraints) in [ctx] are implied by [decl].

   Return a [universes_entry] containing the local
   universes of [ctx] and their constraints.

   When polymorphic, the universes corresponding to
   [decl.univdecl_instance] come first in the order defined by that
   list. *)
val check_univ_decl : poly:PolyFlags.t -> kind:PolyFlags.construction_kind ->
  t -> universe_decl -> named_universes_entry
val check_univ_decl_rev : t -> universe_decl -> t * UVars.UContext.t
val check_uctx_impl : fail:(Pp.t -> unit) -> t -> t -> unit

val check_mono_univ_decl : t -> universe_decl -> Univ.ContextSet.t

val check_template_univ_decl : t -> template_qvars:QVar.Set.t -> universe_decl -> Univ.ContextSet.t

val check_mono_sort_constraints : t -> Univ.ContextSet.t

(** {5 TODO: Document me} *)

val update_sigma_univs : t -> UGraph.t -> t

(** {5 Pretty-printing} *)

val pr_uctx_level : t -> Univ.Level.t -> Pp.t
val pr_uctx_qglobal : t -> Sorts.QGlobal.t -> Pp.t
val pr_uctx_qvar : t -> Sorts.QVar.t -> Pp.t
val qualid_of_level : t -> Univ.Level.t -> Libnames.qualid option

val quality_printer : t -> Sorts.Quality.printer
val sort_printer : t -> Sorts.printer

(** Only looks in the local names, not in the nametab. *)
val id_of_level : t -> Univ.Level.t -> Id.t option

val loc_of_level : t -> Univ.Level.t -> Loc.t option
(** Where the universe was introduced, when known. *)

val id_of_qvar : t -> Sorts.QVar.t -> Id.t option

val is_rigid_qvar : t -> Sorts.QVar.t -> bool

val pr_weak : (Univ.Level.t -> Pp.t) -> t -> Pp.t

val pr : t -> Pp.t

val pr_sort_opt_subst : t -> Pp.t

module Internal :
sig

val reboot : subst:UVars.universe_level_subst -> Environ.env -> t -> t
(** Madness-inducing hack dedicated to the handling of universes of Program.
    DO NOT USE OUTSIDE OF DEDICATED AREA. *)

end

val add_template_default_univs : Environ.env -> MutInd.t -> unit
