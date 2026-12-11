(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** This files implements typeclasses eauto *)

open Names
open EConstr
open Hints

val typeclasses_db : hint_db_name

val check_typeclasses_db : ?loc:Loc.t -> unit -> unit

val typeclass_instances : unit -> GlobRef.Set.t
(** The set of instances registered in the typeclasses hint database. *)

val set_typeclasses_debug : bool -> unit

val set_typeclasses_depth : int option -> unit

type search_strategy = Dfs | Bfs

val set_typeclasses_strategy : search_strategy -> unit

val typeclasses_eauto :
  ?only_classes:bool
  (** Should non-class goals be shelved and resolved at the end. Default: false *)
  -> ?best_effort:bool
  (** Default: false. Allow some unresolved goals to remain in the result. We explore the
    whole search space to find a complete solution but if that fails,
    we return the first solution (if any) with only two kind of constraints:
    - Stuck constraints which do not validate the modes declared
      for their heads in the database are shelved.
    - Constraints which validate a mode declaration for their class but have no solution
      are left as subgoals.
      This is useful to debug eauto calls and in typeclass resolution to give more informative
      error messages. *)
  -> ?st:TransparentState.t
  (** Default: full. The transparent_state used when working with local hypotheses  *)
  -> ?strategy:search_strategy
  (** Default: governed by a global flag, which itself defaults to depth-first search.
    Is a traversing-strategy specified? *)
  -> depth:(Int.t option)
  (** Bounded or unbounded search *)
  -> Hints.hint_db_name list
  (** The list of hint databases to use *)
  -> unit Proofview.tactic

val head_of_constr : Id.t -> constr -> unit Proofview.tactic

val not_evar : constr -> unit Proofview.tactic

val is_ground : constr -> unit Proofview.tactic

val autoapply : constr -> hint_db_name -> unit Proofview.tactic

val resolve_one_typeclass : ?db:hint_db -> Environ.env -> Evd.evar_map -> types -> Evd.evar_map * constr
(** Tries to find a solution for the given type. Raises Not_found it it fails. *)

val resolve_tc : constr -> unit Proofview.tactic

type solver = { solver :
  ?db:hint_db ->
  Environ.env ->
  Evd.evar_map ->
  depth:int option ->
  unique:bool ->
  best_effort:bool ->
  goals:Evar.t list ->
  (bool * Evd.evar_map)
}


type condition = (Environ.env -> Evd.evar_map -> Evar.Set.t -> bool)


(**
  A tc_solver is made of a solver and a condition telling when the
  the solver should be executed instead of Rocq's one
*)
type tc_solver = solver * condition

val register_solver : name:CString.Map.key -> ?override:bool -> tc_solver -> unit
val activate_solver : name:CString.Map.key -> unit
val deactivate_solver : name:CString.Map.key -> unit

module Search : sig
  val eauto_tac :
    Hints.Modes.t * TransparentState.t
    (** The transparent_state and modes used when working with local hypotheses  *)
    -> ?unique:bool
    (** Should we force a unique solution *)
    -> only_classes:bool
    (** Should non-class goals be shelved and resolved at the end *)
    -> best_effort:bool
    (** If true, when considering a proof search problem where some
        constraints obey mode declarations, we allow in some situations
        to perform proof search on the rest of the goals and report these
        remaining goals (if they remain unsolved) at the end.
        The remaining goals are constraints that either do not match the mode declared
        for their head (i.e. a class), so we cannot even try to solve them,
        or that match it but have no solution (for a single run of the resolution).
        This is an approximation: there might in general be other runs
        of resolution that fail too and generate different instantiations of these goals.
        However it is still sound: providing instances for the reported constraints
        would provide a solution to the whole proof search problem. *)
    -> ?strategy:search_strategy
    (** Is a traversing-strategy specified? *)
    -> depth:Int.t option
    (** Bounded or unbounded search *)
    -> dep:bool
    (** Should the tactic be made backtracking on the initial goals,
        whatever their internal dependencies are. *)
    -> Hints.hint_db list
    (** The list of hint databases to use *)
    -> unit Proofview.tactic
    (** Note: there might be stuck goals due to mode declarations
      remaining even in case of success of the tactic. *)
end
