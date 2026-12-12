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
open Mod_declarations
open Environ

val check_subtypes : ('a, Conversion.graph_inconsistency) Conversion.universe_state -> env -> ModPath.t -> ModPath.t -> module_type_body -> 'a

(** Check that a declaration with [const_aliasing] / [mind_aliasing] set is a
    valid alias. The target must already be present in the environment and
    canonical (not itself an alias).
    An alias must keep its target's label (the invariant of [Mod_subst]).
    A constant alias must be a definition: every alias that coqc records is
    on a field whose body is [Def]. *)
val check_constant_alias : env -> KerName.t -> Declarations.constant_body -> unit

(** The same check for an inductive. With [allow_closed_private] (default
    [false]), an inductive alias marked unlocked private ([Some false]) is
    accepted for a canonical inductive marked locked private ([Some true]);
    only use it for module aliases. *)
val check_inductive_alias : ?allow_closed_private:bool -> env -> KerName.t -> Declarations.mutual_inductive_body -> unit

val check_polymorphic_universes :
  Environ.env ->
  UVars.AbstractContext.t -> UVars.AbstractContext.t ->
  bool
