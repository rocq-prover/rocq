(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

val vernac_arguments
  : section_local:bool
  -> Libnames.qualid Constrexpr.or_by_notation
  -> Vernacexpr.vernac_argument_status list
  -> (Names.Name.t * Glob_term.binding_kind) list list
  -> Vernacexpr.arguments_modifier list
  -> unit

val set_bidirectionality_hint
  : section_local:bool -> Names.GlobRef.t -> int option -> unit
(** [set_bidirectionality_hint ~section_local gr (Some n)] declares a
    bidirectionality hint for [gr] after its [n] first arguments, as in
    [Arguments gr a1 .. an & ...]. [None] removes the hint.
    See {!Pretyping.add_bidirectionality_hint}. *)

val set_typeclass_trigger
  : ?after_bidi:bool -> section_local:bool -> Names.GlobRef.t -> int -> unit
(** [set_typeclass_trigger ?after_bidi ~section_local gr n] declares a typeclass
    trigger for [gr] after its [n] first arguments, as in
    [Arguments gr a1 .. an ? ...]. [n = 0] removes the trigger.
    [after_bidi] (default [false]) distinguishes [& ?] from [? &].
    See {!Pretyping.add_typeclass_trigger}. *)
