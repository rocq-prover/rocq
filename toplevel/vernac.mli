(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

type time_output

val make_time_output : Coqargs.time_config -> time_output

(** Parsing of vernacular. *)
module State : sig

  type t = {
    doc : Stm.doc;
    sid : Stateid.t;
    proof : Proof.t option;
    time : time_output option;
  }

end

(** [process_expr sid cmd] Executes vernac command [cmd]. Callers are
    expected to handle and print errors in form of exceptions, however
    care is taken so the state machine is left in a consistent
    state. *)
val process_expr : state:State.t -> Vernacexpr.vernac_control -> State.t

(** [load_vernac sid file] Loads [file] on top of [sid].
    Callers are expected to handle and print errors in form of exceptions.
    With [~command_relative_locations:true], the locations of each command
    are counted from the start of that command ({!Loc.set_command_origin});
    the location of an exception that escapes is given in the file. *)
val load_vernac : ?beautify:bool -> ?command_relative_locations:bool -> check:bool ->
  state:State.t -> ?source:Loc.source -> string -> State.t
