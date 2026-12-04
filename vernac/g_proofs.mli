(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

val thm_token : Decls.theorem_kind Procq.Entry.t

val hint : Vernacexpr.hints_expr Procq.Entry.t

(* Genargs below are only there to please rocq-lsp *)

val wit_debug : bool Genarg.vernac_genarg_type
val wit_eauto_search_strategy_name : Class_tactics.search_strategy Genarg.vernac_genarg_type
val wit_eauto_search_strategy : Class_tactics.search_strategy option Genarg.vernac_genarg_type
val wit_hints_path_entry : Libnames.qualid Hints.hints_path_gen Genarg.vernac_genarg_type
val wit_opthints : string list option Genarg.vernac_genarg_type
