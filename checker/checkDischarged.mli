(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

val check : Environ.env -> Names.Constant.t -> Mod_subst.substitution list
  -> Cooking.cooking_info list -> Constr.constr -> Constr.types
  -> stock:(Environ.env -> Constr.constr -> Constr.types -> unit) -> unit
(** [check env kn sub ci body ty ~stock]: [env] is the environment of the
    opaque constant [kn] (after [push_subgraph]), [body] its cooked body
    (after [subst_mps_list sub]), [ty] its statement ([const_type]), [sub]
    and [ci] its module substitutions and cooking information
    ([Opaqueproof.repr]). [stock env body ty] is the stock check. Accepts
    when [stock] accepts the body and the statement with some section
    variables named and some applications of section constants bound once
    each, by constants, in the environment (checkDischarged.ml says which,
    and why the verdict stays [stock]'s). Otherwise runs [stock env body ty]
    once, whose verdict and error stand; without [share_reduction], with
    the VM, native conversion, an unfolding heuristic or rewrite rules on,
    for a body with no block, with [sub] not empty, for an [env] with named
    variables, without 16 bytes of /dev/urandom for the module path of
    those constants, or with a debug component on that this check does not
    vouch for, runs only that.

    Before the rewritten check runs, the leaf gate, a rule of this check on
    which bodies it takes, falls back unless each name that the scanned
    terms hold has one identity across them, as checkDischarged.ml's
    [same_name] compares names, and no constant of those terms names the
    module path of the keys' constants. The scanned terms are the cooked
    body (its block included), the statement, and the declarations of the
    inductives that their matches read. This keeps the pieces that the
    rewritten check types apart in agreement with the whole cooked body
    that [stock] types; checkDischarged.ml says how. A body or a statement
    that holds a native cast falls back too: the stock check closes the two
    types of a native cast over the whole rel context, the block included,
    where the rewritten check need not.

    The rewritten check is accepted only when it accepted and wrote
    nothing: anything it writes abandons it and is dropped, and [stock]
    then runs on the cooked body and writes its own. So what rocqchk prints
    while it checks a file is what rocqchk without this check prints, but
    for the debug output of "discharged" below. The one exception that
    holding its output back could leave does not arise here: where the
    bytecode compiler refuses a global for size, it prints, and a check
    that compiled that global first and cached its slot would hold that
    line back where nothing prints it again; but this check runs only with
    the VM off, and rocqchk compiles a global's bytecode with its library
    or module, before it checks any body of it. checkDischarged.ml says
    why, and which debug components the check vouches for.

    An interrupt, a timeout or memory exhausted ends it as it ends
    [stock]; any other exception of this check runs [stock]. With the debug
    flag "discharged" on, prints which check decided the body. *)
