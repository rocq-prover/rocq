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
open Tac2expr

module TVar : sig
  type t

  val equal : t -> t -> bool

  module Map : CSig.MapS with type key = t
end

type t

(** default strict:true, accumulate_errors:false *)
val empty_env : ?strict:bool -> ?accumulate_errors:bool -> UnivNames.universe_binders -> unit -> t

(** In accumulate mode, add the error to the list in the env. Otherwise raise UserError. *)
val add_error : ?loc:Loc.t -> t -> Pp.t -> unit

(** Get accumulated errors. Assertion failure if not in accumulate mode. *)
val get_errors : t -> Pp.t Loc.located list

val scopes : t -> Tac2syn.Tac2Scope.t list

val set_rec : (KerName.t * int) Id.Map.t -> t -> t

val reject_unbound_tvar : t -> t

val env_univs : t -> UnivNames.universe_binders

val env_strict : t -> bool

val env_name : t -> TVar.t -> string

val fresh_id : t -> TVar.t

val get_alias : lident -> t -> TVar.t

val find_rec_var : Id.t -> t -> (KerName.t * int) option

type mix_var =
| GVar of TVar.t
| LVar of int

type mix_type_scheme = int * mix_var glb_typexpr

val mem_var : Id.t -> t -> bool

val find_var : Id.t -> t -> mix_type_scheme

val is_used_var : Id.t -> t -> bool

val bound_vars : t -> Id.Set.t

val get_variable0 : (Id.t -> bool) -> tacref or_relid -> tacref Locus.or_var

val get_variable : t -> tacref or_relid -> tacref Locus.or_var

(** View function, allows to ensure head normal forms *)
val kind : t -> TVar.t glb_typexpr -> TVar.t glb_typexpr

val pr_glbtype : t -> TVar.t glb_typexpr -> Pp.t

val eq_or_tuple : ('a -> 'b -> bool) -> 'a or_tuple -> 'b or_tuple -> bool

exception CannotUnify of TVar.t glb_typexpr * TVar.t glb_typexpr

(** unify0 raises CannotUnify, unify raises usererror *)
val unify0 : t -> TVar.t glb_typexpr -> TVar.t glb_typexpr -> unit

val unify : ?loc:Loc.t -> t -> TVar.t glb_typexpr -> TVar.t glb_typexpr -> unit

val unify_arrow : ?loc:Loc.t -> t
  -> TVar.t glb_typexpr
  -> (Loc.t option * TVar.t glb_typexpr) list
  -> TVar.t glb_typexpr

val abstract_var : t -> TVar.t glb_typexpr -> mix_type_scheme

val monomorphic : TVar.t glb_typexpr -> mix_type_scheme

val polymorphic : type_scheme -> mix_type_scheme

(** {5 Bound variables}

    The interpreter keeps the values of the bound variables in a stack. The
    typing environment tracks how many values are pushed on that stack and,
    where it is known, at which position each variable is, so that a variable
    can be compiled to its position ([GTacRel]) rather than looked up by name
    ([GTacVar]). A position is only meaningful relatively to the bindings made
    by the expression being internalized: anything that this module is not told
    about must be lower in the stack than all of them. *)

(** Bind a variable whose position in the runtime environment is unknown, and
    which is thus looked up by name. Only sound for variables that are bound
    at runtime before all those bound with [push_local], [push_ids] and
    [push_slot], i.e. for the free variables of the expression being
    internalized. *)
val push_name : Name.t -> mix_type_scheme -> t -> t

(** Bind a variable for which the interpreter pushes exactly one value, unless
    it is anonymous in which case it pushes none. *)
val push_local : Name.t -> mix_type_scheme -> t -> t

(** Bind variables for which the interpreter pushes one value each, in an
    order that is not known statically. They are looked up by name. *)
val push_ids : mix_type_scheme Id.Map.t -> t -> t

(** Account for a value that the interpreter pushes for a variable which is
    not in the typing environment. *)
val push_slot : t -> t

(** Forget the positions of all variables, which are then looked up by name.
    Needed when the expression to internalize is not evaluated in the very
    runtime environment that this typing environment describes. *)
val forget_positions : t -> t

(** Position of a variable from the top of the runtime environment, if known. *)
val find_rel : Id.t -> t -> int option

val subst_type : ('a -> 'b glb_typexpr) -> 'a glb_typexpr -> 'b glb_typexpr

val normalize : t ->
  int ref * int glb_typexpr TVar.Map.t ref ->
  TVar.t glb_typexpr ->
  int glb_typexpr
