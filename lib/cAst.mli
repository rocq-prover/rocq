(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Paths of subterms *)
module Path : sig
  type t

  (** the path of the root *)
  val root : t

  (** [child p i] is the path of the immediate subterm [i] of the subterm
      at [p], in constant time and memory *)
  val child : t -> int -> t

  (** [ancestor p k] is the path of the subterm [k] levels above the one at
      [p], if there is one, in time [O(k)] *)
  val ancestor : t -> int -> t option

  (** The descent from a path to a path below it *)
  type offset

  (** [offset ~from p] is the descent from [from] to [p], if [p] is
      strictly below [from], in time [O(depth p - depth from)] when [from]
      is the path of an ancestor of [p] (as made by [child]), [O(depth p)]
      otherwise *)
  val offset : from:t -> t -> offset option

  (** [to_string o] is the indices of [o] separated by dots, the
      first one first, e.g. "2.1" *)
  val to_string : offset -> string
end

(** [child_path p i] is [Path.child] on the optional path of a node *)
val child_path : Path.t option -> int -> Path.t option

(** [ancestor_path p k] is [Path.ancestor] on the optional path of a node *)
val ancestor_path : Path.t option -> int -> Path.t option

(** ['a CAst.t] wraps a value of type ['a] with (optional) source location information.
    It is notably used to add location information to AST nodes. *)
type 'a t = private {
  v   : 'a;
  loc : Loc.t option;
  path : Path.t option;
  (** The path of the subterm of the term being printed this node comes
      from, if any ([None] otherwise). It is set by
      detyping and kept by externalisation, so that the printer can tag the
      printed node with it. *)
}

val make : ?loc:Loc.t -> ?path:Path.t -> 'a -> 'a t

(** [with_path p n] is [n] with the path [p] *)
val with_path : Path.t option -> 'a t -> 'a t

val map : ('a -> 'b) -> 'a t -> 'b t
val map_with_loc : (?loc:Loc.t -> 'a -> 'b) -> 'a t -> 'b t
val map_from_loc : (?loc:Loc.t -> 'a -> 'b) -> 'a Loc.located -> 'b t

val with_val : ('a -> 'b) -> 'a t -> 'b
val with_loc_val : (?loc:Loc.t -> 'a -> 'b) -> 'a t -> 'b

val eq : ('a -> 'a -> bool) -> 'a t -> 'a t -> bool

module Smart : sig
  val map : ('a -> 'a) -> 'a t -> 'a t
end
