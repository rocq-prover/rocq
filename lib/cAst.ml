(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

module Path = struct
  (* the indices reversed (the last one first), so that a path shares its
     tail with the path of its parent: one cons cell per node *)
  type t = int list
  let root = []
  let child p i = i :: p
  let rec ancestor p k =
    if k <= 0 then Some p else match p with [] -> None | _ :: p -> ancestor p (k - 1)

  (* the indices from [from] to the path, root first *)
  type offset = int list

  let offset_by_length ~from p =
    let rec split k down p =
      if k = 0 then down, p
      else match p with i :: p -> split (k - 1) (i :: down) p | [] -> assert false
    in
    let k = List.length p - List.length from in
    if k <= 0 then None
    else
      let down, rest = split k [] p in
      if CList.equal Int.equal rest from then Some down else None

  (* [from] is usually a shared tail of [p] (the path of an ancestor), found
     by walking up [p]; otherwise the lengths tell where it should be *)
  let offset ~from p =
    let rec walk down p =
      if p == from then (match down with [] -> None | _ -> Some down)
      else match p with i :: p -> walk (i :: down) p | [] -> raise Not_found
    in
    try walk [] p with Not_found -> offset_by_length ~from p

  let to_string o = String.concat "." (List.map string_of_int o)
end

let child_path p i = Option.map (fun p -> Path.child p i) p
let ancestor_path p k = Option.bind p (fun p -> Path.ancestor p k)

type 'a t = {
  v   : 'a;
  loc : Loc.t option;
  path : Path.t option;
}

let make ?loc ?path v = { v; loc; path }

let with_path path n = { n with path }

let map f n = { n with v = f n.v }
let map_with_loc f n = { n with v = f ?loc:n.loc n.v }
let map_from_loc f l =
  let loc, v = l in
  { v = f ?loc v ; loc; path = None }

let with_val f n = f n.v
let with_loc_val f n = f ?loc:n.loc n.v

let eq f x y = f x.v y.v

module Smart = struct
  let map f n =
    let v' = f n.v in
    if v' == n.v then n
    else {n with v=v'}
end
