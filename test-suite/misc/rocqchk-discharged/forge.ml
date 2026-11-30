(* Forge the .vo files of misc/rocqchk_discharged_forged_*.sh: each command
   writes DST.vo, the library SRC.vo with one part of its opaque lemma
   LEMMA changed into one that only a forged file holds. As
   misc/rocqchk-delta-alias/forge.ml, this uses only the OCaml standard
   library: a forger is an untrusted file producer, not another path
   through the kernel API. The layouts it relies on are those of
   checker/values.ml:

   - library segment: (compiled library, _, _); compiled library field 1,
     the root module; module_body field 1, its signature, NoFunctor (tag 0)
     [structure]; a structure, a list of (label, field); a constant field
     SFBconst (tag 0) [constant_body];
   - constant_body field 2: OpaqueDef (tag 2) [handle]; a handle (tag 0)
     [substitutions; cooking information list; library; index], the index
     of the proof in the opaques segment;
   - cooking information: [expand info; abstr info]; abstr info: [named
     context; universe context; instance]; a named declaration LocalAssum
     (tag 0) [[identifier; relevance]; type] or LocalDef (tag 1)
     [[identifier; relevance]; value; type];
   - opaques segment: an array of Some ((proof, universes), _) or None;
   - term: Rel (tag 0) [index], Var (1) [identifier], Sort (4) [sort],
     Cast (5) [term; kind; type], Prod (6) and Lambda (7) [name; type;
     body], LetIn (8) [name; value; type; body], App (9) [function;
     arguments], Const (10) [(constant, instance)], Ind (11), Construct
     (12); the sort Prop is the constant constructor 1 and the cast kind
     VMcast the constant constructor 0.

   Commands:
     ocaml forge.ml var SRC.vo DST.vo LEMMA FROM TO
       in LEMMA's stored proof, each variable FROM becomes the variable TO;
     ocaml forge.ml cast SRC.vo DST.vo LEMMA VAR
       in LEMMA's stored proof, the first VM cast (c <: t) becomes the
       stacked cast ((c <: Prop) <: t), with the section variable VAR of
       c and t written as the Rel of its binder in the cooked proof, so
       that cooking leaves the stack as it is. *)

(* {1 Segments, as in misc/rocqchk-delta-alias/forge.ml} *)

type segment = {
  name : string;
  pos : int64;
  len : int64;
  hash : string;
}

let input_int64 ch =
  let rec go i accu =
    if i = 0 then accu
    else
      go (i - 1)
        (Int64.logor (Int64.shift_left accu 8)
           (Int64.of_int (input_byte ch)))
  in
  go 8 0L

let output_int64 ch n =
  for shift = 7 downto 0 do
    output_byte ch
      (Int64.to_int (Int64.logand 255L (Int64.shift_right_logical n (8 * shift))))
  done

let read_segments ch =
  seek_in ch 8;
  let summary_pos = input_int64 ch in
  LargeFile.seek_in ch summary_pos;
  let n = input_binary_int ch in
  Array.init n (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let hash = really_input_string ch 16 in
      { name; pos; len; hash })

let read_vo file =
  let input = open_in_bin file in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment.name, really_input_string input (Int64.to_int segment.len))
      segments
  in
  close_in input;
  header, contents

let segment_value contents name =
  match Array.find_opt (fun (n, _) -> String.equal n name) contents with
  | Some (_, data) -> Obj.repr (Marshal.from_string data 0)
  | None -> failwith ("no segment " ^ name)

(* Write [dst]: the segments of [src], the one named [name] replaced by
   [edit] of its value, each with a fresh checksum. *)
let rewrite_vo src dst name edit =
  let header, contents = read_vo src in
  let edited = Marshal.to_string (Obj.obj (edit (segment_value contents name))) [] in
  let output = open_out_bin dst in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (n, data) ->
        let data = if String.equal n name then edited else data in
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name = n; pos; len = Int64.of_int (String.length data); hash })
      contents
  in
  let summary_pos = LargeFile.pos_out output in
  output_binary_int output (Array.length rewritten);
  Array.iter
    (fun segment ->
      output_binary_int output (String.length segment.name);
      output_string output segment.name;
      output_int64 output segment.pos;
      output_int64 output segment.len;
      output_string output segment.hash)
    rewritten;
  LargeFile.seek_out output 8L;
  output_int64 output summary_pos;
  close_out output

(* {1 Values} *)

let fail fmt = Printf.ksprintf failwith fmt
let field = Obj.field
let str (o : Obj.t) : string = Obj.obj o

let block tag fields =
  let b = Obj.new_block tag (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

(* [o] with field [i] set to [v], in a copy: a value that the file shares
   with another place is never changed in place. *)
let set o i v =
  let o = Obj.dup o in
  Obj.set_field o i v;
  o

(* [o] with field [i] replaced by [f] of it, copied only if it changes. *)
let upd o i f =
  let x = field o i in
  let y = f x in
  if y == x then o else set o i y

let expect what tag size o =
  if Obj.is_int o || Obj.tag o <> tag || Obj.size o <> size then
    fail "%s is not a block with tag %d and %d fields" what tag size

let rec list_of l = if Obj.is_int l then [] else field l 0 :: list_of (field l 1)

(* The constant_body of the constant [name] in the root structure of the
   library segment's value [disk]. *)
let lemma disk name =
  let sign = field (field (field disk 0) 1) 1 in
  expect "the library's signature" 0 1 sign;
  match List.find_opt (fun item -> String.equal (str (field item 0)) name) (list_of (field sign 0)) with
  | None -> fail "the library has no field %s" name
  | Some item ->
    let sfb = field item 1 in
    expect (name ^ "'s field") 0 1 sfb;
    field sfb 0

let handle name cb =
  let body = field cb 2 in
  expect (name ^ "'s body (OpaqueDef)") 2 1 body;
  let h = field body 0 in
  expect (name ^ "'s opaque handle") 0 4 h;
  h

let decl_id d = str (field (field d 0) 0)

(* {1 Terms} *)

let is_var id c = Obj.tag c = 1 && String.equal (str (field c 0)) id

let map_array f a =
  let res = ref a in
  for i = 0 to Obj.size a - 1 do
    let x = field a i in
    let y = f x in
    if y != x then begin
      if !res == a then res := Obj.dup a;
      Obj.set_field !res i y
    end
  done;
  !res

(* [map f k c]: [c], at binder depth [k], with each node [n] at depth [k']
   for which [f k' n] is [Some n'] replaced by [n'], copied where it
   changes. It enters the nodes that the proofs of the tests hold. *)
let rec map f k c =
  match f k c with
  | Some c' -> c'
  | None ->
    match Obj.tag c with
    | 0 | 1 | 4 | 10 | 11 | 12 -> c
    | 5 -> upd (upd c 0 (map f k)) 2 (map f k)
    | 6 | 7 -> upd (upd c 1 (map f k)) 2 (map f (k + 1))
    | 8 -> upd (upd (upd c 1 (map f k)) 2 (map f k)) 3 (map f (k + 1))
    | 9 -> upd (upd c 0 (map f k)) 1 (map_array (map f k))
    | t -> fail "the proof holds a node with tag %d, which this forger does not enter" t

(* {1 Commands} *)

(* Write [dst], [src] with [f] of the stored proof of [name]. *)
let proof ~src ~dst name f =
  let _, contents = read_vo src in
  let cb = lemma (segment_value contents "library") name in
  let h = handle name cb in
  let i : int = Obj.obj (field h 3) in
  rewrite_vo src dst "opaques" (fun table ->
      if i >= Obj.size table || Obj.is_int (field table i) then
        fail "the table of opaque proofs has no entry %d for %s" i name;
      let e = field table i in
      let table = Obj.dup table in
      Obj.set_field table i (upd e 0 (fun p -> upd p 0 (fun q -> upd q 0 (f h))));
      table)

let var ~src ~dst name from to_ =
  proof ~src ~dst name (fun _ c ->
      let count = ref 0 in
      let c = map (fun _ n ->
          if is_var from n then (incr count; Some (block 1 [| Obj.repr to_ |])) else None) 0 c
      in
      if !count = 0 then fail "the proof of %s holds no variable %s" name from;
      Printf.printf "forged: in the proof of %s, %d variables %s became %s\n" name !count from to_;
      c)

let cast ~src ~dst name var =
  proof ~src ~dst name (fun h c ->
      let decls = match list_of (field h 1) with
        | [info] -> list_of (field (field info 1) 0)
        | infos -> fail "%s has %d cookings, where this forger expects one" name (List.length infos)
      in
      (* the position of [var]'s binder in the block, from 1, the innermost *)
      let rec position i = function
        | [] -> fail "%s's cooking information declares no %s" name var
        | d :: decls -> if String.equal (decl_id d) var then i else position (i + 1) decls
      in
      let p = position 1 decls in
      let vm = Obj.repr 0 and prop = block 4 [| Obj.repr 1 |] in
      let found = ref false in
      let c = map (fun k n ->
          if !found || Obj.tag n <> 5 || field n 1 != vm then None
          else begin
            found := true;
            let rel k n = if is_var var n then Some (block 0 [| Obj.repr (k + p) |]) else None in
            let inner = map rel k (field n 0) and typ = map rel k (field n 2) in
            Printf.printf "forged: in the proof of %s, the VM cast at depth %d is stacked on a cast to Prop, %s is Rel %d+depth\n"
              name k var p;
            Some (block 5 [| block 5 [| inner; vm; prop |]; vm; typ |])
          end) 0 c
      in
      if not !found then fail "the proof of %s holds no VM cast" name;
      c)

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "var"; src; dst; name; from; to_ ] -> var ~src ~dst name from to_
  | [ "cast"; src; dst; name; v ] -> cast ~src ~dst name v
  | _ ->
    prerr_endline
      "usage: ocaml forge.ml var SRC.vo DST.vo LEMMA FROM TO\n\
      \       | cast SRC.vo DST.vo LEMMA VAR";
    exit 2
