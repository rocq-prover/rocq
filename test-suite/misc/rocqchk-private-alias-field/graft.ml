(* Copy the body of N.f from one compiled library into the other and drop its
   canonical-name alias, so that the alias N declares a field f that is not
   the field of the module it aliases. The field matches on the private
   inductive through N. Uses only the OCaml standard library. *)

let input_int64 ch =
  let buf = Bytes.create 8 in
  really_input ch buf 0 8;
  Bytes.get_int64_be buf 0

let output_int64 ch n =
  let buf = Bytes.create 8 in
  Bytes.set_int64_be buf 0 n;
  output_bytes ch buf

let read_library path =
  let ch = open_in_bin path in
  let header = really_input_string ch 8 in
  seek_in ch 8;
  LargeFile.seek_in ch (input_int64 ch);
  let segments = Array.init (input_binary_int ch) (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let _ = Digest.input ch in
      name, pos, len) in
  let contents = Array.map (fun (name, pos, len) ->
      LargeFile.seek_in ch pos;
      name, really_input_string ch (Int64.to_int len)) segments in
  close_in ch;
  header, contents

let library contents =
  match List.assoc_opt "library" (Array.to_list contents) with
  | Some data -> data
  | None -> failwith "missing library segment"

let field v i = Obj.field v i

(* module_body = { mod_expr; mod_type; mod_type_alg }, mod_type = NoFunctor struc *)
let structure mb =
  if Obj.is_int mb || Obj.tag mb <> 0 || Obj.size mb <> 3 then
    failwith "unexpected module_body representation";
  let signature = field mb 1 in
  if Obj.is_int signature || Obj.tag signature <> 0 || Obj.size signature <> 1 then
    failwith "unexpected functorized module";
  field signature 0

let is_entry name tag item =
  let label = field item 0 and sfb = field item 1 in
  not (Obj.is_int label) && Obj.tag label = Obj.string_tag
  && String.equal (Obj.obj label) name
  && not (Obj.is_int sfb) && Obj.tag sfb = tag

(* struct_field_body tags: SFBconst = 0, SFBmodule = 3. *)
let rec find name tag cell =
  if Obj.is_int cell then failwith ("missing " ^ name)
  else if is_entry name tag (field cell 0) then field (field (field cell 0) 1) 0
  else find name tag (field cell 1)

let rec replace name tag f cell =
  if Obj.is_int cell then failwith ("missing " ^ name);
  let cell' = Obj.dup cell in
  let item = field cell 0 in
  if is_entry name tag item then begin
    let sfb' = Obj.dup (field item 1) in
    Obj.set_field sfb' 0 (f (field sfb' 0));
    let item' = Obj.dup item in
    Obj.set_field item' 1 sfb';
    Obj.set_field cell' 0 item'
  end else Obj.set_field cell' 1 (replace name tag f (field cell 1));
  cell'

let replace_structure f mb =
  let signature' = Obj.dup (field mb 1) in
  Obj.set_field signature' 0 (f (field signature' 0));
  let mb' = Obj.dup mb in
  Obj.set_field mb' 1 signature';
  mb'

let () =
  if Array.length Sys.argv <> 4 then begin
    prerr_endline "usage: ocaml graft.ml <into.vo> <from.vo> <dst.vo>";
    exit 2
  end;
  let header, contents = read_library Sys.argv.(1) in
  let _, donor_contents = read_library Sys.argv.(2) in
  let disk = Obj.repr (Marshal.from_string (library contents) 0) in
  let donor = Obj.repr (Marshal.from_string (library donor_contents) 0) in
  let root mb = field (field mb 0) 1 in
  let donor_cb = find "f" 0 (structure (find "N" 3 (structure (root donor)))) in
  (* constant_body: const_aliasing at 2, const_body at 3, const_body_code at 6 *)
  if Obj.size donor_cb <> 11 then failwith "unexpected constant_body representation";
  let graft cb =
    let cb' = Obj.dup cb in
    Obj.set_field cb' 2 (Obj.repr 0);
    Obj.set_field cb' 3 (field donor_cb 3);
    Obj.set_field cb' 6 (field donor_cb 6);
    cb' in
  let root' =
    replace_structure (replace "N" 3 (replace_structure (replace "f" 0 graft))) (root disk) in
  let compiled' = Obj.dup (field disk 0) in
  Obj.set_field compiled' 1 root';
  let disk' = Obj.dup disk in
  Obj.set_field disk' 0 compiled';
  let data = Marshal.to_string (Obj.obj disk') [] in
  let output = open_out_bin Sys.argv.(3) in
  output_string output header;
  output_int64 output 0L;
  let table = Array.map (fun (name, d) ->
      let d = if String.equal name "library" then data else d in
      let pos = LargeFile.pos_out output in
      output_string output d;
      let hash = Digest.string d in
      Digest.output output hash;
      name, pos, Int64.of_int (String.length d), hash) contents in
  let summary = LargeFile.pos_out output in
  output_binary_int output (Array.length table);
  Array.iter (fun (name, pos, len, hash) ->
      output_binary_int output (String.length name);
      output_string output name;
      output_int64 output pos;
      output_int64 output len;
      Digest.output output hash) table;
  LargeFile.seek_out output 8L;
  output_int64 output summary;
  close_out output
