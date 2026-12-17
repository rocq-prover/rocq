(* Rewrite the [mind_private] field of [M.t] and [N.t] inside a compiled .vo
   file's "library" segment, then recompute segment offsets and MD5 hashes.
   The code uses only the OCaml standard library: it acts as an untrusted .vo
   producer rather than going through Rocq's kernel API. *)

type segment = {
  name : string;
  pos : int64;
  len : int64;
  hash : string;
}

let input_int64 ch =
  let buf = Bytes.create 8 in
  really_input ch buf 0 8;
  Bytes.get_int64_be buf 0

let output_int64 ch n =
  let buf = Bytes.create 8 in
  Bytes.set_int64_be buf 0 n;
  output_bytes ch buf

let read_segments ch =
  seek_in ch 8;
  let summary_pos = input_int64 ch in
  LargeFile.seek_in ch summary_pos;
  let n = input_binary_int ch in
  Array.init n (fun _ ->
      let name = really_input_string ch (input_binary_int ch) in
      let pos = input_int64 ch in
      let len = input_int64 ch in
      let hash = Digest.input ch in
      { name; pos; len; hash })

let field v i = Obj.field v i

let is_bool_option v =
  if Obj.is_int v then (Obj.obj v : int) = 0
  else if Obj.tag v = 0 && Obj.size v = 1 then
    let b = field v 0 in
    if Obj.is_int b then
      let n : int = Obj.obj b in
      n = 0 || n = 1
    else false
  else false

let set_mind_private (value : bool option) mib =
  if Obj.is_int mib || Obj.tag mib <> 0 then
    failwith "unexpected mutual_inductive_body representation";
  let size = Obj.size mib in
  (* mutual_inductive_body has 14 fields with mind_private at index 12,
     before mind_typing_flags. *)
  if size <> 14 then
    failwith (Printf.sprintf "unexpected mutual_inductive_body size %d" size);
  let priv_idx = 12 in
  if not (is_bool_option (field mib priv_idx)) then
    failwith "unexpected mind_private representation";
  let mib' = Obj.dup mib in
  Obj.set_field mib' priv_idx (Obj.repr value);
  mib'

(* Copy-on-write update of one labeled structure_field_body entry so shared
   subterms (such as aliased module structures) cannot interfere. *)
let rewrite_field expected_tag kind name f struc =
  let rec loop cell =
    if Obj.is_int cell then failwith ("missing " ^ kind ^ " " ^ name)
    else begin
      let item = field cell 0 in
      let tail = field cell 1 in
      if Obj.is_int item || Obj.tag item <> 0 || Obj.size item <> 2 then
        failwith "unexpected structure entry";
      let label = field item 0 in
      let sfb = field item 1 in
      if not (Obj.is_int label) && Obj.tag label = Obj.string_tag
         && String.equal (Obj.obj label) name
         && not (Obj.is_int sfb) && Obj.tag sfb = expected_tag
         && Obj.size sfb = 1
      then begin
        let sfb' = Obj.dup sfb in
        Obj.set_field sfb' 0 (f (field sfb 0));
        let item' = Obj.dup item in
        Obj.set_field item' 1 sfb';
        let cell' = Obj.dup cell in
        Obj.set_field cell' 0 item';
        cell'
      end else begin
        let cell' = Obj.dup cell in
        Obj.set_field cell' 1 (loop tail);
        cell'
      end
    end
  in
  loop struc

(* Apply [f] to a module_body's [mod_type] signature. *)
let rewrite_module_signature f mb =
  if Obj.is_int mb || Obj.tag mb <> 0 || Obj.size mb <> 3 then
    failwith "unexpected module_body representation";
  let mb' = Obj.dup mb in
  let signature = field mb' 1 in
  if Obj.is_int signature || Obj.tag signature <> 0 || Obj.size signature <> 1 then
    failwith "unexpected functorized module";
  let signature' = Obj.dup signature in
  Obj.set_field signature' 0 (f (field signature 0));
  Obj.set_field mb' 1 signature';
  mb'

let set_module_inductive_private disk mod_name ind_name value =
  let compiled = field disk 0 in
  let root_mb = field compiled 1 in
  (* struct_field_body tags: SFBconst = 0, SFBmind = 1, SFBrules = 2,
     SFBmodule = 3, SFBmodtype = 4. *)
  let update_ind = rewrite_field 1 "inductive" ind_name (set_mind_private value) in
  let update_mod = rewrite_field 3 "module" mod_name (rewrite_module_signature update_ind) in
  let root_mb' = rewrite_module_signature update_mod root_mb in
  Obj.set_field compiled 1 root_mb'

let transform_library mode data =
  let disk = Obj.repr (Marshal.from_string data 0) in
  (match mode with
   | "noop" -> ()
   | "both-private" ->
     set_module_inductive_private disk "M" "t" (Some false);
     set_module_inductive_private disk "N" "t" (Some false)
   | "m-priv-n-pub" ->
     set_module_inductive_private disk "M" "t" (Some false);
     set_module_inductive_private disk "N" "t" None
   | "m-pub-n-priv" ->
     set_module_inductive_private disk "M" "t" None;
     set_module_inductive_private disk "N" "t" (Some false)
   | _ ->
     failwith ("unknown mode: " ^ mode));
  Marshal.to_string (Obj.obj disk) []

let () =
  if Array.length Sys.argv <> 4 then begin
    prerr_endline "usage: ocaml forge.ml <src.vo> <dst.vo> <mode>";
    exit 2
  end;
  let src = Sys.argv.(1) in
  let dst = Sys.argv.(2) in
  let mode = Sys.argv.(3) in
  let input = open_in_bin src in
  let header = really_input_string input 8 in
  let segments = read_segments input in
  let found_library = ref false in
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        let data = really_input_string input (Int64.to_int segment.len) in
        let data =
          if String.equal segment.name "library" then begin
            found_library := true;
            transform_library mode data
          end else data
        in
        segment.name, data)
      segments
  in
  close_in input;
  if not !found_library then failwith "missing library segment";
  let temporary = dst ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (name, data) ->
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        Digest.output output hash;
        { name; pos; len = Int64.of_int (String.length data); hash })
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
      Digest.output output segment.hash)
    rewritten;
  LargeFile.seek_out output 8L;
  output_int64 output summary_pos;
  close_out output;
  Sys.rename temporary dst
