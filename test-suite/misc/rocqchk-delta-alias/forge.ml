(* Forge the .vo files of misc/rocqchk_delta_alias.sh,
   misc/rocqchk_forged_aliases.sh, misc/rocqchk_register_type.sh,
   misc/rocqchk_primitive_operator.sh, misc/rocqchk_repeated_label.sh and
   misc/rocqchk_copied_body.sh.
   Deliberately independent of Rocq's OCaml libraries: this is an untrusted
   file producer, not another path through the kernel API.

   Usage:
     ocaml forge.ml FILE.vo DONOR.vo constant|inductive
       Replace B.x / B.inhabited in FILE.vo with DONOR.vo's incompatible
       declaration while keeping FILE.vo's aliasing field.
     ocaml forge.ml parameter|label LIB.vo OUT.vo
     ocaml forge.ml missing-const|chained-const LIB.vo OUT.vo
     ocaml forge.ml missing-ind|chained-ind LIB.vo OUT.vo
       Write LIB.vo with a forged alias (const_aliasing / mind_aliasing)
       to OUT.vo.
     ocaml forge.ml int0 LIB.vo OUT.vo LABEL
       Give the parameter LABEL of LIB.vo the body Int 0, the int63 literal 0.
     ocaml forge.ml head0 LIB.vo OUT.vo LABEL
       Give the parameter LABEL of LIB.vo the body #int63_head0, the primitive
       operator Int63head0.
     ocaml forge.ml register LIB.vo OUT.vo NAME [CANONICAL]
       Register the constant NAME as the int63 primitive type, with the
       canonical name CANONICAL if it is given. NAME and CANONICAL are full
       names of constants named in the type or definition of a top-level
       constant of LIB.vo.
     ocaml forge.ml repeat-parameter LIB.vo OUT.vo LABEL
       Insert before the constant LABEL of LIB.vo a parameter with the same
       label and the same type, a second field with that label, which coqc
       never writes.
     ocaml forge.ml relabel LIB.vo OUT.vo FROM TO
       Give the field FROM of LIB.vo the label TO. An inductive block also
       gets the name of the inductive block TO in its constructor types and
       its automaton, where it holds its own name. It keeps its type names.
     ocaml forge.ml rename-in-block LIB.vo OUT.vo BLOCK FROM TO
       Give the type or constructor FROM of the inductive block BLOCK of
       LIB.vo the name TO.
     ocaml forge.ml drop-types LIB.vo OUT.vo BLOCK
       Leave the inductive block BLOCK of LIB.vo with no types.
     ocaml forge.ml copy-body LIB.vo OUT.vo MODULE FROM INTO
       Give MODULE.INTO the const_body of MODULE.FROM.
     ocaml forge.ml client CLIENT.vo LIB.vo LIB_DIRPATH OUT.vo
       Record LIB.vo's library-segment digest for dependency LIB_DIRPATH. *)

(** Field indices and constructor tags matching [checker/values.ml]. *)
module Layout = struct
  (* Segment "summary": (dp, deps, ...) *)
  let summary_deps = 1

  (* Segment "library": (compiled_library, synterp_objs, interp_objs) *)
  let lib_compiled = 0

  (* Safe_typing.compiled_library *)
  let comp_mod = 1
  let comp_deps = 4
  let comp_retro = 6

  (* Safe_typing.vodigest *)
  let vodigest_vo_tag = 0

  (* Mod_declarations.generic_module_body *)
  let mod_type = 1

  (* Declarations.functorize *)
  let no_functor_tag = 0
  let no_functor_struc = 0
  let more_functor_body = 2

  (* Declarations.structure_field_body *)
  let sfb_const_tag = 0
  let sfb_mind_tag = 1

  (* Declarations.pconstant_body *)
  let const_aliasing = 2
  let const_body = 3
  let const_type = 4

  (* Declarations.constant_def *)
  let cdef_undef_tag = 0
  let cdef_def_tag = 1
  let cdef_primitive_tag = 3

  (* CPrimitives.t *)
  let prim_int63_head0 = 0

  (* CPrimitives.prim_type *)
  let prim_type_int63 = 0

  (* Retroknowledge.action *)
  let retro_register_type_tag = 1

  (* Declarations.mutual_inductive_body *)
  let mind_aliasing = 0
  let mind_packets = 1

  (* Declarations.one_inductive_body *)
  let oib_typename = 0
  let oib_consnames = 5
  let oib_automaton = 13

  (* Rtree.Automaton.t *)
  let automaton_init = 0
  let automaton_states = 1

  (* Declarations.recarg / Declarations.recarg_type *)
  let recarg_mrec_tag = 0
  let recarg_ind_tag = 0

  (* Names.ModPath.t *)
  let mp_file_tag = 0
  let mp_dot_tag = 2

  (* Names.KerName.t = (mp, label, hash) *)
  let kn_modpath = 0
  let kn_label = 1

  (* Names.KerPair.t = Same of kn | Dual of kn * kn *)
  let kerpair_same_tag = 0
  let kerpair_dual_tag = 1
  let kerpair_user = 0

  (* Constr.kind_of_term *)
  let constr_prod_tag = 6
  let constr_app_tag = 9
  let constr_const_tag = 10
  let constr_ind_tag = 11
  let constr_int_tag = 17
end

(* .vo container I/O *)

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
  let contents =
    Array.map
      (fun segment ->
        LargeFile.seek_in input segment.pos;
        segment, really_input_string input (Int64.to_int segment.len))
      (read_segments input)
  in
  close_in input;
  header, contents

let find_segment name contents =
  match Array.find_opt (fun (s, _) -> String.equal s.name name) contents with
  | Some found -> found
  | None -> failwith ("missing " ^ name ^ " segment")

let rewrite src dst edits =
  let header, contents = read_vo src in
  let temporary = dst ^ ".forged" in
  let output = open_out_bin temporary in
  output_string output header;
  output_int64 output 0L;
  let rewritten =
    Array.map
      (fun (segment, data) ->
        let data =
          match List.assoc_opt segment.name edits with
          | None -> data
          | Some edit -> edit data
        in
        let pos = LargeFile.pos_out output in
        output_string output data;
        let hash = Digest.string data in
        output_string output hash;
        { name = segment.name; pos; len = Int64.of_int (String.length data); hash })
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
  close_out output;
  Sys.rename temporary dst

(* Raw OCaml value helpers *)

let field = Obj.field
let string (o : Obj.t) : string = Obj.obj o

(* Copy-on-write field update, preserving sharing when unchanged. *)
let upd i f o =
  let x = field o i in
  let y = f x in
  if y == x then o
  else begin
    let o = Obj.dup o in
    Obj.set_field o i y;
    o
  end

let map_array f a =
  let a = ref a in
  for i = 0 to Obj.size !a - 1 do a := upd i f !a done;
  !a

let block tag fields =
  let b = Obj.new_block tag (Array.length fields) in
  Array.iteri (Obj.set_field b) fields;
  b

let rec strings l =
  if Obj.is_int l then [] else string (field l 0) :: strings (field l 1)

let dirpath_to_string dp = String.concat "." (List.rev (strings dp))

let marshalled f data = Marshal.to_string (f (Marshal.from_string data 0)) []

(* Module and declaration navigation *)

let struc mb =
  let sign = field mb Layout.mod_type in
  if Obj.is_int sign || Obj.tag sign <> Layout.no_functor_tag || Obj.size sign <> 1
  then failwith "unexpected functorized module";
  field sign Layout.no_functor_struc

let on_struc f = upd Layout.mod_type (upd Layout.no_functor_struc f)

let body_struc mb =
  field (field (field mb Layout.mod_type) Layout.more_functor_body) Layout.no_functor_struc

let on_body_struc f =
  upd Layout.mod_type (upd Layout.more_functor_body (upd Layout.no_functor_struc f))

let rec find_sfb name structure =
  if Obj.is_int structure then failwith ("missing structure field " ^ name)
  else
    let item = field structure 0 in
    let label = field item 0 in
    if not (Obj.is_int label) && Obj.tag label = Obj.string_tag
       && String.equal (string label) name
    then field item 1
    else find_sfb name (field structure 1)

let get name structure = field (find_sfb name structure) 0

let rec on name f structure =
  if Obj.is_int structure then failwith ("missing structure field " ^ name)
  else if String.equal (string (field (field structure 0) 0)) name then
    upd 0 (upd 1 (upd 0 f)) structure
  else upd 1 (on name f) structure

let typ cb = field cb Layout.const_type
let definition cb = field (field cb Layout.const_body) 0

let set_aliasing idx kn = upd idx (fun _ -> Obj.repr (Some kn))

(* Term traversal for reading and rewriting constant/inductive names *)

let rec map_names f term =
  if Obj.is_int term then term
  else
    match Obj.tag term with
    | t when t = Layout.constr_prod_tag ->
      term |> upd 1 (map_names f) |> upd 2 (map_names f)
    | t when t = Layout.constr_app_tag ->
      term |> upd 0 (map_names f) |> upd 1 (map_array (map_names f))
    | t when t = Layout.constr_const_tag ->
      upd 0 (upd 0 f) term
    | t when t = Layout.constr_ind_tag ->
      upd 0 (upd 0 (upd 0 f)) term
    | _ -> term

let named label term =
  let found = ref [] in
  let note name =
    let kn = field name Layout.kerpair_user in
    if String.equal (string (field kn Layout.kn_label)) label then
      found := kn :: !found;
    name
  in
  let _ = map_names note term in
  match !found with
  | [ kn ] -> kn
  | _ -> failwith ("expected one name labelled " ^ label)

let rename kn name cb =
  let replace n =
    if compare (field n Layout.kerpair_user) kn = 0 then name else n
  in
  let cb' = upd Layout.const_type (map_names replace) cb in
  if cb' == cb then failwith "nothing to rename";
  cb'

let same kn = block Layout.kerpair_same_tag [| kn |]
let dual user canonical = block Layout.kerpair_dual_tag [| user; canonical |]

(* Forging transformations *)

(* Make M2.c (declared-only in M2 : TF) an alias of M1.c (declared-only in
   M1 : TT), and rewrite M2.f's type to reference Dual (M2.c, M1.c). *)
let forge_parameter root =
  let m2c = named "c" (typ (get "f" (struc (get "M2" root)))) in
  let m1c = named "c" (typ (get "e" (struc (get "M1" root)))) in
  on "M2"
    (fun mb ->
      mb
      |> on_struc (on "c" (set_aliasing Layout.const_aliasing m1c))
      |> on_struc (on "f" (rename m2c (dual m2c m1c))))
    root

(* In F (P : S), make F.k := P.X.d an alias of P.X.d (different labels k vs d),
   and rewrite F.lemma's type to reference Dual (F.k, P.X.d). *)
let forge_label root =
  let body = body_struc (get "F" root) in
  let fk = named "k" (typ (get "lemma" body)) in
  let pxd = named "d" (definition (get "k" body)) in
  on "F"
    (fun mb ->
      mb
      |> on_body_struc (on "k" (set_aliasing Layout.const_aliasing pxd))
      |> on_body_struc (on "lemma" (rename fk (dual fk pxd))))
    root

(* Make X.<name> an alias of the user name in the definition [ref_y].
   In missing-* cases the target Y.<name> is declared after X.
   In chained-* cases the target Z.<name> is itself an alias of Y.<name>. *)
let forge_target aliasing_idx name root =
  let target = named name (definition (get "ref_y" root)) in
  on "X" (on_struc (on name (set_aliasing aliasing_idx target))) root

(* Replace the body of parameter [label] in [root] with [body]. *)
let set_body label body root =
  on label
    (fun cb ->
      let old = field cb Layout.const_body in
      if Obj.is_int old || Obj.tag old <> Layout.cdef_undef_tag then
        failwith (label ^ " is not a parameter");
      upd Layout.const_body (fun _ -> body) cb)
    root

(* The definition Int 0, of the int63 literal 0. *)
let int0 =
  block Layout.cdef_def_tag
    [| block Layout.constr_int_tag
         [| if Sys.word_size = 64 then Obj.repr 0 else Obj.repr 0L |] |]

(* The body #int63_head0. *)
let head0 =
  block Layout.cdef_primitive_tag [| Obj.repr Layout.prim_int63_head0 |]

let rec mp_to_string mp =
  match Obj.tag mp with
  | t when t = Layout.mp_file_tag -> dirpath_to_string (field mp 0)
  | t when t = Layout.mp_dot_tag ->
    mp_to_string (field mp 0) ^ "." ^ string (field mp 1)
  | _ -> failwith "unexpected module path"

(* The kernel name of the constant [name] that the type or the definition of
   a constant of [root] names. It is taken from the file, hash included,
   never rebuilt. *)
let find_constant name root =
  let found = ref None in
  let note c =
    let kn = field c Layout.kerpair_user in
    let full =
      mp_to_string (field kn Layout.kn_modpath) ^ "." ^ string (field kn Layout.kn_label)
    in
    if String.equal full name then found := Some kn;
    c
  in
  let rec loop cell =
    if Obj.is_block cell then begin
      let decl = field (field cell 0) 1 in
      if Obj.tag decl = Layout.sfb_const_tag then begin
        let cb = field decl 0 in
        ignore (map_names note (typ cb));
        let body = field cb Layout.const_body in
        if Obj.is_block body && Obj.tag body = Layout.cdef_def_tag then
          ignore (map_names note (field body 0))
      end;
      loop (field cell 1)
    end
  in
  loop root;
  match !found with
  | Some kn -> kn
  | None -> failwith ("no constant names " ^ name)

(* Register [name] as the int63 type in [lib], with canonical name [canonical]
   if given. *)
let register name canonical lib =
  let root = struc (field lib Layout.comp_mod) in
  let user = find_constant name root in
  let cst = match canonical with
    | None -> same user
    | Some c -> dual user (find_constant c root)
  in
  upd Layout.comp_retro
    (fun retro ->
      block 0 [| block Layout.retro_register_type_tag [| Obj.repr Layout.prim_type_int63; cst |]; retro |])
    lib

(* Insert before the constant [label] in [root] a parameter with the same
   label and type (body [Undef None]). *)
let repeat_parameter label root =
  let rec insert cell =
    if Obj.is_int cell then failwith ("missing structure field " ^ label)
    else
      let item = field cell 0 in
      if String.equal (string (field item 0)) label then begin
        let decl = field item 1 in
        if Obj.tag decl <> Layout.sfb_const_tag then failwith (label ^ " is not a constant");
        let parameter =
          upd Layout.const_body (fun _ -> block Layout.cdef_undef_tag [| Obj.repr None |]) (field decl 0)
        in
        block 0 [| block 0 [| field item 0; block Layout.sfb_const_tag [| parameter |] |]; cell |]
      end
      else upd 1 insert cell
  in
  insert root

(* The kernel name of the inductive block [mib], from the label of the
   initial state of the automaton of its first packet. *)
let mind_name mib =
  let automaton = field (field (field mib Layout.mind_packets) 0) Layout.oib_automaton in
  let init : int = Obj.obj (field automaton Layout.automaton_init) in
  let label = field (field (field automaton Layout.automaton_states) init) 0 in
  if Obj.is_int label || Obj.tag label <> Layout.recarg_mrec_tag then
    failwith "unexpected recarg in inductive automaton";
  let recarg_ty = field label 0 in
  if Obj.is_int recarg_ty || Obj.tag recarg_ty <> Layout.recarg_ind_tag then
    failwith "unexpected recarg_type in inductive automaton";
  let ind = field recarg_ty 0 in
  let mind = field ind 0 in
  field mind Layout.kerpair_user

(* [v] with each value equal to [old] replaced by [into]. Strings and other
   blocks that hold no OCaml values are left untouched. *)
let rec replace old into v =
  if Obj.is_int v || Obj.tag v >= Obj.no_scan_tag then v
  else if compare v old = 0 then into
  else map_array (replace old into) v

(* Give the field [from] in [root] the label [into]. An inductive block
   holds its own kernel name in its constructor types and its automaton,
   so replace it with the kernel name of the inductive block [into]; it
   keeps its type names. *)
let relabel from into root =
  let rename_mind mib =
    let target = find_sfb into root in
    if Obj.tag target <> Layout.sfb_mind_tag then
      failwith (into ^ " is not an inductive block");
    replace (mind_name mib) (mind_name (field target 0)) mib
  in
  let rec go cell =
    if Obj.is_int cell then failwith ("missing structure field " ^ from)
    else
      let item = field cell 0 in
      if String.equal (string (field item 0)) from then
        let decl = field item 1 in
        let decl =
          if Obj.tag decl = Layout.sfb_mind_tag then upd 0 rename_mind decl
          else decl
        in
        upd 0 (fun _ -> block 0 [| Obj.repr into; decl |]) cell
      else upd 1 go cell
  in
  go root

let on_block ind f root =
  if Obj.tag (find_sfb ind root) <> Layout.sfb_mind_tag then
    failwith (ind ^ " is not an inductive block");
  on ind f root

(* Give the type or constructor [from] of the inductive block [ind] in
   [root] the name [into]. *)
let rename_in_block ind from into =
  let rename name = if String.equal (string name) from then Obj.repr into else name in
  let rename_packet oib =
    oib
    |> upd Layout.oib_typename rename
    |> upd Layout.oib_consnames (map_array rename)
  in
  on_block ind
    (fun mib ->
      let mib' = upd Layout.mind_packets (map_array rename_packet) mib in
      if mib' == mib then failwith ("no type or constructor " ^ from ^ " in " ^ ind);
      mib')

let drop_types ind = on_block ind (upd Layout.mind_packets (fun _ -> Obj.repr [||]))

let copy_body m from into root =
  let body = field (get from (struc (get m root))) Layout.const_body in
  on m (on_struc (on into (upd Layout.const_body (fun _ -> body)))) root

let set_digest dp digest deps =
  let set dep =
    if String.equal (dirpath_to_string (field dep 0)) dp then
      block 0 [| field dep 0; block Layout.vodigest_vo_tag [| Obj.repr digest |] |]
    else dep
  in
  let deps' = map_array set deps in
  if deps' == deps then failwith ("no dependency " ^ dp);
  deps'

let edit_library f =
  [ "library", marshalled (upd Layout.lib_compiled (upd Layout.comp_mod (on_struc f))) ]

let rewrite_register src dst name canonical =
  rewrite src dst [ "library", marshalled (upd Layout.lib_compiled (register name canonical)) ]

let poison_delta_alias file donor name expected_tag aliasing =
  let _, donor_data = find_segment "library" (snd (read_vo donor)) in
  let donor_disk = Marshal.from_string donor_data 0 in
  let donor_root = struc (field (field donor_disk Layout.lib_compiled) Layout.comp_mod) in
  let donor_sfb = find_sfb name (struc (get "B" donor_root)) in
  if Obj.is_int donor_sfb || Obj.tag donor_sfb <> expected_tag then
    failwith ("donor B." ^ name ^ " has unexpected declaration kind");
  let decl = field donor_sfb 0 in
  if not (Obj.is_int (field decl aliasing)) then
    failwith ("donor B." ^ name ^ " already has an alias");
  let edit_root =
    on "B"
      (on_struc
         (on name (fun target ->
            let keep = field target aliasing in
            if not (Obj.is_block keep) then
              failwith ("target B." ^ name ^ " has no alias");
            upd aliasing (fun _ -> keep) decl)))
  in
  rewrite file file (edit_library edit_root)

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ "parameter"; src; dst ] -> rewrite src dst (edit_library forge_parameter)
  | [ "label"; src; dst ] -> rewrite src dst (edit_library forge_label)
  | [ ("missing-const" | "chained-const"); src; dst ] ->
    rewrite src dst (edit_library (forge_target Layout.const_aliasing "d"))
  | [ ("missing-ind" | "chained-ind"); src; dst ] ->
    rewrite src dst (edit_library (forge_target Layout.mind_aliasing "I"))
  | [ "int0"; src; dst; label ] ->
    rewrite src dst (edit_library (set_body label int0))
  | [ "head0"; src; dst; label ] ->
    rewrite src dst (edit_library (set_body label head0))
  | [ "register"; src; dst; name ] ->
    rewrite_register src dst name None
  | [ "register"; src; dst; name; canonical ] ->
    rewrite_register src dst name (Some canonical)
  | [ "repeat-parameter"; src; dst; label ] ->
    rewrite src dst (edit_library (repeat_parameter label))
  | [ "relabel"; src; dst; from; into ] ->
    rewrite src dst (edit_library (relabel from into))
  | [ "rename-in-block"; src; dst; ind; from; into ] ->
    rewrite src dst (edit_library (rename_in_block ind from into))
  | [ "drop-types"; src; dst; ind ] ->
    rewrite src dst (edit_library (drop_types ind))
  | [ "copy-body"; src; dst; m; from; into ] ->
    rewrite src dst (edit_library (copy_body m from into))
  | [ "client"; src; lib; dp; dst ] ->
    let library, _ = find_segment "library" (snd (read_vo lib)) in
    rewrite src dst
      [ "summary", marshalled (upd Layout.summary_deps (set_digest dp library.hash));
        "library", marshalled (upd Layout.lib_compiled (upd Layout.comp_deps (set_digest dp library.hash))) ]
  | [ file; donor; "constant" ] ->
    poison_delta_alias file donor "x" Layout.sfb_const_tag Layout.const_aliasing
  | [ file; donor; "inductive" ] ->
    poison_delta_alias file donor "inhabited" Layout.sfb_mind_tag Layout.mind_aliasing
  | _ ->
    prerr_endline "usage: see the head of forge.ml";
    exit 2
