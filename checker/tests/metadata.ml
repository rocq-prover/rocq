open Coq_checklib

(* Exercise the same entry point as CheckLibrary, without file headers or
   checksums. Only the parsed copy of the test value is modified. *)
let check_fixture schema value expected bits =
  let data = Analyze.parse_string (Marshal.to_string value []) in
  let check () = ignore (Validate.validate_and_instantiate schema data) in
  check ();
  let fields = match data with
    | Analyze.Ptr p, mem ->
      (match Analyze.LargeArray.get mem p with
       | Analyze.Struct (_, fields) -> fields
       | _ -> assert false)
    | _ -> assert false
  in
  let word = match fields.(0) with Analyze.Int n -> n | _ -> assert false in
  List.iter (fun bit ->
    fields.(0) <- Analyze.Int (word lxor (1 lsl bit));
    match check () with
    | () -> failwith (Printf.sprintf "Accepted incorrect metadata at bit %d" bit)
    | exception CErrors.UserError msg when String.equal (Pp.string_of_ppcmds msg) expected -> ()
  ) bits

let () =
  (* Coarse hash, fine hash, binder bound and syntactic flags. *)
  check_fixture Values.v_constr Constr.mkProp "Invalid term summary" [0; 12; 16; 23];
  check_fixture Values.v_id (Names.Id.of_string "example") "Invalid identifier hash" [0]
