(* Subterm paths: the paths that the printer puts in its tags
   are those of the printed subterms.

   The constants t_* of subterm_paths_test_cases.v are printed. The tags
   of the document are decoded with a stack of paths (see [decode]). For
   each tagged box, the subterm of the kernel term at the decoded path is
   printed on its own, in the environment of its binders: its text must
   be the text of the box (blanks aside). A path whose last index is the
   name of a binder (child 0 of a product, an abstraction or a let-in)
   designates that name: the text of the box must be the name, possibly
   renamed by the printer (a suffix of digits), or _.

   Each constant is checked under the default printing options, under
   Printing All and under Printing Projections.

   The forms of tags met (the last test checks it, and logs the cases and
   the numbers of tags): the root "path:" (every case), one index (t_app;
   t_implicit, where the implicit argument 1 is skipped: "path:2"),
   several indices, where the subterms in between have no box (t_grouped:
   "path:2.0" the second name of grouped binders, "path:2.2" their body;
   t_infix: "path:2.2.2" the body of three grouped abstractions;
   t_letpair: "path:2.2.0" the second name of a pattern; t_match under
   Printing All: "path:1.2" the body of the return clause), and the deep
   list t_deep. *)

open OUnit
open Utest
open Names

let () =
  Coqinit.init_ocaml ();
  let usage = Boot.Usage.{ executable_name = "subterm_paths_test";
                           extra_args = ""; extra_options = "" } in
  let opts, () = Coqinit.parse_arguments ~parse_extra:(fun _ l -> (), l) ["-q"] in
  Stm.init_process (Stm.AsyncOpts.default_opts ~spawn_args:[]);
  Coqinit.init_runtime ~usage opts;
  Coqinit.init_document opts;
  Stm.init_core ()

let cases_file = Filename.concat (Filename.dirname __FILE__) "subterm_paths_test_cases.v"

(* load the cases *)
let () =
  let injections = Coqargs.injection_commands
      (fst (Coqinit.parse_arguments ~parse_extra:(fun _ l -> (), l) [])) in
  let doc, sid = Stm.new_doc
      Stm.{ doc_type = Interactive (Coqargs.TopLogical "PathsTest"); injections } in
  let state = { Vernac.State.doc; sid; proof = None; time = None } in
  ignore (Vernac.load_vernac ~check:true ~state cases_file)

(* the text of a document, its blanks made single spaces *)
let text pp =
  let words = String.split_on_char ' '
      (String.map (function '\n' | '\t' -> ' ' | c -> c) (Pp.string_of_ppcmds pp)) in
  String.concat " " (List.filter (fun w -> not (CString.is_empty w)) words)

(* Printed on its own, a subterm may differ from its text in context in
   ways that do not depend on paths: a scope delimiter that the context
   made useless ((nat * nat)%type), the @ of a reference not applied to
   its implicit arguments, the digits added to rename a bound variable
   that the context shadows (x0). [canonical] removes these differences:
   the delimiters and then the parentheses around the whole text, the @,
   the digits at the end of identifiers. *)
let canonical s =
  let is_ident_char c = c = '_' || c = '\'' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
                        || (c >= '0' && c <= '9') in
  let is_digit c = c >= '0' && c <= '9' in
  let b = Buffer.create (String.length s) in
  let n = String.length s in
  let i = ref 0 in
  while !i < n do
    let c = s.[!i] in
    if c = '@' then incr i
    else if c = '%' then begin
      incr i; while !i < n && is_ident_char s.[!i] do incr i done
    end
    else if is_ident_char c && not (is_digit c) then begin
      let j = ref !i in
      while !j < n && is_ident_char s.[!j] do incr j done;
      let k = ref !j in
      while !k > !i + 1 && is_digit s.[!k - 1] do decr k done;
      Buffer.add_string b (String.sub s !i (!k - !i)); i := !j
    end
    else begin
      (* a number: kept whole *)
      if is_digit c then begin
        while !i < n && is_ident_char s.[!i] do Buffer.add_char b s.[!i]; incr i done
      end else begin Buffer.add_char b c; incr i end
    end
  done;
  let s = Buffer.contents b in
  let n = String.length s in
  let wrapped =
    n >= 2 && s.[0] = '(' && s.[n - 1] = ')' &&
    (let depth = ref 0 and ok = ref true in
     String.iteri (fun i c ->
         if c = '(' then incr depth
         else if c = ')' then (decr depth; if !depth = 0 && i < n - 1 then ok := false)) s;
     !ok) in
  if wrapped then String.sub s 1 (n - 2) else s

(* what a path designates in a kernel term *)
type designated =
  | Term of Environ.env * EConstr.t
  | Name of Name.t
  | Nothing (* the projection of a primitive projection *)

let subterm_at env sigma c path =
  let open EConstr in
  let push d env = EConstr.push_rel d env in
  let rec at env c = function
    | [] -> Term (env, c)
    | i :: path ->
      let open Context.Rel.Declaration in
      match kind sigma c, i with
      | App (f, _), 0 -> at env f path
      | App (_, args), i when i <= Array.length args -> at env args.(i - 1) path
      | (Prod (na, _, _) | Lambda (na, _, _) | LetIn (na, _, _, _)), 0 when path = [] ->
        Name na.Context.binder_name
      | (Prod (_, t, _) | Lambda (_, t, _)), 1 -> at env t path
      | (Prod (na, t, b) | Lambda (na, t, b)), 2 -> at (push (LocalAssum (na, t)) env) b path
      | LetIn (_, _, t, _), 1 -> at env t path
      | LetIn (_, v, _, _), 2 -> at env v path
      | LetIn (na, v, t, b), 3 -> at (push (LocalDef (na, v, t)) env) b path
      | Cast (_, _, t), 0 -> at env t path
      | Cast (c, _, _), 1 -> at env c path
      | Case (ci, u, pms, p, iv, c, bl), i ->
        let (_, (p, _), _, c, bl) = EConstr.expand_case env sigma (ci, u, pms, p, iv, c, bl) in
        if i = 0 then at env c path
        else if i = 1 then at env p path
        else if i - 2 < Array.length bl then at env bl.(i - 2) path
        else failwith "no such branch"
      | Proj _, 0 when path = [] -> Nothing
      | Proj (_, _, c), 1 -> at env c path
      | _ -> failwith "no such subterm"
  in
  at env c path

let path_to_string p = String.concat "." (List.map string_of_int p)

(* a path written i.j.k *)
let parse_path s =
  if CString.is_empty s then [] else List.map int_of_string (String.split_on_char '.' s)

(* the reading rule: the path of a tag from the path of the enclosing box *)
let decode enclosing step =
  if CString.is_empty step then [] else enclosing @ parse_path step

(* the forms of tags met, and by which cases *)
type form = Root | One_index | Several_indices
let form_name = function
  | Root -> "root" | One_index -> "one index" | Several_indices -> "several indices"
let forms_met : (form, string list * int) Hashtbl.t = Hashtbl.create 3
let record_form name step =
  let form =
    if CString.is_empty step then Root
    else if String.contains step '.' then Several_indices
    else One_index in
  let names, n = Option.default ([], 0) (Hashtbl.find_opt forms_met form) in
  Hashtbl.replace forms_met form
    ((if List.mem name names then names else name :: names), n + 1)

let renamed id s =
  let id = Id.to_string id in
  CString.is_prefix id s &&
  String.for_all (fun c -> c >= '0' && c <= '9')
    (String.sub s (String.length id) (String.length s - String.length id))

(* check every box of the document [pp] of the term [c]; returns the number
   of boxes checked *)
let check_document name env sigma c pp =
  let checked = ref 0 in
  let check path box =
    let got = text box in
    let msg = Printf.sprintf "%s: the box at %s" name (path_to_string path) in
    incr checked;
    match subterm_at env sigma c path with
    | Term (env, sub) ->
      let expected = text (Printer.pr_leconstr_env env sigma sub) in
      assert_equal ~msg ~printer:(fun s -> s) (canonical expected) (canonical got)
    | Name na ->
      assert_bool (Printf.sprintf "%s is \"%s\", the name %s" msg got
                     (Pp.string_of_ppcmds (Name.print na)))
        (String.equal got "_" || match na with Name id -> renamed id got | Anonymous -> false)
    | Nothing -> ()
    | exception Failure m -> assert_bool (Printf.sprintf "%s is \"%s\": %s" msg got m) false
  in
  let rec walk enclosing pp = match Pp.repr pp with
    | Pp.Ppcmd_tag (tag, t) when CString.is_prefix "path:" tag ->
      let step = String.sub tag 5 (String.length tag - 5) in
      record_form name step;
      let path = decode enclosing step in
      check path t; walk path t
    | Pp.Ppcmd_tag (_, t) | Pp.Ppcmd_box (_, t) -> walk enclosing t
    | Pp.Ppcmd_glue l -> List.iter (walk enclosing) l
    | _ -> ()
  in
  walk [] pp;
  !checked

let cases () =
  let env = Global.env () in
  let cases = Environ.fold_constants (fun cst cb acc ->
      let l = Id.to_string (Constant.label cst) in
      match cb.Declarations.const_body with
      | Declarations.Def b when CString.is_prefix "t_" l -> (l, EConstr.of_constr b) :: acc
      | _ -> acc) env [] in
  List.sort (fun (a, _) (b, _) -> String.compare a b) cases

let options = [
  "default", [];
  "Printing All", [["Printing"; "All"]];
  "Printing Projections", [["Printing"; "Projections"]];
]

let tests = List.concat_map (fun (oname, opts) ->
    List.map (fun (name, c) ->
        mk_test (name ^ ", " ^ oname) (TestCase (fun () ->
            let set b = List.iter (fun o -> Goptions.set_bool_option_value o b) opts in
            set true;
            Fun.protect ~finally:(fun () -> set false) (fun () ->
                let env = Global.env () in
                let sigma = Evd.from_env env in
                let pp = Printer.pr_leconstr_env env sigma c in
                let n = check_document name env sigma c pp in
                assert_bool (name ^ ": no box") (n > 0)))))
      (cases ()))
    options

let log_out_ch = open_log_out_ch __FILE__

(* run after the cases: each form of tag is met *)
let forms_test = mk_test "every form of tag is met" (TestCase (fun () ->
    List.iter (fun form ->
        let names, n = Option.default ([], 0) (Hashtbl.find_opt forms_met form) in
        Printf.fprintf log_out_ch "%s: %d tags, in %s\n" (form_name form) n
          (String.concat " " (List.sort_uniq compare names));
        assert_bool (form_name form ^ " never met") (n > 0))
      [Root; One_index; Several_indices]))

let () = run_tests __FILE__ log_out_ch (tests @ [forms_test])
