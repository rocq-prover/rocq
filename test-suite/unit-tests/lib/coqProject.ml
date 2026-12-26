open OUnit
open Utest
open CoqProject_file

let tests = ref []
let add_test name test = tests := (mk_test name (TestCase test)) :: !tests

let sourced_file x = { thing = x; source = ProjectFile }

(* Implicit argument for `read_project_file` *)
let warning_fn _ = ()

let t () =
  let project_file_contents = "" in
  bracket_tmpfile
  (fun (project_file_path, project_file_channel) ->
    output_string project_file_channel project_file_contents;
    flush project_file_channel;
    let expected : unit project = {
      project_file = Some project_file_path;
      makefile = None;
      native_compiler = None;
      rocq_package = None;
      package_version = None;
      package_description = None;
      legacy_support = false;
      warn_missing_rocq_package = true;
      docroot = None;

      files = [];
      cmd_line_files = [];
      meta_file = Absent;

      ml_includes = [];
      r_includes = [];
      q_includes = [];
      packages = [];
      ocaml_packages = ["rocq-runtime.plugins.ltac"];
      extra_args = [];
      defs = [];

      extra_data = ();
    } in
    assert_equal expected (read_project_file ~warning_fn project_file_path)
  ) ()
let _ = add_test "empty file" t

let t () =
  let project_file_contents = "-arg \"-w default\" -arg -w -arg foo -arg \"-set 'Default Goal Selector=!'\"" in
  bracket_tmpfile
  (fun (project_file_path, project_file_channel) ->
    output_string project_file_channel project_file_contents;
    flush project_file_channel;
    let expected : unit project = {
      project_file = Some project_file_path;
      makefile = None;
      native_compiler = None;
      rocq_package = None;
      package_version = None;
      package_description = None;
      legacy_support = false;
      warn_missing_rocq_package = true;
      docroot = None;

      files = [];
      cmd_line_files = [];
      meta_file = Absent;

      ml_includes = [];
      r_includes = [];
      q_includes = [];
      packages = [];
      ocaml_packages = ["rocq-runtime.plugins.ltac"];
      extra_args = List.map sourced_file ["-w"; "default"; "-w"; "foo"; "-set"; "Default Goal Selector=!"];
      defs = [];

      extra_data = ();
    } in
    assert_equal expected (read_project_file ~warning_fn project_file_path)
  ) ()
let _ = add_test "-arg separation" t

let t () =
  let project_file_contents = "--no-rocq-package-warning" in
  bracket_tmpfile
  (fun (project_file_path, project_file_channel) ->
    output_string project_file_channel project_file_contents;
    flush project_file_channel;
    let project = read_project_file ~warning_fn project_file_path in
    assert_equal false project.warn_missing_rocq_package
  ) ()
let _ = add_test "disable missing --rocq-package warning" t

let t () =
  let project_file_contents =
    "-ocaml-package dep1 -ocaml-package dep2"
  in
  bracket_tmpfile
  (fun (project_file_path, project_file_channel) ->
    output_string project_file_channel project_file_contents;
    flush project_file_channel;
    let project = read_project_file ~warning_fn project_file_path in
    assert_equal ["rocq-runtime.vernac"; "dep1"; "dep2"] project.ocaml_packages
  ) ()
let _ = add_test "-ocaml-package" t

let t () =
  let project =
    cmdline_args_to_project ~warning_fn ~curdir:Filename.current_dir_name
      ~parse_extra:(fun _ _ () -> None) () ["-ocaml-package"; "foo"]
  in
  assert_equal ["rocq-runtime.vernac"; "foo"] project.ocaml_packages
let _ = add_test "-ocaml-package on command line" t

let _ = run_tests __FILE__ (open_log_out_ch __FILE__) (List.rev !tests)
