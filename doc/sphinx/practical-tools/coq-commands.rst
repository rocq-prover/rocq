.. _therocqcommands:

The Rocq Prover commands
========================

There are several Rocq commands:

+ ``rocqide``: a graphical integrated development environment, described
  :ref:`here <coqintegrateddevelopmentenvironment>`.  In addition, there are
  several other IDEs such as Proof General, vsCoq and Coqtail that are not
  included with the Coq installation.
+ ``rocq``: the main entry point for the Rocq prover
+ ``rocq find``: queries installed Rocq packages and prints their load-path information
+ ``rocqchk``: the Rocq checker (validation of compiled libraries) (also available through ``rocq check``)

Many of the parameters to start these tools are shared and are described below.
Passing the `-help` option on the command line will print a summary of the
available command line parameters.  There are also man pages for each of these,
but they are probably less current than `-help` or this document.

.. _interactive-use:

Interactive use (rocq repl)
---------------------------

The Rocq toplevel (or read-eval-print-loop) is run
by the command ``rocq repl`` (equivalently, `rocq top`).

There is also a byte-code toplevel `rocq repl-with-drop` based on an OCaml toplevel.
You can switch to the OCaml toplevel with the command ``Drop.``,
and come back to the Rocq toplevel with the command ``#go;;``.

.. flag:: Rocqtop Exit On Error

   This :term:`flag`, off by default, causes `rocq top` to exit with status code
   ``1`` if a command produces an error instead of recovering from it.

Batch compilation (rocq compile)
--------------------------------

The ``rocq compile`` (equivalently, `rocq c`) command compiles
a Rocq proof script file with a ".v" suffix
to create a compiled file with a ".vo" suffix.  (See :ref:`compiled-files`.)
The last component of the filename must be a valid Rocq identifier as described in
:ref:`lexical-conventions`; it should contain only letters, digits or
underscores (_) with a ".v" suffix on the final component.
For example ``/bar/foo/toto.v`` is valid, but ``/bar/foo/to-to.v`` is not.

.. warn:: File @string has been implicitly expanded to @string.v
   :name: file-no-extension

   `rocq c /path/foo` is interpreted as `rocq c /path/foo.v`.

We recommend specifying a :term:`logical path` (which is also the module name)
with the `-R` or the `-Q` options.
Generally we recommend using utilities such as `make` (using `rocq makefile`
to generate the `Makefile`) or `dune` to build Rocq projects.
See :ref:`rocq_makefile` and :ref:`building_dune`.

.. example:: Compiling and loading a single file

   If `foo.v` is in Rocq's current directory, you can use `rocq c foo.v`
   to compile it and then `Require foo.` in your script.  But this
   doesn't scale well for larger projects.

   Generally it's better to define a new module:
   To compile `foo.v` as part of a module `Mod1` that is rooted
   at `.` (i.e. the directory containing `foo.v`), run `rocq c -Q . Mod1 foo.v`.

   To make the module available in `RocqIDE`, include the following line in the
   `_CoqProject` file (see :ref:`rocq_makefile`) in the directory from which you
   start `RocqIDE` or give it as an argument to the ``rocqide`` command.
   *<PATH>* is the pathname of the directory containing the module,
   which can be an absolute path or relative to Rocq's current directory.  For now,
   you must close and reload a named script file for `RocqIDE` to pick up the change,
   or restart `RocqIDE`.
   The project file name is configurable in `Edit / Preferences / Project`.

      .. rocqdoc::
         -R <PATH> Mod1

.. _rocqfind:

Rocq package lookup (rocq find)
-------------------------------

The ``rocq find`` command queries Rocq packages installed through
OCamlfind.  A Rocq package is an OCamlfind package whose ``META`` file
contains a ``rocqpath`` field; this field gives the Rocq logical path
provided by the package.  Package names passed to ``rocq find`` are
OCamlfind package names, not Rocq logical paths.  Its command-line syntax is
``rocq find [-Q] [-I] [package ...]``.

With no package argument, ``rocq find`` lists all installed Rocq packages.
With one or more package arguments, it lists those packages and their
transitive dependencies.  Its default output contains one line per Rocq
theory package, with the physical theory directory followed by the logical
path, for example::

   $ rocq find rocq-stdlib
   /path/to/lib/rocq-stdlib/rocq.d Stdlib

The ``-Q`` and ``-I`` options make ``rocq find`` print command-line
arguments instead.  ``-Q`` prints the load-path bindings for Rocq theory
packages, and ``-I`` prints OCaml include path arguments for OCamlfind
packages needed by the requested packages, such as plugin dependencies.
They can be combined::

   $ rocq find -Q -I my-package
   -Q '/path/to/lib/my-package/rocq.d' MyPackage
   -I '/path/to/lib/my-package'

For direct invocation of Rocq tools, the ``-package`` option is usually
more convenient; see :ref:`command-line-options`.  ``rocq find`` is useful
for inspecting an installation and for build systems that need to obtain
explicit ``-Q`` and ``-I`` arguments.

See :ref:`rocq_package_layout` for the installation layout assumed by
``rocq find``.

.. _system_config:

System configuration
--------------------

Running `rocq` (or the `coq` compatibility commands) will fail if it
cannot find certain expected files (except for subcommands like
`rocq wc` which do not need to find anything).

The files are searched according to Rocq's build time configuration,
the location of the `rocq` executable and the available command line
arguments and environment variables.

.. note::

   If `configure` is not explicitly called, it is equivalent to
   `configure -relocatable`.

Let `$root` be the parent directory of the directory of the `rocq`
executable (typically `rocq` is `$root/bin/rocq`, or
`$root\\bin\\rocq.exe` on Windows).

Let `$libdirconf` be the value passed to `configure -libdir`, or
`coq/lib` if `libdir` was not used.

Let `$libdir` be

- if the `coqlib` command line argument was used, its value

- otherwise, if the `ROCQLIB` environment variable is defined, its value

- otherwise, if the deprecated `COQLIB` environment variable is defined, its value

- otherwise, if `$libdirconf` is absolute, its value

- otherwise, if `$root/$libdirconf/theories/Init/Prelude.vo` exists or
  Rocq was configured with `-relocatable`, `$root/$libdirconf`

- otherwise, if Rocq was configured with `-prefix $prefix`, `$prefix/$libdirconf`
  (if the user gave a relative `$prefix`, it is turned into an absolute
  path based on the working directory of the `configure` invocation)

.. note::

   Rocq must be configured with either `-prefix` or `-relocatable`.

   If `$libdirconf` is relative, and `-prefix` was used, usually either
   `$root/$libdirconf/theories/Init/Prelude.vo` does not exist so we
   use `$prefix/$libdirconf`, or it is the same as `$prefix/$libdirconf`.
   If `-relocatable` was used we only have `$root/$libdirconf`.

.. exn:: The path for Rocq libraries is wrong.

   Unless `-boot` was passed, Rocq fails with this error if
   `$libdir/theories/Init/Prelude.vo` does not exist.

Unless `-boot` was passed, Rocq acts as though `-R $libdir/theories
Corelib -Q $libdir/user-contrib ""` was passed.

Let `$runtimelib` be

- if the `ROCQRUNTIMELIB` environment variable is defined, its value

- otherwise, if the deprecated `COQCORELIB` environment variable is defined, its value

- otherwise, `$libdir/../rocq-runtime`

.. exn:: The path for Rocq plugins is wrong.

   Unless `-boot` was passed, Rocq fails with this error if
   `$runtimelib/plugins` does not exist.

If `-boot` was not passed, Rocq will add `$runtimelib/..` to the
OCamlfind search path (as though `-I $runtimelib/..` was passed).

If `-boot` was not passed and no `-nI` argument was passed, Rocq will
also add an implicit `-nI $runtimelib/kernel` for :tacn:`native_compute`
(so if you use `-boot` and native compute you must use `-nI`).

Then, regardless of `-boot`, Rocq will search for OCamlfind package `rocq-runtime`.

.. exn:: Could not find package rocq-runtime.

   Rocq fails with this error if OCamlfind package `rocq-runtime` could not be found.

.. warn:: Command line options -boot and -coqlib are incompatible, ignored -coqlib.
   :name: boot-ignored-coqlib
   :undocumented:

.. warn:: Deprecated environment variable COQ..., use ROCQ... instead.
   :name: deprecated-coq-env-var

   Old names such as `COQLIB` are deprecated aliases of new names such as `ROCQLIB`.

Customization at launch time
---------------------------------

Command parameters
------------------

There are 3 mechanisms for passing parameters to Rocq commands.
In order of importance they are:

- :ref:`command line options <command-line-options>`,
- :ref:`environment variables <customization-by-environment-variables>` and
- the `coqrc` start up script

`coqrc` start up script
~~~~~~~~~~~~~~~~~~~~~~~

When Rocq is launched, it can implicitly prepend a startup script to any document
it reads, whether it is an interactive session or a file to compile.
The startup script can come from a configuration directory or it can be
specified on the command line.

Coq uses the first file found in this list as the startup script:

- ``$XDG_CONFIG_HOME/coqrc.<VERSION>``
- ``$XDG_CONFIG_HOME/coqrc``
- ``$HOME/.coqrc.<VERSION>``
- ``$HOME/.coqrc``

where ``$XDG_CONFIG_HOME`` is an environment variable.  ``$HOME`` is the user's
home directory.  ``<VERSION>`` is the version of Rocq (as shown by `rocq --version`,
for example).

``-init-file file`` on the command line uses the specified file instead of a startup
script from a configuration directory.  ``-q`` prevents the use of a startup script.

.. _customization-by-environment-variables:

Environment variables
~~~~~~~~~~~~~~~~~~~~~

``$ROCQPATH`` can be used to specify the :term:`load path`. It is a list of directories separated by
``:`` (``;`` on Windows). Coq will also honor ``$XDG_DATA_HOME`` and
``$XDG_DATA_DIRS`` (see Section :ref:`logical-paths-load-path`).
The added loadpaths are considered installed, see :cmd:`Print LoadPath`.

.. TODO PR: Correct ref above?

Makefiles generated by `rocq makefile` call other Rocq commands. In this case, they look for
the commands in directory specified by ``$COQBIN``. If this variable is
not set, they look for the commands in the executable path.

.. _ROCQ_COLORS:

``$ROCQ_COLORS`` can be used to specify the set
of colors used by ``rocq repl`` to highlight its output. It uses the same
syntax as the ``$LS_COLORS`` variable from GNU’s ls, that is, a colon-separated
list of assignments of the form :n:`name={*; attr}` where
``name`` is the name of the corresponding highlight tag and each ``attr`` is an
ANSI escape code. The list of highlight tags can be retrieved with the
``-list-tags`` command-line option of ``rocq repl``.

The string uses ANSI escape codes to represent attributes.  For example:

        ``export ROCQ_COLORS=”diff.added=4;48;2;0;0;240:diff.removed=41”``

sets the highlights for added text in diffs to underlined (the 4) with a background RGB
color (0, 0, 240) and for removed text in diffs to a red background.
Note that if you specify ``ROCQ_COLORS``, the predefined attributes are ignored.

.. _ROCQ_TIME_FILE:

If ``$ROCQ_TIME_FILE`` is set to a non-empty value and the
``-time-file`` option is not passed, ``rocq compile`` outputs timing
information for each command of :n:`file.v` to :n:`file.v.timing`, as
``rocq makefile`` does with ``TIMING=1``. This is useful to get timing
information from build systems which do not allow passing per-file
options, such as Dune.

.. _ROCQ_PROFILE_FILE:

Similarly, if ``$ROCQ_PROFILE_FILE`` is set to a non-empty value and
the ``-profile`` option is not passed, ``rocq compile`` outputs
:ref:`profiling` information to :n:`file.vo.prof.json` (where
:n:`file.vo` is the output file), as ``rocq makefile`` does with
``PROFILING=1`` (except that the file is not compressed).

.. _OCAMLRUNPARAM:

``$OCAMLRUNPARAM``, described
`here <https://caml.inria.fr/pub/docs/manual-ocaml/runtime.html#s:ocamlrun-options>`_,
can be used to specify certain runtime and memory usage parameters.  In most cases,
experimenting with these settings will likely not cause a significant performance difference
and should be harmless.

If the variable is not set, Rocq uses the
`default values <https://caml.inria.fr/pub/docs/manual-ocaml/libref/Gc.html#TYPEcontrol>`_,
except that ``space_overhead`` is set to 120 and ``minor_heap_size`` is set to 32Mwords
(256MB with 64-bit executables or 128MB with 32-bit executables).

.. todo: Using the same text "here" for both of the links in the last 2 paragraphs generates
   an incorrect warning: coq-commands.rst:4: WARNING: Duplicate explicit target name: "here".
   The warning doesn't even have the right line number. :-(

.. todo how about ROCQLIB, ROCQRUNTIMELIB, DOCDIR

.. _ROCQ_PROFILE_COMPONENTS:

`$ROCQ_PROFILE_COMPONENTS` Specifies which components produce events when using the
:ref:`profiling` system. It is a comma separated list of
component names, possibly prefixed by `-` to negate it.

If the variable is not set, all components produce events.
If it starts with `-`, all components not in the list produce events.
Otherwise only components in the list produce events.

Component names are internally defined, but `command` which corresponds to
the interpretation of one command is particularly notable.

.. warn:: Environment variable PATH not set
   :name: PATH-not-found

   This warning may be produced when looking for an executable in `$PATH`
   (currently only `csdp` for micromega is searched for this way).

.. _command-line-options:

Command line options
~~~~~~~~~~~~~~~~~~~~

The following command-line options are recognized by the commands ``rocq compile``
and ``rocq repl``, unless stated otherwise:

- :n:`-I directory`, :n:`-include directory`: Add physical path *directory*
  to the OCaml loadpath, which is needed to load OCaml object code files
  (``.cmo`` or ``.cmxs``).  Subdirectories are not included.
  See the command :cmd:`Declare ML Module`.

  Directories added with ``-I`` are searched after the current directory,
  in the order in which they were given on the command line

.. TODO PR: is that right about Declare ML Module? it's not a directory like -I

  .. seealso::

     The :cmd:`Declare ML Module` command.

.. _-Q-option:

- :n:`-Q directory dirpath`: Makes the `.vo` files in a :term:`package` available for
  loading with the :cmd:`Require` command by adding new entries to the :term:`load path`.
  The entries map the
  :term:`logical path` *dirpath* to the physical path *directory*.  Then Rocq
  recursively adds load path entries for subdirectories.  For example, `-Q . Lib`
  may add the logical path `Lib.SubDir.File`, which maps to the file
  `./SubDir/File.vo`.

  Only subdirectories and files that follow the lexical conventions for
  :n:`@ident`\s are included.  Subdirectories named ``CVS`` or
  ``_darcs`` are excluded. Some operating systems or file systems are
  more restrictive.  For example, Linux’s ext4 file system limits filenames
  to 255 bytes.  The
  default on NTFS (Windows) and HFS+ (MacOS X) file systems is to
  disallow two files in the same directory with names that differ only in their
  case.

  Loading files from packages made available with `-Q` must include
  the :term:`logical name` of the package in `From` clause of the :cmd:`Require`
  command *or* provide a fully qualified name.

  The added loadpath is considered local, see :cmd:`Print LoadPath`.

  .. why do we have 2 warnings for the same thing (cannot-open)?

  .. warn:: Cannot open directory ...
     :name: cannot-open-dir
     :undocumented:

  .. warn:: Cannot open ...
     :name: cannot-open-path
     :undocumented:

  .. warn:: Directory ... cannot be used as a Rocq identifier (skipped)
     :name: cannot-use-directory
     :undocumented:

  .. warn:: @string was previously bound to @qualid; it is remapped to @qualid
     :name: overriding-logical-loadpath

     This warning is produced when there are overlapping `-Q` (e.g.
     `-Q /path X -Q /path/subpath Y` remaps `/path/subpath` from `X.subpath` to `Y`).

- :n:`-R directory dirpath`: Similar to :n:`-Q directory dirpath`, but allows using
  :cmd:`Require` with a partially qualified name (i.e. without a `From` clause).

- :n:`-package dependency`: automatically adds the necessary `-Q` and `-I`
  arguments to be able to work with the Rocq package *dependency* (defined in
  terms of an ``ocamlfind`` package) and its transitive dependencies.  See
  :ref:`rocqfind` and :ref:`rocq_package_layout`.

- :n:`-top dirpath`: Set the logical module name to :n:`@dirpath` for the
  `rocq repl` interactive session. If no module name is specified,
  `rocq repl` will default to ``Top``. `rocq compile` does not accept this option
  because the logical module name is inferred from the name of
  the input file and the corresponding `-R` / `-Q` options.
- :n:`-exclude-dir directory`: Exclude any subdirectory named *directory*
  while processing options such as -R and -Q. By default, only the
  conventional version control management directories named ``CVS``
  and ``_darcs`` are excluded.
- :n:`-nois`, :n:`-noinit`: Start from an empty state instead of loading the `Init.Prelude`
  module.
- :n:`-boot`: don't automatically setup Corelib and ocamlfind paths (see :ref:`system_config`)
- :n:`-init-file file`: Load *file* as the resource file instead of
  loading the default resource file from the standard configuration
  directories.
- :n:`-q`: Do not to load the default resource file.
- :n:`-l file`, :n:`-load-vernac-source file`: Load and execute the Rocq
  script from *file.v*.
- :n:`-require @qualid`: Load Rocq compiled library :n:`@qualid`.
  This is equivalent to running :cmd:`Require` :n:`@qualid`
  (note: the short form :n:`-r @qualid` is intentionally not provided to
  prevent the risk of collision with `-R`).

  .. _interleave-command-line:

  .. note::

     Note that the relative order of this command-line option and its
     variants (`-ri`, `-re`, `-rfrom`, `-refrom`, `-rifrom`)  and of the `-set` and
     `-unset` options matters since the various :cmd:`Require`,
     :cmd:`Require Import`, :cmd:`Require Export`, :cmd:`Set` and
     :cmd:`Unset` commands will be executed in the order specified on
     the command-line.

- :n:`-ri @qualid`, :n:`-require-import @qualid`: Load Rocq compiled library :n:`@qualid` and import it.
  This is equivalent to running :cmd:`Require Import` :n:`@qualid`.
  See the :ref:`note above <interleave-command-line>` regarding the order
  of command-line options.
- :n:`-re @qualid`, :n:`-require-export @qualid`: Load Rocq compiled library :n:`@qualid` and transitively import it.
  This is equivalent to running :cmd:`Require Export` :n:`@qualid`.
  See the :ref:`note above <interleave-command-line>` regarding the order
  of command-line options.
- :n:`-rfrom dirpath @qualid`, :n:`-require-from dirpath @qualid`: Load Rocq compiled library :n:`@qualid`.
  This is equivalent to running :cmd:`From <From … Require>`
  :n:`@dirpath` :cmd:`Require <From … Require>` :n:`@qualid`.
  See the :ref:`note above <interleave-command-line>` regarding the order
  of command-line options.
- :n:`-rifrom dirpath @qualid`, :n:`-require-import-from dirpath @qualid`:
  Load Rocq compiled library :n:`@qualid` and import it.  This is
  equivalent to running :cmd:`From <From … Require>` :n:`@dirpath`
  :cmd:`Require Import <From … Require>` :n:`@qualid`.  See the
  :ref:`note above <interleave-command-line>` regarding the order of
  command-line options.
- :n:`-refrom dirpath @qualid`, :n:`-require-export-from dirpath @qualid`:
  Load Rocq compiled library :n:`@qualid` and transitively import it.
  This is equivalent to running :cmd:`From <From … Require>`
  :n:`@dirpath` :cmd:`Require Export <From … Require>` :n:`@qualid`.
  See the :ref:`note above <interleave-command-line>` regarding the
  order of command-line options.
- :n:`-load-vernac-object @qualid`: Obsolete synonym of :n:`-require @qualid`.
- :n:`-batch`: Exit just after argument parsing. Available for ``rocq repl`` only.
- :n:`-bytecode-compiler {| yes | no }` Enable the :tacn:`vm_compute` reduction machine
  and precompilation to bytecode (stored inside `.vo` files).

  .. warn:: Bytecode compiler ies disabled, -bytecode-compiler option ignored.
     :name: bytecode-compiler-disabled
     :undocumented:

- :n:`-native-compiler {| yes | no | ondemand }`: Enable the :tacn:`native_compute`
  reduction machine and precompilation to ``.cmxs`` files for future use
  by :tacn:`native_compute`.
  Setting ``yes`` enables :tacn:`native_compute`; it also causes Rocq
  to precompile the native code for future use; all dependencies need
  to have been precompiled beforehand. Setting ``no`` disables
  :tacn:`native_compute` which defaults back to :tacn:`vm_compute`; no files are precompiled.
  Setting ``ondemand`` enables :tacn:`native_compute`
  but disables precompilation; all missing dependencies will be recompiled
  every time :tacn:`native_compute` is called.

  .. _native-compiler-options:

  .. warn:: The native-compiler option is deprecated.
     :name: deprecated-native-compiler-option

     .. deprecated:: 8.14

     This flag has been deprecated in favor of calling :ref:`rocq native-precompile <rocqnative>`. The
     toolchain has been adapted to transparently rely on the latter, so if you
     use :ref:`rocq_makefile` there is nothing to do. Otherwise you should
     substitute calls to `rocq c -native-compiler yes` to calls to `rocq compile` followed
     by `rocq native-precompile` on the resulting `vo` file.

  .. warn:: Native compiler is disabled.
     :name: native-compiler-disabled
     :undocumented:

  .. versionchanged:: 8.13

     The default value is set at configure time,
     ``-config`` can be used to retrieve it.
     All this can be summarized in the following table:

  .. list-table::
     :header-rows: 1

     * - ``configure``
       - ``rocq compile``
       - ``native_compute``
       - outcome
       - requirements
     * - yes
       - yes (default)
       - native_compute
       - ``.cmxs``
       - ``.cmxs`` of deps
     * - yes
       - no
       - vm_compute
       - none
       - none
     * - yes
       - ondemand
       - native_compute
       - none
       - none
     * - no
       - yes, no, ondemand
       - vm_compute
       - none
       - none
     * - ondemand
       - yes
       - native_compute
       - ``.cmxs``
       - ``.cmxs`` of deps
     * - ondemand
       - no
       - vm_compute
       - none
       - none
     * - ondemand
       - ondemand (default)
       - native_compute
       - none
       - none

- :n:`-native-output-dir dir`: Set the directory in which to put the aforementioned
  ``.cmxs`` for :tacn:`native_compute`. Defaults to ``.coq-native``.
- :n:`-output-directory dir`, :n:`-output-dir dir`: Sets the output directory for commands that
  write output to files, such as :ref:`extraction` commands, :cmd:`Redirect` and :cmd:`Print Universes`.

  .. warn:: Output directoty is unset, using @string.
     :name: default-output-directory
     :undocumented:

- :n:`-vos`: Indicate Rocq to skip the processing of opaque proofs
  (i.e., proofs ending with :cmd:`Qed` or :cmd:`Admitted`), output a ``.vos`` files
  instead of a ``.vo`` file, and to load ``.vos`` files instead of ``.vo`` files
  when interpreting :cmd:`Require` commands.
- :n:`-vok`: Indicate Rocq to check a file completely, to load ``.vos`` files instead
  of ``.vo`` files when interpreting :cmd:`Require` commands. No ``.vo`` file is written.
- :n:`-w {| all | none | w₁,…,wₙ }`: Configure the display of warnings. This
  option expects all, none or a comma-separated list of warning names or
  categories (see Section :ref:`controlling-display`).
- :n:`-color {| on | off | auto }`:  Enable or disable color output.
  Default is auto, meaning color is shown only if
  the output channel supports ANSI escape sequences.
- :n:`-diffs {| on | off | removed }`: *Rocq repl only*.  Controls highlighting of differences
  between proof steps.  ``on`` highlights added tokens, ``removed`` highlights both added and
  removed tokens.  Requires that ``-color`` is enabled.  (see Section
  :ref:`showing_diffs`).
- :n:`-beautify`: Pretty-print each command to *file.beautified* when
  compiling *file.v*. Very buggy.
- :n:`-emacs`, :n:`-ide-slave`: Start a special toplevel to communicate with a
  specific IDE.
- :n:`-impredicative-set`: Change the logical theory of Rocq by declaring the
  sort :g:`Set` impredicative.

  .. warning::

     This is known to be inconsistent with some standard axioms of
     classical mathematics such as the functional axiom of choice or
     the principle of description.
- :n:`-type-in-type`: Collapse the universe hierarchy of Rocq.

  .. warning:: This makes the logic inconsistent.
- :n:`-mangle-names @ident`: *Experimental.* Do not depend on this option. Replace
  Rocq's auto-generated name scheme with names of the form *ident0*, *ident1*,
  etc. Within Rocq, the :flag:`Mangle Names` flag turns this behavior on,
  and the :opt:`Mangle Names Prefix` option sets the prefix to use. This feature
  is intended to be used as a linter for developments that want to be robust to
  changes in the auto-generated name scheme. The options are provided to
  facilitate tracking down problems.
- :n:`-set string`: Enable flags and set options. *string* should be
   :n:`@setting_name=value`, the value is interpreted according to the
   type of the option. For flags :n:`@setting_name` is equivalent to
   :n:`@setting_name=true`. For instance ``-set "Universe Polymorphism"``
   will enable :flag:`Universe Polymorphism`. Note that the quotes are
   shell syntax, Rocq does not see them.
   See the :ref:`note above <interleave-command-line>` regarding the order
   of command-line options.
- :n:`-unset string`: As ``-set`` but used to disable options and flags.
  *string* must be :n:`"@setting_name"`.
  See the :ref:`note above <interleave-command-line>` regarding the order
  of command-line options.
- :n:`-compat version`: same as ``-compat-from Stdlib Rocq<version>``
  (or ``Rocq`` when version is ``8.*``)
- :n:`-compat-from root library`: Loads a file that sets a few options to maintain
  partial backward-compatibility with a previous version. This is
  equivalent to ``-require-import-from <root> <library>``
  except that a non existing file only produces a warning (so that the option can
  be uniformly used on older versions that didn't offer the compat file yet).
  Note that the :ref:`explanations above
  <interleave-command-line>` regarding the order of command-line
  options apply, and this could be relevant if you are resetting some
  of the compatibility options.

  .. warn:: Did not find compatibility module ... with prefix ...
     :name: compatibility-module-not-found
     :undocumented:

- :n:`-dump-glob file`: Dump references for global names in file *file*
  (to be used by rocq doc, see :ref:`rocqdoc`). By default, if *file.v* is being
  compiled, *file.glob* is used.
- :n:`-no-glob`: Disable the dumping of references for global names.
- :n:`-image file`: Deprecated noop.
- :n:`-bindir directory`: Set the directory containing Rocq binaries to be
  used by ``rocq compile``. It is equivalent to doing export COQBIN= *directory*
  before launching ``rocq compile``.
- :n:`-where`: Print the location of Rocq’s standard library and exit.
- :n:`-config`: Print the locations of Rocq’s binaries, dependencies, and
  libraries, then exit.
- :n:`-filteropts`: Print the list of command line arguments that `rocq repl` has
  recognized as options and exit.
- :n:`-v`: Print Rocq’s version and exit.
- :n:`-list-tags`: Print the highlight tags known by Rocq as well as their
  currently associated color and exit.
- :n:`-h`, :n:`--help`: Print a short usage and exit.
- :n:`-time`: Output timing information for each command to standard output.
- :n:`-time-file file`: Output timing information for each command to the given file.
- :n:`-profile file`: Output :ref:`profiling` information to the given file.

.. _profiling:

Profiling
---------

Use the `rocq compile` command line argument `-profile` or the environment
variable `PROFILE` in `rocq makefile`, to generate profiling information in
`Google trace format <https://docs.google.com/document/d/1CvAClvFfyA5R-PhYUmn5OOQtYMH4h6I0nSsKchNAySU/edit>`.

The output gives the duration and event counts for the execution of
components of Rocq (for instance `process` for the whole file,
`command` for each command, `pretyping` for elaboration).

Environment variable :ref:`ROCQ_PROFILE_COMPONENTS <ROCQ_PROFILE_COMPONENTS>` can be used to filter
which components produce events. This may be needed to reduce the
size of the generated file.

The generated file can be visualized with
<https://ui.perfetto.dev> (which can directly load the `.gz`
compressed file produced by `rocq makefile`) or processed using any
JSON-capable system.

Events are annotated with additional information in the `args` field
(either on the beginning `B` or end `E` event):

- `major` and `minor` indicate how many major and minor words were allocated during the event.

- `subtimes` indicates how much time was spent in sub-components and
  how many times each subcomponent was profiled during the event
  (including subcomponents which do not appear in
  `ROCQ_PROFILE_COMPONENTS`).

- for the `command` event, `cmd` displays the precise location of the
  command and a compressed representation of it (like the `-time` header),
  and `line` is the start line of the command.

.. _compiled-interfaces:

Compiled interfaces (produced using ``-vos``)
----------------------------------------------

Compiled interfaces help saving time while developing Rocq formalizations,
by compiling the formal statements exported by a library independently of
the proofs that it contains.

   .. warning::

      Compiled interfaces should only be used for development purposes.
      At the end of the day, one still needs to proof check all files
      by producing standard ``.vo`` files. (Technically, when using ``-vos``,
      fewer universe constraints are collected.)
      Moreover, this feature is still experimental, it may be subject to
      change without prior notice.

**Principle.**

The compilation using ``rocq c -vos foo.v`` produces a file called ``foo.vos``,
which is similar to ``foo.vo`` except that all opaque proofs are skipped in
the compilation process.

The compilation using ``rocq c -vok foo.v`` checks that the file ``foo.v``
correctly compiles, including all its opaque proofs.

When compiling a file ``bar.v`` that depends on ``foo.v`` (for example via
a ``Require Foo.`` command), if the compilation command is ``rocq c -vos bar.v``
or ``rocq c -vok bar.v``, then the file ``foo.vos`` gets loaded (instead of
``foo.vo``). A special case is if file ``foo.vos`` exists and has empty
contents, and ``foo.vo`` exists, then ``foo.vo`` is loaded.

Empty `.vos` and `.vok` files are created by the `.vo` targets of
`rocq makefile`, and an empty `.vok` by the `.vok` targets of `rocq
makefile`.

Appart from the aforementioned case where ``foo.vo`` can be loaded in place
of ``foo.vos``, in general the ``.vos`` and ``.vok`` files live totally
independently from the ``.vo`` files.

**Dependencies generated by ``rocq makefile``.**

The files ``foo.vos`` and ``foo.vok`` both depend on ``foo.v``.

Furthermore, if a file ``foo.v`` requires ``bar.v``, then ``foo.vos``
and ``foo.vok`` also depend on ``bar.vos``.

Note, however, that ``foo.vok`` does not depend on ``bar.vok``.
Hence, as detailed further, parallel compilation of proofs is possible.

In addition, ``rocq makefile`` generates for a file ``foo.v`` a target
``foo.required_vos`` which depends on the list of ``.vos`` files that
``foo.vos`` depends upon (excluding ``foo.vos`` itself). As explained
next, the purpose of this target is to be able to request the minimal
working state for editing interactively the file ``foo.v``.

.. warning::

   When writing a custom build system, be aware that ``rocq dep`` only
   produces dependencies related to ``.vos`` and ``.vok`` if the
   ``-vos`` command line flag is passed. This is to maintain
   compatibility with dune (see `ocaml/dune#2642 on github
   <https://github.com/ocaml/dune/issues/2842>`_).

**Typical compilation of a set of file using a build system.**

Assume a file ``foo.v`` that depends on two files ``f1.v`` and ``f2.v``. The
command ``make foo.required_vos`` will compile ``f1.v`` and ``f2.v`` using
the option ``-vos`` to skip the proofs, producing ``f1.vos`` and ``f2.vos``.
At this point, one is ready to work interactively on the file ``foo.v``, even
though it was never needed to compile the proofs involved in the files ``f1.v``
and ``f2.v``.

Assume a set of files ``f1.v ... fn.v`` with linear dependencies. The command
``make vos`` enables compiling the statements (i.e. excluding the proofs) in all
the files. Next, ``make -j vok`` enables compiling all the proofs in parallel.
Thus, calling ``make -j vok`` directly enables taking advantage of a maximal
amount of parallelism during the compilation of the set of files.

Note that this comes at the cost of parsing and typechecking all definitions
twice, once for the ``.vos`` file and once for the ``.vok`` file. However, if
files contain nontrivial proofs, or if the files have many linear chains of
dependencies, or if one has many cores available, compilation should be faster
overall.

**Need for Proof using**

When a theorem is in a section, typechecking the statement of the theorem
may be insufficient to deduce the type of the statement at the end
of the section. For example, the proof of the theorem may make use of section
variables or section hypotheses that are not mentioned in the statement of the
theorem.

For this reason, proofs in sections should begin with :cmd:`Proof using`
instead of :cmd:`Proof`.  The `using` clause should give
the names of the section variables that are required for the proof
that are not involved in the typechecking of the statement. See :flag:`Suggest Proof Using`.
(Note it's fine to use ``Proof using.`` instead of ``Proof.`` for proofs that are not
in a section.)

When using ``-vos``, proofs in sections with :cmd:`Proof using` are skipped.  Proofs
in sections without :cmd:`Proof using` are fully processed (much slower).

**Interaction with standard compilation**

When compiling a file ``foo.v`` using ``rocq compile`` invoked through
the makefile generated by `rocq makefile` for a `.vo` target, an empty
file ``foo.vos`` and an empty file ``foo.vok`` are created in addition
to the regular output file ``foo.vo``. If ``rocq compile`` is
subsequently invoked on some other file ``bar.v`` using option
``-vos`` or ``-vok``, and that ``bar.v`` requires ``foo.v``, if Rocq
finds an empty file ``foo.vos``, then it will load ``foo.vo`` instead
of ``foo.vos``.

The purpose of this feature is to allow users to benefit from the ``-vos``
option even if they depend on libraries that were compiled in the traditional
manner (i.e., never compiled using the ``-vos`` option).

.. _rocqchk:

Compiled libraries checker (rocqchk)
----------------------------------------

The ``rocqchk`` command takes a list of library paths as argument, described either
by their logical name or by their physical filename, which must end in ``.vo``. The
corresponding compiled libraries (``.vo`` files) are searched in the path,
recursively processing the libraries they depend on. The content of all these
libraries is then type checked. The effect of ``rocqchk`` is only to return with
normal exit code in case of success, and with positive exit code if an error has
been found. Error messages are not deemed to help the user understand what is
wrong. In the current version, it does not modify the compiled libraries to mark
them as successfully checked.

Note that non-logical information is not checked. By logical
information, we mean the type and optional :term:`body` associated with names.
It excludes for instance anything related to the concrete syntax of
objects (customized syntax rules, association between short and long
names), implicit arguments, etc.

This tool can be used for several purposes. One is to check that a
compiled library provided by a third-party has not been forged and
that loading it cannot introduce inconsistencies [#]_. Another point is
to get an even higher level of security. Since ``rocq repl`` can be extended
with custom tactics, possibly ill-typed code, it cannot be guaranteed
that the produced compiled libraries are correct. ``rocqchk`` is a
standalone verifier, and thus it cannot be tainted by such malicious
code.

Command-line options ``-Q``, ``-R``, ``-where`` and ``-impredicative-set`` are supported
by ``rocqchk`` and have the same meaning as for ``rocq repl``. As there is no notion of
relative paths in object files ``-Q`` and ``-R`` have exactly the same meaning.

- :n:`-norec module`: Check *module* but do not check its dependencies.
- :n:`-admit module`: Do not check *module* and any of its dependencies,
  unless explicitly required.
- :n:`-o`: At exit, print a summary about the context. List the names of all
  assumptions and variables (constants without a :term:`body`).
- :n:`-axiom-free`: Return a nonzero exit code for axioms (including admitted proofs),
  disabled safety checks, definitional UIP, or enabled rewrite rules. Axiom discovery
  uses the same analysis as ``-o`` without enabling its output. Kernel primitives
  and impredicative ``Set`` are accepted; ``-admit`` and ``-norec`` retain their trust
  assumptions. The default exit-status policy is unchanged.
- :n:`-silent`: Do not write progress information to the standard output.
- :n:`-statement-report file`: After checking, print a report on named
  constants, before the summary of ``-o``. Each line of *file* is a
  request ``name model trusted``, its tokens separated by single spaces:
  *name* is a label printed back as given, and *model* and *trusted* are
  fully qualified constant names as ``rocqchk`` prints them. *trusted* may
  be ``-`` or left out. Blank lines and lines starting with ``#`` are skipped;
  any other line, and any line with a tab or a carriage return, is an error,
  reported before any library is loaded. For each request, the report says
  whether ``Definition f := model`` (``Polymorphic`` when *trusted* is) is
  accepted in a module sealed by a signature that declares *trusted*'s type:
  ``match`` when the type of *model* is cumulative to the type of *trusted*
  under universe constraints consistent with the environment (a polymorphic
  *model* is taken at fresh universes against a monomorphic *trusted*, and
  against a polymorphic *trusted* its universe context must be *trusted*'s);
  ``mismatch`` when the types are not convertible; ``universes-differ`` when
  they need universe constraints that the environment or *trusted* refuses,
  when the universe contexts differ, and for every polymorphic *model* whose
  universe context has sort variables or constraints, because elaborating
  the definition can minimize those and the check does not replay it;
  ``not-requested`` with no *trusted*;
  ``model-missing`` or ``trusted-missing`` when a name is not in the
  environment. The verdict is about the two constants as the kernel stores
  them. Implicit arguments are elaboration data that the kernel never sees,
  so a *model* declared with maximal implicit arguments reads ``match``
  when its type is *trusted*'s; whether a bare alias ``Definition f :=
  model`` then elaborates depends on the context it is written in, which
  ``rocqchk`` does not see. It also lists the
  axioms and relaxed typing conditions that its selected proof witness reaches.
  A public declaration uses the environment; a bodyless public declaration
  uses its module implementation and then follows references in that
  implementation view. This prevents an independent signature proof from
  hiding a relaxed implementation proof. Integer, float and string literals
  and arrays also reach their registered primitive type.
  The report is printed between the lines ``STATEMENT REPORT`` and
  ``END STATEMENT REPORT``, one line per statement, axiom and condition:

  .. code-block:: text

     STATEMENT REPORT
     statement <name> <model> <trusted|-> <verdict> <axiom-count> <condition-count>
     axiom <name> <constant>
     flag <name> <condition> <object>
     END STATEMENT REPORT

  It does not change the exit status. If the report stops after its start
  line, it has no ``END STATEMENT REPORT`` line and the checker emits a
  warning. A program that reads the report must treat such a stream as no
  report, not as partial evidence.

Environment variable ``$ROCQLIB`` can be set to override the location of
the standard library.

The algorithm for deciding which modules are checked or admitted is
the following: assuming that ``rocqchk`` is called with argument ``M``, option
``-norec N``, and ``-admit A``. Let us write :math:`\overline{S}` for the
set of reflexive transitive dependencies of set :math:`S`. Then:

+ Modules :math:`C = \overline{M} \backslash \overline{A} \cup M \cup N` are loaded and type checked before being added
  to the context.
+ And :math:`M \cup N \backslash C` is the set of modules that are loaded and added to the
  context without type checking. Basic integrity checks (checksums) are
  nonetheless performed.

As a rule of thumb, -admit can be used to tell Rocq that some libraries
have already been checked. So ``rocqchk A B`` can be split in ``rocqchk A`` &&
``rocqchk B -admit A`` without type checking any definition twice. Of
course, the latter is slightly slower since it makes more disk access.
It is also less secure since an attacker might have replaced the
compiled library ``A`` after it has been read by the first command, but
before it has been read by the second command.

.. [#] Ill-formed non-logical information might for instance bind
  Corelib.Init.Logic.True to short name False, so apparently False is
  inhabited, but using fully qualified names, Corelib.Init.Logic.False will
  always refer to the absurd proposition, what we guarantee is that
  there is no proof of this latter constant.

.. warn:: @ident.vo has been found in [ ... ]; loading ...
   :name: ambiguous-file-name

   This warning is produced when `rocqchk` is called on a module by
   logical name and the file that name refers to is ambiguous.

   .. note::

      :cmd:`Require` handles ambiguity differently.

   .. weird warning, seems like it's not emitted when searching for dependencies
