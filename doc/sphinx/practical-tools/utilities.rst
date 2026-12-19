.. _utilities:

------------------------
 Building Rocq Projects
------------------------

.. _configuration_basics:

Rocq configuration basics
-------------------------

Describes the basics of Rocq configuration that affect
running and compiling Rocq scripts.  It recommends preferred ways to
install the Rocq Prover, manage installed packages and structure your project
directories for ease of use.

Installing the Rocq Prover and Rocq packages with opam
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

The easiest way to install the Rocq Prover is with the
`Rocq Platform <https://github.com/rocq-prover/platform>`_, which relies
on the `opam package manager <https://rocq-prover.org/using-opam>`_.

The Rocq platform installation process provides options to automatically install
some of the most frequently used packages at the
same time.  While there's currently no guarantee that user-developed packages
will compile on the current version of Rocq, all packages
that Rocq platform installs should compile without difficulty--this is part of
the Rocq platform release process.

Once you've installed Rocq, you can search for additional user-developed packages
from the `package list <https://rocq-prover.org/packages>`_ or other opam repositories.
These commands may be helpful:

- `opam list "rocq-*"` to see the list of available and installed packages
- `opam list "rocq-*" --installed` to see the list of installed packages
- `opam install <package name>` to install a package on your system.
- `opam update` as needed to update the list of available packages

For example, this command shows the installed packages with the package name,
its version and short description::

   $ opam list "rocq-*" --installed
   rocq-bignums               9.0.0          Bignums, the Rocq library of arbitrary large numbers

Note that packages marked `released` in the package list web page are more stable
than those marked `extra-dev`.  To install `extra-dev` packages,
first add the `coq-extra-dev` opam repository to your local opam installation
with this command::

  opam repo add coq-extra-dev https://rocq-prover.org/opam/extra-dev

While this is the easiest way to install packages, it is not the only way.

You will then need to find the :term:`logical name` used to refer to the package
in :cmd:`Require` commands.  There are a couple ways to do this:

- For packages using the Findlib-backed Rocq package layout, use
  :n:`rocq find <package-name>` to show the logical path provided by a package,
  or :n:`rocq find` to list all installed Rocq packages.  See :ref:`rocqfind`.

- If you installed with opam, use :n:`opam show --list-files rocq-bignums | head -n1` -
  the last component of the filename is the logical name (`Bignums`).

- On Linux, :n:`ls $(rocq c -where)/user-contrib` shows the logical names of
  legacy user-contributed packages.  You should be able to guess which one you
  need.

- Use the :cmd:`Print LoadPath` command when running Rocq, which shows the mapping
  from :term:`logical path`\s to directories.  Again, you should be able to guess.

Once you know the logical name of the package, use it to load compiled
files from the package with the :cmd:`Require` command.

A :gdef:`package` is an installable unit of Rocq code and metadata.  A
package is compiled from a source *project*, which may provide one or more
installed packages.  In the legacy installation scheme, the files of all
user-contributed packages are installed together under ``user-contrib``.  In the
Findlib-backed installation layout, a Rocq package is an OCamlfind package with
Rocq-specific metadata; commands such as ``rocq find`` and the ``-package``
option use these OCamlfind package names.  An opam package may provide one or
more such OCamlfind packages.

.. _rocq_package_layout:

Findlib-backed Rocq package layout
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Rocq packages can be installed using OCamlfind metadata.  This layout keeps the
files of each package under its own Findlib package directory instead of mixing
all user libraries under ``coq/user-contrib``.  It is the layout used by the
``-package`` command-line option (see :ref:`command-line-options`) and by
:ref:`rocqfind`.

A Rocq theory package is an OCamlfind package whose ``META`` file contains a
``rocqpath`` field.  The package name is the OCamlfind package name used with
``-package`` and ``rocq find``; the ``rocqpath`` is the Rocq logical path used in
:cmd:`Require` commands.  These names need not coincide.  For example, a
package named ``rocq-stdlib`` may provide the logical path ``Stdlib``.

The important fields of a Rocq theory package are:

``rocqpath``
  The logical path provided by the package, for example ``Foo`` or
  ``Stdlib``.  Its presence identifies the Findlib package as a Rocq theory
  package.

``directory``
  The package directory, as for any OCamlfind package.

``requires``
  The package dependencies, written as OCamlfind package names.  Dependencies
  may be other Rocq theory packages or OCaml packages, including Rocq plugins.

Theory source files and compiled artifacts are installed under a ``rocq.d``
subdirectory of the package directory.  For example, with a Findlib root
``$LIB``, a package directory ``$LIB/foo``, and this metadata::

   directory = "."
   rocqpath = "Foo"
   requires = "bar foo.plugin"

Rocq theory files for the package are installed below
``$LIB/foo/rocq.d``.  The command-line option ``-package foo`` expands this
metadata into the corresponding load path for ``Foo`` and into the paths needed
by the transitive dependencies.  Equivalently, ``rocq find -Q -I foo`` prints
explicit ``-Q`` and ``-I`` arguments for use by build systems.

Packages containing both theories and plugins usually express the plugin as a
Findlib subpackage and list it in ``requires``.  The plugin files remain
ordinary OCamlfind-installed files; they are not installed under ``rocq.d``.

The legacy installation scheme under ``$(rocq c -where)/user-contrib`` is kept
for compatibility while packages are ported.  New projects should prefer the
Findlib-backed layout.  Projects built with ``rocq makefile`` can opt into it
with ``--rocq-package`` and can additionally request a legacy copy with
``--legacy-support``.

Setup for working on your own projects
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

The working and master copies of source code for your own projects should
not be in the directory tree where Rocq is installed.  In particular, when you upgrade
to a new version of Rocq, any directories you created in the old version won't
be copied or moved.

We encourage you to use a source code control system for any non-trivial
project because it makes it easy to track the history of your changes.
`git <https://git-scm.com/>`_ is the system most used by Rocq projects.
Typically, each project has its own git repository.

For a project that has only a single file, you can create the file wherever you like
and then step through it in one of the IDEs for Rocq, such as
:ref:`coqintegrateddevelopmentenvironment`,
`ProofGeneral <https://proofgeneral.github.io/>`_,
`vsRocq <https://github.com/rocq-prover/vsrocq>`_
and `Coqtail <https://github.com/whonore/Coqtail>`_.

If your project has multiple files in a single directory that depend on each
other through :cmd:`Require` commands, they must be compiled in an order that
matches their dependencies.
Scripts in `.v` files must be compiled to `.vo` files using `rocq compile` before they
can be :cmd:`Require`\d in other files.  Currently, the `.vo` file is created in
the same directory as its `.v` file.  For example,
if B.v depends on A.v, then you should compile A.v before B.v.  You can do this
with :n:`rocq c A.v` followed by :n:`rocq c B.v`, but you may find it tedious to
manage the dependencies, particularly as the number of files increases.

If your project files are in multiple directories, you would also need to pass
additional command-line -Q and -R parameters to your IDE.  More details to manage
and keep track of.

Instead, by creating a `_RocqProject` file, you can automatically generate
a makefile that applies the correct dependencies when it compiles your project.
In addition, the IDEs find and interpret `_RocqProject` files, so project files
spread over multiple directories will work seamlessly.  If you're editing `dir/foo.v`,
the IDEs apply settings from the `_RocqProject` file in `dir` or the closest
ancestor directory.

.. warning::
   Some IDEs still look for the old name `_CoqProject`.

The `_RocqProject` file identifies the :term:`logical path` to associate with the
directories containing your compiled files.  The `_RocqProject` file is normally
in the top directory of the project.  Occasionally it may be useful to have
additional `_RocqProject` files in subdirectories, for example in order to pass
different startup parameters to Rocq for particular scripts.

.. _building_with_coqproject:

Building a project with _RocqProject (overview)
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Note: building with `dune` is experimental.  See :ref:`building_dune`.

The `_RocqProject` file contains the information needed to generate a makefile
for building your project.  Your `_RocqProject` file should be in
the top directory of your project's source tree.  We recommend using the
:term:`logical name` of the project as the name of the top directory.

**Note:** Make sure that `_RocqProject` has no file extension.  On Windows, some
tools such as Notepad invisibly append `.txt` even when you ask to save the file
as `_RocqProject`.  Also, File Manager doesn't display file extensions.  You may
be better off using a command line interface and an editor such as `vi` that
always show file extensions.

For example, here is a minimal `_RocqProject` file for the `MyPackage` project
(the logical name of the package), which includes all the ``.v`` files (and
other file types) in the `theories` directory and its subdirectories::

  -R theories MyPackage
  theories

:n:`-R theories MyPackage` (see :ref:`here <-Q-option>`) declares that `theories` is a top
directory of `MyPackage`.  :n:`theories` on the second line declares that all `.v` files
in `theories` and its subdirectories are indeed included in the project.

In addition, you can list individual files, for example the two script files
`theories/File1.v` and `theories/SubDir/File2.v` whose logical paths are `MyPackage.File1` and
`MyPackage.SubDir.File2`::

  -R theories MyPackage
  theories/File1.v
  theories/SubDir/File2.v

The generated makefile only processes the specified files.
You can list multiple directories if you wish.

.. I think dotted names are not useful.  For example, this doesn't produce usable
   .vo files because a.v and b.v are not in an `Abc` subdirectory::

   -R . Michael.Abc
   a.v
   b.v

We suggest choosing a logical name that's different from those used for commonly
used packages, particularly if you plan to make your package available to others.
Or you can easily do a global replace, if necessary, on the package name
before it is (widely) used.  After that, a name change may begin to impact
a large number of users.  Alas, there's currently no easy way to discover what
:term:`logical name`\s have already been used.  The :cmd:`Print LoadPath` command helps
a bit; it shows the logical names defined in the Rocq process.

Then:

- Generate a makefile from `_RocqProject` with
  :n:`rocq makefile -f _RocqProject -o RocqMakefile` and

- Compile your project with :n:`make -f RocqMakefile` as needed.

If you add more files to your project that are not in directories listed
in `_RocqProject`, update `_RocqProject` and re-run `rocq makefile` and `make`.

.. todo we should use a standard name for the makefile so IDEs can find it.
   Maybe you should be allowed to include "-o MAKEFILENAME" in the `_RocqProject`,
   maybe default to "makefile"; provide a name only if you want to use a wrapper
   Then mandate that the file be called simply "makefile" so IDEs can find it.

We recommend checking `RocqMakefile` and `RocqMakefile.conf` into your source code
control system.  Also we recommend updating them with `rocq makefile` when you switch
to a new version of Rocq.

In RocqIDE, you must explicitly save modified buffers before running `make` and
restart the Rocq interpreter in any buffers in which you're running code.
More details :ref:`here <rocqide_make_note>`.

See :ref:`rocq_makefile` for a complete description of `rocq makefile` and the
files it generates.

.. todo: describe -vos option, a way to do quicker builds with some caveats

.. _logical-paths-load-path:

Logical paths and the load path
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

Commands such as :cmd:`Require` identify files with :term:`logical paths<logical path>` rather
than file system paths so that scripts don't have to be modified to run on
different computers.  The :cmd:`Print LoadPath` command displays the :gdef:`load path`,
which is a list of (logical path, :term:`physical path`) pairs for directories.

For example, you may see::

  Logical Path / Physical path:
  Bignums /home/jef/coq/lib/coq/user-contrib/Bignums
  Bignums.BigZ /home/jef/coq/lib/coq/user-contrib/Bignums/BigZ
  Ltac2 /home/jef/coq/lib/coq/user-contrib/Ltac2
  Stdlib /home/jef/coq/lib/coq/theories
  Stdlib.Numbers /home/jef/coq/lib/coq/theories/Numbers
  Stdlib.Numbers.Natural /home/jef/coq/lib/coq/theories/Numbers/Natural
  Stdlib.Numbers.Natural.Binary /home/jef/coq/lib/coq/theories/Numbers/Natural/Binary
  Stdlib.Numbers.Integer /home/jef/coq/lib/coq/theories/Numbers/Integer
  Stdlib.Arith /home/jef/coq/lib/coq/theories/Arith
  <> /home/jef/myproj

The components of each pair share suffixes, e.g. `Bignums.BigZ` and `Bignums/BigZ` or
`Stdlib.Numbers.Natural` and `Numbers/Natural`.  Physical pathnames should
always use `/` rather than `\\`, even when running on Windows.
Packages with a physical path containing `user-contrib` were installed
with the Rocq binaries (e.g. `Ltac2`), with the Coq Platform or with opam (e.g. `Bignums`)
or perhaps by other means.  Note that, for these entries, the entire logical path
appears in the directory name.
Packages that begin with `Stdlib` were installed with the Rocq binaries.  Note
that the :term:`logical name` `Stdlib` doesn't appear in the physical path.

The `<>` in the final entry represents an empty logical pathname, which
permits loading files from the
associated directory with just the basename of the script file,
e.g. specify `Foo` to load `Foo.vo`.  This entry corresponds to the
current directory when Rocq was started.  Note that the :cmd:`Cd` command
doesn't change the associated directory--you would need to restart RocqIDE.

With some exceptions noted below, the :term:`load path` is generated from files loaded
from the following directories and their subdirectories in the order shown.  The
associated logical path is determined from the filesystem path, relative to the
directory, e.g. the file `Foo/Bar/script.vo` becomes `Foo.Bar.script`:

- directories specified with :ref:`-R and -Q command line options <-Q-option>`,
- the current directory where the Rocq process was launched (without
  including subdirectories),
- the directories listed in the `ROCQPATH` environment variable (separated with
  colons, or, on Windows, with semicolons)

.. not working - the ``coq`` subdirectory for each directory  listed in the ``XDG_DATA_DIRS``
  environment variable (separated with colons, or, on Windows, with semicolons)

- the ``${XDG_DATA_HOME}/coq/`` directory (see `XDG base directory specification
  <http://standards.freedesktop.org/basedir-spec/basedir-spec-latest.html>`_).
  However, RocqIDE relies on the default setting; therefore we recommend not
  setting this variable.
- installed packages from the `user-contrib` directory in the Rocq installation,
- the Rocq standard library from the `theories` directory in the Rocq installation
  (with `Stdlib` prepended to the logical path),

.. todo: XDG* with example(s) and suggest best practices for their use

.. todo: document loadpath for ml files

Each directory may contain multiple `.v`/`.vo` files.  For example,
:n:`Require Import Stdlib.Numbers.Natural.Binary.NBinary` loads the file
:n:`NBinary.vo` from the associated directory.  Note that a short name
is often sufficient in :cmd:`Require` instead of a fully qualified
name.

In :cmd:`Require` commands referring to the current package (if `_RocqProject`
uses `-R`) can be referenced with a short name without
a `From` clause provided that the logical path is unambiguous (as if they are
available through `-R`).  In contrast, :cmd:`Require` commands that load files from other
locations such as `user-contrib` must either use an exact logical path
or include a `From` clause (as if they are available through `-Q`).  This is done
to reduce the number of ambiguous logical paths.  We encourage using `From`
clauses.

Note that if you use a `_RocqProject` file, the `ROCQPATH` environment variable is not helpful.
If you use `ROCQPATH` without a `_RocqProject`, a file in `MyPackage/theories/SubDir/File.v` will be
loaded with the logical name `MyPackage/theories/SubDir.File`, which may not be what you want.

If you associate the same logical name with more than one directory, Rocq
looks for the `.vo` file in the most recently added path first (i.e., the one
that appears earlier in the :cmd:`Print LoadPath` output).

Modifying multiple interdependent projects at the same time
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

If you want to modify multiple interdependent projects simultaneously,
good practice recommends that
all of them should be uninstalled.  Since the IDEs only apply a single
`_RocqProject` file for each script, the best way to make them work properly is to
temporarily edit the `_RocqProject` for each project so it includes the other
uninstalled projects it depends on, then regenerate the makefile.  This may
make your `_RocqProject` system dependent.  Such dependencies shouldn't be
present in published packages.

For example, if
project `A` requires project `B`, add `-Q <directory path of B> B` to the
`_RocqProject` in `A`.  This will override any installed version of `B` only
when you're working on scripts in `A`.

If you want to build all the related projects at once, you're
on your own.  There's currently no tooling to identify the internal dependencies
between the projects (and thus the order in which to build them).


.. todo I thought @herbelin added code to complain about ambiguous short names
   I made up some stuff below, need to check it:

Installed and uninstalled packages
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

The directory structure of installed packages (i.e., in the `user-contrib` directory
of the Rocq installation) differs from that generally used for the project source tree.
The installed directory structure omits the paths given in the `-R` and `-Q`
parameters that are not part of the logical name of a file.  For example,
consider the following `_RocqProject` file.

  -R theories MyPackage
  theories/File1.v
  theories/SubDir/File2.v

The compiled file `theories/File1.vo` will be installed in
the directory `user-contrib/MyPackage` and
`theories/SubDir/File2.vo` in `user-contrib/MyPackage/SubDir`.

Use :n:`make -f RocqMakefile install` to install a project from a directory.

If you try to step through scripts in installed packages (e.g. to understand
the proofs therein), you may get unexpected failures for two reasons:

* `_RocqProject` files often have at least one `-R` parameter, while
  installed packages are loaded with the less-permissive `-Q` option described in
  the :cmd:`Require` command, which may cause a :cmd:`Require` to fail.  One workaround is
  to create a `_RocqProject` file containing the line `-R . <project directory>` in
  `user-contrib/<project directory>`.  In this case, the `_RocqProject` doesn't
  need to list all the source files.

* Sometimes, the `_RocqProject` file specifies options that affect the
  behavior of Rocq, such as `-impredicative-set`.  These can similarly be
  added in `_RocqProject` files in `user-contrib`.

Another way to get around these problems is to download the source tree for the
project in a new directory and compile it before stepping through its scripts.

Upgrading to a new version of Rocq
~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~

`.vo` files are specific to the version of Rocq that compiled them.  When you
upgrade to a new version of Rocq, you must recompile all the projects
that you want to run in the new version.  This is necessary to assure that
your proofs still work in the new version.  Once their projects build on the
new version, most users no longer have a need to run on the old version.

If, however, you want to overlap working on your project on both the old and new
versions, you'll need to create separate source directories for your project
for the different Rocq versions.  Currently the compiled `.vo` files are kept
in the same directory as their corresponding `.v` file.

.. todo: Making your packages available with opam

.. _rocq_makefile:

Building a Rocq project with rocq makefile (details)
----------------------------------------------------

The ``rocq makefile`` tool is included with Rocq and is based on generating a makefile.

The majority of Rocq projects are very similar: a collection of ``.v``
files and possibly some ``.ml`` ones (a Rocq plugin). The main piece of
metadata needed in order to build the project are the command line
options to ``rocq compile`` (e.g. ``-R``, ``-Q``, ``-I``, see :ref:`command
line options <command-line-options>`). Collecting the list of files
and options is the job of the ``_RocqProject`` file.

A ``_RocqProject`` file may contain the following kinds of entries in any order,
separated by whitespace:

* Selected options of `rocq compile`, which are forwarded directly to it. Currently these
  are ``-Q``, ``-I``, ``-R`` and ``-native-compiler``.
* ``-arg`` options for other options of `rocq compile` that don’t fall in the above set.
* Options specific to ``rocq makefile``. Currently these include ``-docroot``,
  ``-generate-meta-for-package`` (see below for details), ``-ocaml-package``,
  ``--rocq-package``, ``--package-version``, ``--description``,
  ``--legacy-support``, and ``--no-rocq-package-warning``.
* Directory names, which include all appropriate files in the directory and
  its subdirectories.
* Comments, started with an unquoted ``#`` and continuing to the end of the
  line.

A simple example of a ``_RocqProject`` file follows:

::

    -R theories/ MyCode
    -arg "-w all"
    # include everything under "theories", e.g. foo.v and bar.v
    theories
    -I src/
    # include everything under "src", e.g. baz.mlg bazaux.ml and qux_plugin.mlpack
    src
    -generate-meta-for-package my-package

Lines in the form ``-arg foo`` pass the argument ``foo`` to ``rocq compile``: in the
example, this passes the two-word option ``-w all`` (see
:ref:`command line options <command-line-options>`).

You must specify a ``-R/-Q`` flag for your
project so its modules are properly qualified. Omitting it will
generate object files that are unusable except by experts.

Projects that include plugins (i.e. `.ml` or `.mlg` OCaml source files) must have a
``META`` file, as per `findlib <http://projects.camlcity.org/projects/findlib.html>`_.
If the project has only a single plugin, the ``META`` file can be
generated automatically when the option ``-generate-meta-for-package my-package``
is given. The generated file makes the plugin available
to the :cmd:`Declare ML Module` as ``my-package.plugin``. If the plugin
depends on OCaml/findlib packages, declare them with one or more
``-ocaml-package`` options: they are added to the ``requires`` field of the
generated ``META`` file and to the initial value of the :n:`CAMLPKGS` make
variable. The generated ``META`` file requires ``rocq-runtime.vernac`` in
addition to these packages, or ``rocq-runtime.plugins.ltac`` when no
``-ocaml-package`` option is given. This is distinct from ``-package``,
which declares Rocq package dependencies (for ``.v`` files), not OCaml
plugin dependencies. If the generated file still doesn't suit your needs or
your project has multiple plugins, then create a file named
``META.my-package`` and list it in the ``_RocqProject`` file.
You can use ``ocamlfind lint META.my-package`` to lint the hand written file.
Typically ``my-package`` is the name of the ``OPAM`` package for your
project (which conventionally starts with ``rocq-``). If the project
includes a ``.mlg`` file (to be pre-processed by ``rocq pp-mlg``) that
declares a plugin, then the given name must match the ``findlib`` plugin
name, e.g. ``DECLARE PLUGIN "my-package.plugin"``.

Passing ``--rocq-package my-package`` enables the newer Findlib-backed Rocq
package installation scheme described in :ref:`rocq_package_layout`. In that
mode, the project must declare exactly one ``-Q`` or exactly one ``-R``
directive, whose logical path becomes the package ``rocqpath``. Theory files
are installed under the Findlib package's ``rocq.d`` directory, and
``-package`` entries declare package dependencies. The ``--package-version``
and ``--description`` options fill in the corresponding fields of the generated
``META`` file. The ``--legacy-support`` option also installs a copy of the
theories under the global ``user-contrib`` directory. Because the legacy
installation scheme is deprecated, ``rocq makefile`` warns by default when
``--rocq-package`` is omitted; pass ``--no-rocq-package-warning`` to silence
that warning.

The ``-native-compiler`` option given in the ``_RocqProject`` file overrides
the global one passed at configure time.

RocqIDE, Proof General, VsCoq and Coqtail all
understand ``_RocqProject`` files and can be used to invoke Rocq with the desired options.

The ``rocq makefile`` utility can be used to set up a build infrastructure
for the Rocq project based on makefiles. We recommend
invoking ``rocq makefile`` this way:

::

    rocq makefile -f _RocqProject -o RocqMakefile


This command generates the following files:

RocqMakefile
  is a makefile for ``GNU Make`` with targets to build the project
  (e.g. generate .vo or .html files from .v or compile .ml* files)
  and install it. Depending on the project options, installation uses either
  the legacy ``user-contrib`` directory or the Findlib-backed Rocq package
  layout.

RocqMakefile.conf
  contains make variables assignments that reflect
  the contents of the ``_RocqProject`` file as well as the path relevant to
  Rocq.

Run ``rocq makefile --help`` for a description of command line options.

The recommended approach is to invoke ``RocqMakefile`` from a standard
``Makefile`` in the following form:

.. example::

  ::

      # KNOWNTARGETS will not be passed along to RocqMakefile
      KNOWNTARGETS := RocqMakefile extra-stuff extra-stuff2
      # KNOWNFILES will not get implicit targets from the final rule, and so
      # depending on them won't invoke the submake
      # Warning: These files get declared as PHONY, so any targets depending
      # on them always get rebuilt
      KNOWNFILES   := Makefile _RocqProject

      .DEFAULT_GOAL := invoke-rocqmakefile

      RocqMakefile: Makefile _RocqProject
              $(COQBIN)rocq makefile -f _RocqProject -o RocqMakefile

      invoke-rocqmakefile: RocqMakefile
              $(MAKE) --no-print-directory -f RocqMakefile $(filter-out $(KNOWNTARGETS),$(MAKECMDGOALS))

      .PHONY: invoke-rocqmakefile $(KNOWNFILES)

      ####################################################################
      ##                      Your targets here                         ##
      ####################################################################

      # This should be the last rule, to handle any targets not declared above
      %: invoke-rocqmakefile
              @true

The advantage of a wrapper, compared to directly calling the generated
``Makefile``, is that it
provides a target independent of the version of Rocq to regenerate a
``Makefile`` specific to the current version of Rocq. Additionally, the
master ``Makefile`` can be extended with targets not specific to Rocq.
Including the generated makefile with an include directive is
discouraged, since the contents of this file, including variable names and
status of rules, may change in the future.

Use the optional file ``RocqMakefile.local`` to extend
``RocqMakefile``. In particular, you can declare custom actions to run
before or after the build process. Similarly you can customize the
install target or even provide new targets. See
:ref:`rocqmakefilelocal` for extension-point documentation. Although
you can use all variables defined in ``RocqMakefile`` in the *recipes*
of rules that you write and in the definitions of any variables that
you assign with ``=``, many variables are not available for use if you
assign variable values with ``:=`` nor to define the *targets* of
rules nor in top-level conditionals such as ``ifeq``. Additionally,
you must use `secondary expansion
<https://www.gnu.org/software/make/manual/html_node/Secondary-Expansion.html>`_
to make use of such variables in the prerequisites of rules. To access
variables defined in ``RocqMakefile`` in rule target computation,
top-level conditionals, and ``:=`` variable assignment, for example to
add new dependencies to compiled outputs, use the optional file
``RocqMakefile.local-late``.  See :ref:`rocqmakefilelocallate` for a
non-exhaustive list of variables.

The extensions of files listed in ``_RocqProject`` determine
how they are built. In particular:


+ Rocq files must use the ``.v`` extension
+ OCaml files must use the ``.ml`` or ``.mli`` extension
+ OCaml files that require pre processing for syntax
  extensions (like ``VERNAC EXTEND``) must use the ``.mlg`` extension
+ In order to generate a plugin one has to list all OCaml
  modules (i.e. ``Baz`` for ``baz.ml``) in a ``.mlpack`` file (or ``.mllib``
  file).


The use of ``.mlpack`` files has to be preferred over ``.mllib`` files,
since it results in a “packed” plugin: All auxiliary modules (as
``Baz`` and ``Bazaux``) are hidden inside the plugin’s "namespace"
(``Qux_plugin``). This reduces the chances of begin unable to load two
distinct plugins because of a clash in their auxiliary module names.

.. todo: don't want "Comments" to appear in the TOC, but won't build with "+++++++"

Comments
~~~~~~~~
``#`` outside of double quotes starts a comment that continues to the end of the
line. Comments are ignored.

Quoting arguments to rocq c
+++++++++++++++++++++++++++
Any string in a ``_RocqProject`` file may be enclosed in double quotes to include
whitespace characters or ``#``. Furthermore, the argument to ``-arg`` is split at
whitespaces, so multiple argument can be passed at once. For example, use ``-arg "-w all"`` to pass the
two arguments ``-w`` and ``all`` to `rocq compile`. If the argument to `rocq compile` contains spaces,
use single-quotes inside the double-quotes. For example ``-arg "-set 'Default
Goal Selector=!'"`` gets passed to `rocq compile` as the two arguments ``-set`` and ``Default Goal Selector=!``.

Unpaired single quotes are implicitly closed at the end of the string.
There is currently no way to escape ``"`` or ``'``, so arguments with those characters cannot
be passed to `rocq compile`.

Note that single-quotes in a ``_RocqProject`` file are only special characters
if they appear in the string following ``-arg``. And on their own they don't
quote spaces. For example ``-arg 'foo bar'`` in ``_RocqProject`` is first split
into ``-arg``, ``'foo``, ``bar'``. Then ``'foo`` is interpreted as the value for
``-arg``. This leads to an error due to the unpaired single quote. If we could
ignore the error, the next token ``bar'`` would be interpreted as a filename
(like all strings in ``_RocqProject`` that are not flags). ``-arg "'foo bar'"``
behaves differently and passes the single argument ``foo bar`` to `rocq
compile`.

Forbidden filenames
+++++++++++++++++++
The paths of files given in a ``_RocqProject`` file may not contain any of the
following characters: ``\n``, ``\t``, space, ``\``, ``'``, ``"``, ``#``, ``$``,
``%``. These characters have special meaning in Makefiles and
``rocq makefile`` doesn't support encoding them correctly.

Warning: No common logical root
+++++++++++++++++++++++++++++++
When a ``_RocqProject`` file contains something like ``-R theories Foo
theories/Bar.v``, the ``install-doc`` target installs the documentation
generated by ``rocq doc`` into ``user-contrib/Foo/``, in the folder where Rocq was
installed.

But if the ``_RocqProject`` file contains something like:

::

    -R theories/Foo Foo
    -R theories/Bar Bar
    theories/Foo/Foo.v
    theories/Bar/Bar.v

the Rocq files of the project don’t have a :term:`logical path` in common and
``rocq makefile`` doesn’t know where to install the documentation. It will give
a warning: "No common logical root" and generate a Makefile that installs the
documentation in some folder beginning with "orphan", in the above example,
it'd be ``user-contrib/orphan_Foo_Bar``.

In this case, specify the ``-docroot`` option in _RocqProject to override
the automatically selected logical root.

.. _rocqmakefilelocal:

RocqMakefile.local
++++++++++++++++++

The optional file ``RocqMakefile.local`` is included by the generated
file ``RocqMakefile``. It can contain two kinds of directives.

**Variable assignment**

The variable must belong to the variables listed in the ``Parameters``
section of the generated makefile. These include:

- :n:`CAMLPKGS`
   can be used to specify third party findlib packages, and is
   passed to the OCaml compiler on building or linking of modules. Eg:
   ``-package yojson``. The ``-ocaml-package`` option of the
   ``_RocqProject`` file also adds to this variable.
- :n:`CAMLFLAGS`
   can be used to specify additional flags to the OCaml
   compiler, like ``-bin-annot`` or ``-w``....
- :n:`OCAMLWARN`
   it contains a default of ``-warn-error +a-3``, useful to modify
   this setting; beware this is not recommended for projects in
   Rocq's CI.
- :n:`ROCQ`, :n:`COQC`, :n:`COQDEP`, :n:`COQDOC`
   can be set in order to use alternative binaries
   (e.g. wrappers)
- :n:`COQ_SRC_SUBDIRS`
   can be extended by including other paths in which ``*.cm*`` files
   are searched. For example ``COQ_SRC_SUBDIRS+=user-contrib/Unicoq``
   lets you build a plugin containing OCaml code that depends on the
   OCaml code of ``Unicoq``
- :n:`COQFLAGS`
   override the flags passed to ``rocq compile``. By default ``-q``.
- :n:`COQEXTRAFLAGS`
   extend the flags passed to ``rocq compile``
- :n:`COQCHKFLAGS`
   override the flags passed to ``rocqchk``.  By default ``-silent -o``.
- :n:`COQCHKEXTRAFLAGS`
   extend the flags passed to ``rocqchk``
- :n:`COQDOCFLAGS`
   override the flags passed to ``rocq doc``. By default ``-interpolate -utf8``.
- :n:`COQDOCEXTRAFLAGS`
   extend the flags passed to ``rocq doc``
- :n:`COQLIBINSTALL`, :n:`COQPLUGININSTALL`, :n:`COQDOCINSTALL`
   specify where the Rocq libraries, plugins and documentation will be installed.
   By default a combination of ``$(DESTDIR)`` (if defined) with
   ``$(COQLIB)/user-contrib``, ``$(COQCORELIB)/..`` and ``$(DOCDIR)/coq/user-contrib``.

Use :ref:`rocqmakefilelocallate` instead to access more variables.

**Rule extension**

The following makefile rules can be extended.

.. example::

    ::

        pre-all::
                echo "This line is print before making the all target"
        install-extra::
                cp ThisExtraFile /there/it/goes

``pre-all::``
  run before the ``all`` target. One can use this to configure
  the project, or initialize sub modules or check dependencies are met.

``post-all::``
  run after the ``all`` target. One can use this to run a test
  suite, or compile extracted code.

``install-extra::``
  run after ``install``. One can use this to install extra files.

``install-doc::``
  One can use this to install extra doc.

``uninstall::``
  \

``uninstall-doc::``
  \

``clean::``
  \

``cleanall::``
  \

``archclean::``
  \

``merlin-hook::``
  One can append lines to the generated ``.merlin`` file extending this
  target.

.. _rocqmakefilelocallate:

RocqMakefile.local-late
+++++++++++++++++++++++

The optional file ``RocqMakefile.local-late`` is included at the end of the generated
file ``RocqMakefile``.  The following is a partial list of accessible variables:

- :n:`COQ_VERSION`
   the version of ``rocq compile`` being used, which can be used to
   provide different behavior depending on the Rocq version
- :n:`COQMAKEFILE_VERSION`
   the version of Rocq used to generate the
   Makefile, which can be used to detect version mismatches
- :n:`ALLDFILES`
   the list of generated dependency files, which can be used,
   for example, to cause ``make`` to recompute dependencies
   when files change by writing ``$(ALLDFILES): myfiles`` or to
   indicate that files must be generated before dependencies can
   be computed by writing ``$(ALLDFILES): | mygeneratedfiles``
- :n:`VOFILES`, :n:`GLOBFILES`, :n:`CMOFILES`, :n:`CMXFILES`, :n:`OFILES`, :n:`CMAFILES`, :n:`CMXAFILES`, :n:`CMIFILES`, :n:`CMXSFILES`
   lists of files that are generated by various invocations of the compilers

In addition, the following variables may be useful for
deciding what targets to present via ``$(shell ...)``; these
variables are already accessible in recipes for rules added in
``RocqMakefile.local``, but are only accessible from top-level ``$(shell
...)`` invocations in ``RocqMakefile.local-late``:

- :n:`ROCQ`, :n:`COQC`, :n:`COQDEP`, :n:`COQDOC`, :n:`CAMLC`, :n:`CAMLOPTC`
   compiler binaries
- :n:`COQFLAGS`, :n:`CAMLFLAGS`, :n:`COQLIBS`, :n:`COQDEBUG`, :n:`OCAMLLIBS`
   flags passed to the Rocq or OCaml compilers

Timing targets and performance testing
++++++++++++++++++++++++++++++++++++++

The generated ``Makefile`` supports the generation of three kinds of
timing data: per-file build-times, per-line times for individual
files, and profiling data in Google trace format for individual
files.

The following targets and Makefile variables allow collection of per-
file timing data:


+ ``TIMED=1``
    passing this variable will cause ``make`` to emit a line
    describing the user-space build-time and peak memory usage for each
    file built.

    .. note::
      On ``Mac OS``, this works best if you’ve installed ``gnu-time``.

    .. example::

       For example, the output of ``make TIMED=1`` may look like
       this:

       ::

          ROCQ DEP VFILES
          ROCQ C Slow.v
          Slow.vo (user: 0.34 mem: 395448 ko)
          ROCQ C Fast.v
          Fast.vo (user: 0.01 mem: 45184 ko)

+ ``pretty-timed``
    this target stores the output of ``make TIMED=1`` into
    ``time-of-build.log``, and displays a table of the times and peak
    memory usages, sorted from slowest to fastest, which is also
    stored in ``time-of-build-pretty.log``.  If you want to construct
    the ``log`` for targets other than the default one, you can pass
    them via the variable ``TGTS``, e.g., ``make pretty-timed
    TGTS="a.vo b.vo"``.

    .. note::
       This target requires ``python`` to build the table.

    .. note::
       This target will *append* to the timing log; if you want a
       fresh start, you must remove the file ``time-of-build.log`` or
       ``run make cleanall``.

    .. note::
       By default the table displays user times.  If the build log
       contains real times (which it does by default), passing
       ``TIMING_REAL=1`` to ``make pretty-timed`` will use real times
       rather than user times in the table.

    .. note::
       Passing ``TIMING_INCLUDE_MEM=0`` to ``make`` will result in the
       tables not including peak memory usage information.  Passing
       ``TIMING_SORT_BY_MEM=1`` to ``make`` will result in the tables
       be sorted by peak memory usage rather than by the time taken.

    .. example::

      For example, the output of ``make pretty-timed`` may look like this:

      ::

        ROCQ DEP VFILES
        ROCQ C Slow.v
        Slow.vo (real: 0.52, user: 0.39, sys: 0.12, mem: 394648 ko)
        ROCQ C Fast.v
        Fast.vo (real: 0.06, user: 0.02, sys: 0.03, mem: 56980 ko)
            Time |  Peak Mem | File Name
        --------------------------------------------
        0m00.41s | 394648 ko | Total Time / Peak Mem
        --------------------------------------------
        0m00.39s | 394648 ko | Slow.vo
        0m00.02s |  56980 ko | Fast.vo


+ ``print-pretty-timed-diff``
    this target builds a table of timing changes between two compilations; run
    ``make make-pretty-timed-before`` to build the log of the “before” times,
    and run ``make make-pretty-timed-after`` to build the log of the “after”
    times. The table is printed on the command line, and stored in
    ``time-of-build-both.log``. This target is most useful for profiling the
    difference between two commits in a repository.

    .. note::
       This target requires ``python`` to build the table.

    .. note::
       The ``make-pretty-timed-before`` and ``make-pretty-timed-after`` targets will
       *append* to the timing log; if you want a fresh start, you must remove
       the files ``time-of-build-before.log`` and ``time-of-build-after.log`` or run
       ``make cleanall`` *before* building either the “before” or “after”
       targets.

    .. note::
       The table will be sorted first by absolute time
       differences rounded towards zero to a whole-number of seconds, then by
       times in the “after” column, and finally lexicographically by file
       name. This will put the biggest changes in either direction first, and
       will prefer sorting by build-time over subsecond changes in build time
       (which are frequently noise); lexicographic sorting forces an order on
       files which take effectively no time to compile.

       If you prefer a different sorting order, you can pass
       ``TIMING_SORT_BY=absolute`` to sort by the total time taken, or
       ``TIMING_SORT_BY=diff`` to sort by the signed difference in
       time.

    .. note::
       Just like ``pretty-timed``, this table defaults to using user
       times.  Pass ``TIMING_REAL=1`` to ``make`` on the command line
       to show real times instead.

    .. note::
       Just like ``pretty-timed``, passing ``TIMING_INCLUDE_MEM=0`` to
       ``make`` will result in the tables not including peak memory
       usage information.  Passing ``TIMING_SORT_BY_MEM=1`` to
       ``make`` will result in the tables be sorted by peak memory
       usage rather than by the time taken.

    .. example::

        For example, the output table from
        ``make print-pretty-timed-diff`` may look like this:

        ::

             After |  Peak Mem |   Before |  Peak Mem ||    Change || Change (mem) |  % Change | % Change (mem) | File Name
          -----------------------------------------------------------------------------------------------------------------------------
          0m00.43s | 394700 ko | 0m00.41s | 394648 ko || +0m00.01s ||        52 ko |    +4.87% |         +0.01% | Total Time / Peak Mem
          -----------------------------------------------------------------------------------------------------------------------------
          0m00.39s | 394700 ko | 0m00.02s |  56980 ko || +0m00.37s ||    337720 ko | +1850.00% |       +592.69% | Fast.vo
          0m00.04s |  56772 ko | 0m00.39s | 394648 ko || -0m00.35s ||   -337876 ko |   -89.74% |        -85.61% | Slow.vo


The following targets and ``Makefile`` variables allow collection of per-
line timing data:


+ ``TIMING=1``
    passing this variable will cause ``make`` to use ``rocq c -time-file`` to
    write to a ``.v.timing`` file for each ``.v`` file compiled, which contains
    line-by-line timing information.

    .. example::

       For example, running ``make all TIMING=1`` may result in a file like this:

       ::

          Chars 0 - 26 [Require~Stdlib.ZArith.BinInt.] 0.157 secs (0.128u,0.028s)
          Chars 27 - 68 [Declare~Reduction~comp~:=~vm_c...] 0. secs (0.u,0.s)
          Chars 69 - 162 [Definition~foo0~:=~Eval~comp~i...] 0.153 secs (0.136u,0.019s)
          Chars 163 - 208 [Definition~foo1~:=~Eval~comp~i...] 0.239 secs (0.236u,0.s)

+ ``rocq timelog2html``
    ::

       rocq timelog2html file.v file.v.time1 [file.v.time2 [file.v.time3]] > file.v.html

    this command produces a HTML file displaying the original `file.v`
    with highlights for each command indicating how much time the
    command used according to the given timing files. It supports
    between 1 and 3 timing files.

    `rocq timelog2html` requires the `rocq-devtools` package.

    There is currently no `rocq makefile` target that automatically invokes this tool.

+ ``print-pretty-single-time-diff``
    ::

       print-pretty-single-time-diff AFTER=path/to/file.v.after-timing BEFORE=path/to/file.v.before-timing

    this target will make a sorted table of the per-line timing differences
    between the timing logs in the ``BEFORE`` and ``AFTER`` files, display it, and
    save it to the file specified by the ``TIME_OF_PRETTY_BUILD_FILE`` variable,
    which defaults to ``time-of-build-pretty.log``.
    To generate the ``.v.before-timing`` or ``.v.after-timing`` files, you should
    pass  ``TIMING=before`` or ``TIMING=after`` rather than ``TIMING=1``.

    .. note::
       The sorting used here is the same as in the ``print-pretty-timed-diff`` target.

    .. note::
       This target requires python to build the table.

    .. note::
       This target follows the same sorting order as the
       ``print-pretty-timed-diff`` target, and supports the same
       options for the ``TIMING_SORT_BY`` variable.

    .. note::
       By default, two lines are only considered the same if the
       character offsets and initial code strings are identical.  Passing
       ``TIMING_FUZZ=N`` relaxes this constraint by allowing the
       character locations to differ by up to ``N``, as long
       as the total number of characters and initial code strings
       continue to match.  This is useful when there are small changes
       to a file, and you want to match later lines that have not
       changed even though the character offsets have changed.

    .. note::
       By default the table picks up real times, under the assumption
       that when comparing line-by-line, the real time is a more
       accurate representation as it includes disk time and time spent
       in the native compiler.  Passing ``TIMING_REAL=0`` to ``make``
       will use user times rather than real times in the table.

    .. example::

       For example, running  ``print-pretty-single-time-diff`` might give a table like this:

       ::

          After     | Code                                                | Before    || Change    | % Change
          ---------------------------------------------------------------------------------------------------
          0m00.50s  | Total                                               | 0m04.17s  || -0m03.66s | -87.96%
          ---------------------------------------------------------------------------------------------------
          0m00.145s | Chars 069 - 162 [Definition~foo0~:=~Eval~comp~i...] | 0m00.192s || -0m00.04s | -24.47%
          0m00.126s | Chars 000 - 026 [Require~Stdlib.ZArith.BinInt.]     | 0m00.143s || -0m00.01s | -11.88%
             N/A    | Chars 027 - 068 [Declare~Reduction~comp~:=~nati...] | 0m00.s    || +0m00.00s | N/A
          0m00.s    | Chars 027 - 068 [Declare~Reduction~comp~:=~vm_c...] |    N/A    || +0m00.00s | N/A
          0m00.231s | Chars 163 - 208 [Definition~foo1~:=~Eval~comp~i...] | 0m03.836s || -0m03.60s | -93.97%


+ ``all.timing.diff``, ``path/to/file.v.timing.diff``
    The ``path/to/file.v.timing.diff`` target will make a ``.v.timing.diff`` file for
    the corresponding ``.v`` file, with a table as would be generated by
    the ``print-pretty-single-time-diff`` target; it depends on having already
    made the corresponding ``.v.before-timing`` and ``.v.after-timing`` files,
    which can be made by passing ``TIMING=before`` and ``TIMING=after``.
    The  ``all.timing.diff`` target will make such timing difference files for
    all of the ``.v`` files that the ``Makefile`` knows about. It will fail if
    some ``.v.before-timing`` or ``.v.after-timing`` files don’t exist.

    .. note::
      This target requires python to build the table.

+ ``PROFILING=1``
  passing this variable or setting it in the environment will cause
  ``make`` to use ``rocq c -profile`` to write to a ``.vo.prof.json``
  file for each ``.v`` file compiled, which contains :ref:`profiling`
  information.

  The ``.vo.prof.json`` is then compressed by ``gzip`` to a ``.vo.prof.json.gz``.

Building a subset of the targets with ``-j``
++++++++++++++++++++++++++++++++++++++++++++

To build, say, two targets foo.vo and bar.vo in parallel one can use
``make only TGTS="foo.vo bar.vo" -j`` or ``make foo.vo bar.vo``.

Precompiling for ``native_compute``
+++++++++++++++++++++++++++++++++++

To compile files for ``native_compute``, one can use the
``-native-compiler yes`` option of Rocq, by putting it in the ``_RocqProject``
file.

The generated installation target of ``rocq makefile`` will then take care of
installing the extra ``.coq-native`` directories.

.. note::

   As an alternative to modifying ``_RocqProject``, one can set an
   environment variable when calling ``make``:

   ::

      COQEXTRAFLAGS="-native-compiler yes" make

   This can be useful when files cannot be modified, for instance when
   installing via OPAM a package built with ``rocq makefile``:

   ::

      COQEXTRAFLAGS="-native-compiler yes" opam install rocq-package

.. note::

   This requires all dependencies to be themselves compiled with
   ``-native-compiler yes``.

The grammar of _RocqProject
+++++++++++++++++++++++++++
A ``_RocqProject`` file encodes a list of strings using the following syntax:

  .. prodn::
     RocqProject ::= {* {| @blank | @comment | @quoted_string | @unquoted_string } }
     blank ::= {| space | horizontal_tab | newline }
     comment ::= # {* comment_char } newline
     quoted_string ::= " {* quoted_char } "
     unquoted_string ::= string_start_char {* unquoted_char }

where the following definitions apply:

* :n:`space`, :n:`horizontal_tab` and :n:`newline` stand for the corresponding
  ASCII characters.
* :n:`comment_char` is the set of all characters except :n:`newline`.
* :n:`quoted_char` is the set of all characters except ``"``.
* :n:`string_start_char` is the set of all characters except those that match :n:`@blank`, or are ``"`` or ``#``.
* :n:`unquoted_char` is the set of all characters except those that match :n:`@blank` or are ``#``.

The parser produces a list of strings in the same order as they were
encountered in ``_RocqProject``. Blanks and comments are removed
and the double quotes of :n:`@quoted_string` tokens are removed as
well. The list is then treated as a list of command-line arguments of
``rocq makefile``.

The semantics of ``-arg`` are as follows: the string given as argument is split
on whitespace, but single quotes prevent splitting. The resulting list of
strings is then passed to `rocq compile`.

The current approach has a few limitations: Double quotes in a ``_RocqProject``
file are only special characters at the start of a string. For lack of an
escaping mechanism, it is currently impossible to pass the following kinds of
strings to ``rocq makefile`` using a ``_RocqProject`` file:

* strings starting with ``"``
* strings starting with ``#`` and containing ``"``
* strings containing both whitespace and ``"``

In addition, it is impossible to pass strings containing ``'`` to `rocq compile` via
``-arg``.

.. _building_dune:

Building a Rocq project with Dune
---------------------------------

Dune, the standard OCaml build tool, has supported building Rocq libraries since version 1.9.

.. note::

   Dune's Rocq support is still experimental; we strongly recommend
   using Dune 3.21 or later.

.. note::

   The canonical documentation for the Rocq Dune extension is
   maintained upstream; please refer to the `Dune manual
   <https://dune.readthedocs.io/>`_ for up-to-date information. The
   documentation below is up to date for Dune 3.21

Building a Rocq project with Dune requires setting up a Dune project
for your files. This involves adding a ``dune-project`` and
``pkg.opam`` file to the root (``pkg.opam`` can be empty or generated
by Dune itself), and then providing ``dune`` files in the directories
your ``.v`` files are placed. For the experimental version "0.11" of
the Rocq Dune language, Rocq library stanzas look like:

.. code:: scheme

    (rocq.theory
     (name <module_prefix>)
     (package <opam_package>)
     (synopsis <text>)
     (modules <ordered_set_lang>)
     (libraries <ocaml_libraries>)
     (flags <rocq_flags>))

This stanza will build all `.v` files in the given directory, wrapping
the library under ``<module_prefix>``. If you declare an
``<opam_package>``, an ``.install`` file for the library will be
generated; the optional ``(modules <ordered_set_lang>)`` field allows
you to filter the list of modules, and ``(libraries
<ocaml_libraries>)`` allows the Rocq theory depend on ML plugins. For
the moment, Dune relies on Rocq's standard mechanisms (such as
``ROCQPATH``) to locate installed Rocq libraries.

By default Dune will skip ``.v`` files present in subdirectories. In
order to enable the usual recursive organization of Rocq projects add

.. code:: scheme

    (include_subdirs qualified)

to your ``dune`` file.

Once your project is set up, `dune build` will generate the
`pkg.install` files and all the files necessary for the installation
of your project.

Note that projects using Dune to build need to use the compatibility
syntax for `Declare ML Module`, see example below:

.. example::

   A typical stanza for a Rocq plugin is split into two parts. An OCaml build directive, which is standard Dune:

   .. code:: scheme

       (library
        (name equations_plugin)
        (public_name equations.plugin)
        (flags :standard -warn-error -3-9-27-32-33-50)
        (libraries rocq-runtime.plugins.cc rocq-runtime.plugins.extraction))

       (rocq.pp (modules g_equations))

   And a Rocq-specific part that depends on it via the ``libraries`` field:

   .. code:: scheme

       (rocq.theory
        (name Equations) ; -R flag
        (package equations)
        (synopsis "Equations Plugin")
        (libraries rocq-runtime.plugins.extraction equations.plugin)
        (modules :standard \ IdDec NoCycle)) ; exclude some modules that don't build

       (include_subdirs qualified)

.. _rocqdep:

rocq dep: Computing Module dependencies
---------------------------------------

In order to compute module dependencies (to be used by ``make`` or
``dune``), Rocq provides the ``rocq dep`` tool.

``rocq dep`` computes inter-module dependencies for Rocq
programs, and prints the dependencies on the standard output in a
format readable by make. When a directory is given as argument, it is
recursively looked at.

Dependencies of Rocq modules are computed by looking at :cmd:`Require`
and :cmd:`Declare ML Module` commands.

See the man page of ``rocq dep`` for more details and options.

Both Dune and ``rocq makefile`` use ``rocq dep`` to compute the
dependencies among the files part of a Rocq project.

.. _rocqnative:

Split compilation of native computation files
---------------------------------------------

Rocq features a :tacn:`native_compute` tactic to provide fast computation in the
kernel. This process performs compilation of Rocq terms to OCaml programs using
the OCaml compiler, which may cause an important overhead. Hence native
compilation is an opt-in configure flag.

When native compilation is activated, Rocq generates the compiled files upfront,
i.e. during the ``rocq compile`` invocation on the corresponding ``.v`` file. This is
impractical because it means one must chose in advance whether they will use
a native-capable Rocq installation. In particular, activating native compilation
forces the recompilation of the whole Rocq installation. See
:ref:`command line options <command-line-options>` for more details.

A command ``rocq native-precompile`` is available. It allows
performing split native compilation by generating the native compute files out
of the compiled ``.vo`` file rather than out of the source ``.v`` file.

The ``rocq native-precompile`` command takes a name *file.vo* as argument and tries to
perform native compilation on it. It assumes that the Rocq libraries on which
*file.vo* depends have been first compiled to their native files, and will fail
otherwise. It accepts the ``-R``, ``-Q``, ``-I`` and ``-nI`` arguments with the
same semantics as if the native compilation process had been performed through
``rocq compile``. In particular, it means that:

+ ``-R`` and ``-Q`` are equivalent

+ ``-I`` is a no-op that is accepted only for scripting convenience

Using Rocq as a library
------------------------

It is possible to build custom Rocq executables - for example for
better debugging or custom static linking.

The preferred method is to use ``dune``:

::

   (executable
    (name my_toplevel)
    (libraries rocq-runtime.toplevel))

in a directory with `my_toplevel.ml` containing the main loop entry
point `Coqc.main()` or `Coqtop.(start_coq coqtop_toplevel)` (depending
on if you want `rocq compile` or `rocq repl` behaviour).

For example, to statically link |Ltac|, you can do:

::

   (executable
    (name my_toplevel)
    (libraries rocq-runtime.toplevel rocq-runtime.plugins.ltac))

and similarly for other plugins.

Embedded Rocq phrases inside |Latex| documents
-----------------------------------------------

When writing documentation about a proof development, one may want
to insert Rocq phrases inside a |Latex| document, possibly together
with the corresponding answers of the system. We provide a mechanical
way to process such Rocq phrases embedded in |Latex| files: the ``rocq tex``
filter. This filter extracts Rocq phrases embedded in |Latex| files,
evaluates them, and insert the outcome of the evaluation after each
phrase.

Starting with a file ``file.tex`` containing Rocq phrases, the ``rocq tex``
filter produces a file named ``file.v.tex`` with the Rocq outcome.

There are options to produce the Rocq parts in smaller font, italic,
between horizontal rules, etc. See the man page of ``rocq tex`` for more
details.


Man pages
---------

There are man pages for the commands ``rocq dep`` and ``rocq tex``. Man
pages are installed at installation time (see installation
instructions in file ``INSTALL``, step 6).
