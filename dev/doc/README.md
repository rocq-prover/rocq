# Beginner's guide to hacking Rocq

## Getting dependencies

See the first section of [`INSTALL.md`](../../INSTALL.md).  Developers are
recommended to use a recent OCaml version, which they can get through
opam or Nix, in particular.

## Configuring Dune caching and default verbosity

There are several configuration settings that you can control globally
by creating a Dune configuration file (see `man dune-config` to learn
more). This file is generally located in `~/.config/dune/config` (this
is system-dependent). It should start with the version of the Dune
language used (by the configuration file---which can be different from
the one used in the Rocq repository), e.g.:

```
(lang dune 3.21)
```

- You will get faster rebuilds if you enable Dune caching. This is
  true in all cases, but even more so when using the targets in
  `Makefile` (see below).

  To set up Dune caching, you should append the following line to your
  Dune configuration file:

  ```
  (cache enabled)
  ```

  Note that by default, Dune caching will use up to 10GB of disk size.
  See the [official documentation](https://dune.readthedocs.io/en/stable/caching.html#on-disk-size)
  to learn how to change the default.

- Dune is not very verbose by default. If you want to change the
  behavior to a more verbose one, you may append the following line to
  your Dune configuration file:

  ```
  (display short)
  ```

## Building `rocq` binary

We recommend that you use the targets in the `Makefile`. Calling `make` will
show the available targets. See [`build-system.dune.md`](build-system.dune.md)
to learn more about them.

```
$ git clone https://github.com/rocq-prover/rocq.git
$ cd coq
$ make
    # to get an idea of the available targets
$ make check
   # build all OCaml files as fast as possible
$ make world
    # build coq and the complete stdlib and setup it for use under _build/install/default
    # In particular, you may run, e.g., coq_makefile from _build/install/default
    # to build some test project
$ dune exec -- rocq test.v
    # compile file test.v
    # The "rocq" shim will be updated if needed,
    # but not the worker binary and not the corelib .vo files
```

When running the `make` targets above, you may set
`DUNEOPT=--display=short` for a more verbose build
(and use eg `dune exec --display=short -- rocq test.v` when calling dune directly)
(not required if you have already set the default verbosity globally
as described in the previous section).

To learn how to run the test suite, you can read
[`test-suite/README.md`](../../test-suite/README.md).

## Rocq functions of interest
- `Coqtop.start`: This function is the main entry point of coqtop.
- `Coqtop.parse_args `: This function is responsible for parsing command-line arguments.
- `Coqloop.loop`: This function implements the read-eval-print loop.
- `Vernacentries.interp`: This function is called to execute the Vernacular command user have typed.
                       It dispatches the control to specific functions handling different Vernacular command.
- `Vernacentries.vernac_check_may_eval`: This function handles the `Check ...` command.


## Development environment + tooling

- [`Merlin`](https://github.com/ocaml/merlin) for autocomplete.
- [Wiki pages on tooling containing `emacs`, `vim`, and `git` information](https://github.com/rocq-prover/rocq/wiki/DevelSetup)
- [`ocamlformat`](https://github.com/ocaml-ppx/ocamlformat) provides
  support for automatic formatting of OCaml code. To use it please run
  `dune build @fmt`, see `ocamlformat`'s documentation for more help.

### Plugin development

To compile Rocq plugins, install OCaml and Rocq together with the Rocq
development headers. Installing from source or via OPAM includes these
headers. System packages may ship them separately (for example, Ubuntu
provides them in `libcoq-ocaml-dev`).

The following OPAM commands install Merlin and Tuareg for editor support:

```shell
opam install merlin               # prints instructions for vim and emacs
opam install tuareg               # syntax highlighting for OCaml
opam user-setup install           # automatically configures editors for merlin
```

For Emacs, this line makes Tuareg recognize `.mlg` files:

```elisp
(add-to-list 'auto-mode-alist '("\\.mlg$" . tuareg-mode) t)
```

When using [`vscoq`](https://github.com/coq-community/vscoq), open the
project's `_CoqProject` file at the project root, or set
`coqtop.coqProjectRoot`, so vscoq loads the extension's project settings.

To build the first plugin tutorial from a Rocq checkout:

```shell
cd doc/plugin_tutorial/tuto0
make .merlin                # run before opening .ml files in your editor
make                        # build
```

The tutorial itself is in [`doc/plugin_tutorial/README.md`](../../doc/plugin_tutorial/README.md).

## A note about rlwrap

When using `rlwrap rocq repl` make sure the version of `rlwrap` is at least
`0.42`, otherwise you will get

```
rlwrap: error: Couldn't read completions from /usr/share/rlwrap/completions/coqtop: No such file or directory
```

If this happens either update or use an alternate readline wrapper like `ledit`.
