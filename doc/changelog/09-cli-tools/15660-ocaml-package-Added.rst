- **Added:**
  ``rocq makefile`` and ``coq_makefile`` accept a repeatable
  ``-ocaml-package`` option (also accepted as ``-ocaml-package``) which declares OCaml/findlib dependencies of
  the project's plugins. These packages are added to the initial value of
  ``CAMLPKGS`` and to the ``requires`` field of the generated ``META`` file
  (`#15660 <https://github.com/rocq-prover/rocq/issues/15660>`_,
  by Dengqi).
