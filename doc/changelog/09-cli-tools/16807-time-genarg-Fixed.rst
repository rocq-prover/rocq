- **Fixed:**
  ``coqc -time`` (and ``rocq compile -time``) printed
  ``<genarg:identref>`` in place of the identifier argument of the
  ``Derive`` command, and ``<genarg:open_binders>`` in place of its
  binder argument. Vernac-level ``identref`` arguments now have a
  registered printer, and ``open_binders`` arguments have registered
  printing at all levels, so the echoed command shows the actual
  binders and identifier
  (fixes `#16807 <https://github.com/rocq-prover/rocq/issues/16807>`_,
  by MxGhadimi).
