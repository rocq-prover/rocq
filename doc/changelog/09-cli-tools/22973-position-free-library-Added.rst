- **Added:**
  :n:`-position-free-library` command line option of :n:`rocq compile`,
  which removes source positions from the library objects that provide an
  erasure function (constants, inductive types and notations, with hints and Ltac to follow;
  Ltac2 and other plugin objects are not covered), so that edits which only move source
  positions leave the ``.vo`` file unchanged; imported declarations then
  lose their source position (:cmd:`About`).
  Libraries whose compiled form is shared differently in memory
  can still differ (`#22973 <https://github.com/rocq-prover/rocq/pull/22973>`_, fixes `#22826 <https://github.com/rocq-prover/rocq/issues/22826>`_,
  by zitrono).
