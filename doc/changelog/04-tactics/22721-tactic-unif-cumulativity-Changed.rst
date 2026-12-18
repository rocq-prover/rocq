- **Changed:**
  the unification of tactics such as :tacn:`apply` and :tacn:`auto`
  compares universes up to cumulativity in more cases instead of identifying them:
  the types of the records of two projections (e.g. instances of a cumulative record type)
  and the type of a hint with an open goal in :tacn:`auto`;
  the universes of statements proved with them can stay more general
  (`#22721 <https://github.com/rocq-prover/rocq/pull/22721>`_,
  by Matthieu Sozeau).
