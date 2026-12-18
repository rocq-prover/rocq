- **Fixed:**
  the unification of tactics such as :tacn:`apply` and :tacn:`auto`
  compares universes up to cumulativity in more cases instead of identifying them:
  the types of the records of two projections (e.g. instances of a cumulative record type)
  and the type of a hint with an open goal in :tacn:`auto`
  (`#23053 <https://github.com/rocq-prover/rocq/pull/23053>`_,
  by Matthieu Sozeau).
