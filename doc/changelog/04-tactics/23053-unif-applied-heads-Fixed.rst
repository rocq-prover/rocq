- **Fixed:**
  the unification of tactics such as :tacn:`apply`, :tacn:`rewrite` and :tacn:`auto`
  compares universes up to cumulativity in more cases instead of identifying them:
  the types of the records of two projections (e.g. instances of a cumulative record type),
  the type of a hint with an open goal in :tacn:`auto`,
  and the heads of two applications without holes in keyed unification,
  which are compared according to the variances of the applied inductive type or constant
  (`#23053 <https://github.com/rocq-prover/rocq/pull/23053>`_,
  by Matthieu Sozeau).
