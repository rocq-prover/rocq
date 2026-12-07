- **Changed:**
  :tacn:`dependent rewrite` now succeeds on equalities between nested
  dependent pairs whose inner type family mentions a component of an
  outer pair, instead of failing to find a well-typed generalization.
  As a consequence, :tacn:`inversion` may substitute such index
  equations where it used to leave them unchanged
  (`#22974 <https://github.com/rocq-prover/rocq/pull/22974>`_,
  by Pierre-Marie Pédrot).
