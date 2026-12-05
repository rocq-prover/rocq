- **Added:**
  ``Ltac2.Control.throw_invalid_argumentf``,
  ``Ltac2.Control.throw_out_of_boundsf``,
  ``Ltac2.Control.assert_valid_argumentf``, ``Ltac2.Control.assert_boundsf``, and
  ``Ltac2.Control.backtrack_tactic_failuref``, variants of the same functions
  without the ``f`` that take printf formats instead of strings, as in
  ``backtrack_tactic_failuref "Expected equality %t = %t" a b``.
  Their format notations are available after ``Import Ltac2.Control``
  (`#20186 <https://github.com/rocq-prover/rocq/pull/20186>`_,
  by Jason Gross).
