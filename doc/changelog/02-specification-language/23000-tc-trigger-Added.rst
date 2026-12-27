- **Added:**
  typeclass triggers: :cmd:`Arguments` accepts a `?` modifier, as in
  `Arguments f _ _ ? _ _`, telling the elaborator to solve the typeclass
  constraints occurring on the left of the `?` before type checking the
  arguments on its right (see :ref:`typeclass_triggers`); when combined with the
  bidirectionality hint `&`, `& ?` solves the constraints after unifying with
  the expected type, while `? &` solves them before; the trigger can be
  removed with the `clear typeclass trigger` modifier
  (`#23000 <https://github.com/rocq-prover/rocq/pull/23000>`_,
  by Enrico Tassi).
