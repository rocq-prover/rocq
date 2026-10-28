- **Changed:**
  the head constant, inductive type or constructor of a pattern is
  now matched syntactically, its universe instance being unified level
  by level with the one of the subterm: the flexible universes of the
  pattern no longer stay in the goal after ``rewrite``, ``case`` or
  ``elim``, and a pattern whose head names a rigid universe different
  from the one of the subterm no longer matches it
  (`#23056 <https://github.com/rocq-prover/rocq/pull/23056>`_,
  by Matthieu Sozeau).
