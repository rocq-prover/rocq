- **Fixed:**
  ``rw [pattern]/=`` and ``rw /def`` now act on the matched subterm of the
  goal when it is the instance of the pattern up to universes, and
  ``rw [pattern]/=``, ``rw /def`` and ``rw -/term`` keep the universe
  constraints obtained by matching; ``rw [pattern]/=`` could leave universe
  polymorphic instances of the pattern without their constraints, making the
  proof ill-typed at ``Qed``
  (`#23051 <https://github.com/rocq-prover/rocq/pull/23051>`_,
  by Matthieu Sozeau).
