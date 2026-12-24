- **Changed:**
  constants and inductive types declared in a section with polymorphic
  universes only quantify over the section universes they use, and those
  related to them by the section constraints, instead of all of them
  (`#23060 <https://github.com/rocq-prover/rocq/pull/23060>`_,
  by Matthieu Sozeau).
