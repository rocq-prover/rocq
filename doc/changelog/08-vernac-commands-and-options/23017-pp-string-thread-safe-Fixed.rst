- **Fixed:**
  ``Pp.string_of_ppcmds`` no longer shares a formatter between threads,
  fixing issues with concurrent printing of goals and messages
  (`#23017 <https://github.com/rocq-prover/rocq/pull/23017>`_,
  by Matthieu Sozeau).
