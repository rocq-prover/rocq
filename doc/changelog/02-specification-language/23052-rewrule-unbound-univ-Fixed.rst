- **Fixed:**
  a rewrite rule whose replacement mentions a universe or sort variable of the pattern
  that the rule does not bind (an anonymous one, e.g. the universe of ``L`` in
  ``id _ (L ?A) => L@{_} ?A``) is rejected; it was accepted and its reduction produced
  ill-formed terms
  (`#23052 <https://github.com/rocq-prover/rocq/pull/23052>`_,
  by Matthieu Sozeau).
