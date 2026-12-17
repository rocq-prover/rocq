- **Fixed:**
  anomaly (reported as "Tried to normalize ill-typed term" by reduction tactics)
  when matching a rewrite rule against an argument whose head is an evar, a
  let-in, a projection or a variable, seen under a binder
  (`#23050 <https://github.com/rocq-prover/rocq/pull/23050>`_,
  by Matthieu Sozeau).
