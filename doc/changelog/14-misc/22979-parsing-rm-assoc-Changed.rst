- **Changed:**
  format of the mlg rocqpp input files. Please remove all the
  ``LEFTA`` / ``RIGHTA`` / ``NONA`` associativity indications and
  replace them by proper use of ``SELF`` and ``NEXT`` in the rules
  (``SELF op NEXT`` for left associativity, ``NEXT op SELF`` for right
  associativity and ``NEXT op NEXT`` for no associativity ;
  ``SELF op SELF`` is ambiguous but will be parsed as right associative)
  (`#22979 <https://github.com/rocq-prover/rocq/pull/22979>`_,
  by Pierre Roux).
