- **Changed:**
  equality functions in tactic infrastructure now take cast nodes
  into account, leading to minor behaviour differences in pattern
  selection functions. In practice most of the breaking instances
  were solved by replacing normal casts with volatile casts in the
  offending pattern
  (`#22910 <https://github.com/rocq-prover/rocq/pull/22910>`_,
  by Pierre-Marie Pédrot).
