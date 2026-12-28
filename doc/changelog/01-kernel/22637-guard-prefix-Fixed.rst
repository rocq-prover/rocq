- **Fixed:**
  The guard checker could accept fixpoints with an unguarded recursive call
  in the part of the body before the structural argument, when that call was
  erased by the weak-head reduction used to reach the structural argument
  (for instance in an unused local definition or in an argument discarded by
  beta-reduction)
  (fixes `#22637 <https://github.com/rocq-prover/rocq/issues/22637>`_,
  by Jeroen Bloemscheer).
