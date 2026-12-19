- **Added:**
  the following commands now support attribute :attr:`export`:
  :cmd:`Declare Reduction`, :cmd:`Strategy`, :cmd:`Opaque`, :cmd:`Transparent`,
  :cmd:`Generalizable`, :cmd:`Create HintDb`, :cmd:`Create Rewrite HintDb`
  and :cmd:`Declare Scope`.

  The following commands understood :attr:`global` to mean :attr:`export`,
  now support :attr:`export` and deprecate using :attr:`global`:
  :cmd:`Open Scope`, :cmd:`Close Scope`, :cmd:`Notation`, :cmd:`Reserved Notation`,
  :cmd:`Number Notation`, :cmd:`String Notation`, :cmd:`Coercion`, :cmd:`Identity Coercion`,
  :cmd:`Ltac2 Notation`, :cmd:`Tactic Notation`, :cmd:`Delimit Scope`, :cmd:`Bind Scope`,
  :cmd:`Enable Notation`, :cmd:`Disable Notation`,
  (`#23039 <https://github.com/rocq-prover/rocq/pull/23039>`_,
  by Gaëtan Gilbert).
