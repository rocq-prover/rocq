- **Fixed:**
  variance inference of an inductive which occurs nested in its constructors,
  as the argument of another inductive (e.g. ``list I``), which could infer a
  universe covariant and break subject reduction. The universes of such an
  inductive which are not irrelevant are now inferred invariant
  (`#22949 <https://github.com/rocq-prover/rocq/pull/22949>`_,
  fixes `#22947 <https://github.com/rocq-prover/rocq/issues/22947>`_,
  by Matthieu Sozeau).
