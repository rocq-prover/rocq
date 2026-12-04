- **Added:**
  During universe annotation or universe declaration, if no `;` is provided, then the presence or absence of `+` applies to both qualities and universe levels. For example:
  - `@{+}` is equivalent to `@{+;+}`
  - `@{}` is equivalent to `@{;}`
  - `@{u +}` is equivalent to `@{+;u +}`

  Changes made to the parsing of `univ_annot`, `univ_decl`, `cumul_univ_decl` and `univ_name_list`
  (`#22802 <https://github.com/rocq-prover/rocq/pull/22802>`_,
  by Alex Martinez Rivera).
