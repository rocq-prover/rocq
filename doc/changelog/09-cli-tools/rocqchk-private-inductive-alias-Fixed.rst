- **Fixed:**
  ``rocqchk`` refused a module alias (``Module N := M.``) of a module that
  declares a ``Private Inductive`` type, with an error on the private status
  of the inductive type. ``rocqchk`` now accepts such aliases. It still
  refuses any other difference in privacy between an inductive type and its
  alias, and it still refuses pattern matching on a private inductive type
  outside its module.
