Module M.
  Private Inductive t := c1 | c2.
End M.

Module N := M.
Module P := N.
