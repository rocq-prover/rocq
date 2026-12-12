Module M.
  Private Inductive t := c1 | c2.
  Definition f (x : t) : bool := match x with c1 => false | c2 => true end.
End M.

Module N := M.
