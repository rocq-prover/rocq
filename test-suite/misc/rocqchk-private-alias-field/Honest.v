Module M.
  Private Inductive t := c1 | c2.
  Definition f (x : t) : bool := match x with c1 => true | c2 => false end.
End M.

Module N := M.
