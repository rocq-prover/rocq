Unset Elimination Schemes.

Inductive flag : Set := yes | no.

Module M.
  Inductive t : Set := c1 | c2.
End M.

Module N := M.

Definition bad (x : N.t) : flag :=
  match x with
  | N.c1 => yes
  | N.c2 => no
  end.
