Module M.
  Private Inductive t := c1 | c2.
  Definition tag (x : t) : bool :=
    match x with
    | c1 => true
    | c2 => false
    end.
End M.

Module N := M.

Definition use_tag : bool := N.tag N.c1.

Fail Definition ext_match (x : N.t) :=
  match x with
  | N.c1 => true
  | N.c2 => false
  end.
