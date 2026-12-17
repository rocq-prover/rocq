Set Universe Polymorphism.

Section S.
  Universes u w x y.
  Constraint x = y.
  Constraint u < w.
  Constraint w = x.
  Constraint u <= Set.
  Fail Constraint x <= Set.
End S.

Section S.
  Universes u w x y.
  Constraint y = x.
  Constraint u < w.
  Constraint x = w.
  Constraint u <= Set.
  Fail Constraint x <= Set.
End S.
