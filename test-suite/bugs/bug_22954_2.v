
Module ShouldAccept.
  Module Type TT. Inductive T := a | b. End TT.
  Module Type S. Declare Module T : TT. End S.
  Module Imp. Module T. Inductive T := a | b. End T. End Imp.
  Module Type SI := S with Module T := Imp.T.
  Module F (X : SI). End F.
  Module FI := F Imp.
End ShouldAccept.

Module ShouldReject.
  Unset Elimination Schemes.
  Module Type S. Module T. Inductive T : Prop := . End T. Module T' := T. End S.
  Module Imp. Module T. Inductive T : Prop := . End T. Module T'. Inductive T : Prop := . End T'. End Imp.
  Fail Module C1 : S := Imp.
End ShouldReject.
