
Module Version1.
  Module M. Definition v := 0. End M.
  Module Type U. Include M. End U.
  Module G (X : U). Definition z := X.v. End G.
  Module Z. Definition v := 0. End Z.
  Comments.
  Module GZ := G Z.

  Definition foo := Eval unfold GZ.z in GZ.z.
  (* Error: Ill-formed constant Z.V.v: expected canonical name Z.V.v but found Z.W.v *)
End Version1.

Module Version2.
  Module M. Definition v := 0. End M.
  Module Type U. Module V := M. End U.
  Module G (X : U). Definition z := X.V.v. End G.
  Module Z. Module V. Definition v := 0. End V. End Z.
  Module GZ := G Z.

  Definition foo := Eval unfold GZ.z in GZ.z.
End Version2.

Module Version3.
  Module M. Definition v := 0. End M.
  Module Type U. Include M. End U.
  Module G (X : U). Definition z := X.v. End G.
  Module Z. Definition v := 0. End Z.
  Module GZ := G Z.

  Definition foo := Eval unfold GZ.z in GZ.z.
End Version3.
