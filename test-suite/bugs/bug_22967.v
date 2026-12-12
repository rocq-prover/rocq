Module M. Definition x := 0. End M.
Module M'. Definition x := 0. End M'.

Module Type T1. Include M. End T1.

Module Type T2. Declare Module Sub2 : T1. End T2.

Module Type T3.
  Declare Module Sub1 : T2.
  Definition y := Sub1.Sub2.x.
End T3.

Declare Module K : T3 with Module Sub1.Sub2 := M'.
Definition y := Eval unfold K.y in K.y.
(* Ill-formed constant K.Sub1.Sub2.x: expected canonical name foo.M'.x but found foo.M.x *)
