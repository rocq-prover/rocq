Module Type T. Parameter Inline v : Prop. End T.
Module F (A:T). Definition w := A.v. End F.
Module N0. End N0.
Fail Module B0 := F N0.
