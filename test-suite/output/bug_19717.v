Inductive foobar := Foo | Bar.

Fail Opaque foobar.
Fail Transparent foobar.
Fail Opaque Foo.
Fail Strategy opaque [foobar].

Goal True.
Proof.
  Fail with_strategy opaque [foobar] idtac.
Abort.
