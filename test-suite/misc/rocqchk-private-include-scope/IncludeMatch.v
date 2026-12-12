Module Foo.
  Private Inductive foo := Foo | Bar.
End Foo.

Import Foo.

Module Bar.
  Include Foo.
  Definition to_bool b := match b with Foo => true | Bar => false end.
End Bar.
