Module Foo.
  Private Inductive foo := Foo | Bar.
End Foo.

Import Foo.

Module Type TB.
  Parameter to_bool : Foo.foo -> bool.
End TB.

Module Bar2 : TB.
  Include Foo.
  Definition to_bool b := match b with Foo => true | Bar => false end.
End Bar2.
