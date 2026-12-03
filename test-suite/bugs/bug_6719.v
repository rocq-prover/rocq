Declare ML Module "rocq-runtime.plugins.funind".

Inductive wrapper {T} :=
| wrap : T -> wrapper.

Fail Function f (n: nat) {measure id n} :=
  match n with
  | 0 => true
  | S n' =>
    let '(wrap p) := match n' with 0 => wrap true | S _ => wrap true end in
    p
  end.
