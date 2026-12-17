Set Universe Polymorphism.

Fail
#[refine]
Definition T@{s ; +} :=
  let U := _ in
  fun (A : U) (x : A) =>
    let _ : Type := A in
    let _ : U = Univ@{s; _} := eq_refl in
    unit.
(* This should fail during elaboration already, hence the #[refine] *)
