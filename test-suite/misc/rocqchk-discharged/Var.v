(* The honest file of misc/rocqchk_discharged_forged_var.sh. L binds k2 n
   and k0 n, the value of k2 holding k0 n twice, over the named block of n.
   The forged file names the n of eq_refl n, in L's stored proof,
   rocqchk_block_0. *)
Section S.
Variable n : nat.
Definition k0 : nat := n.
Definition k2 : nat := k0 + k0.
Lemma L : n = n. Proof. exact (let _ : k2 = k2 := eq_refl in @eq_refl nat n). Qed.
End S.
