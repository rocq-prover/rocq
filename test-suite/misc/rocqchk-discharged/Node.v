(* The honest file of misc/rocqchk_discharged_forged_node.sh. L binds k2 n
   and k0 n, the value of k2 holding k0 n twice, over the named block of n,
   and holds the VM cast (eq_refl n <: n = n). The forged file stacks that
   cast, in L's stored proof, on a cast of eq_refl n to Prop. *)
Section S.
Variable n : nat.
Definition k0 : nat := n.
Definition k2 : nat := k0 + k0.
Lemma L : n = n. Proof. exact (let _ : k2 = k2 := eq_refl in (@eq_refl nat n <: n = n)). Qed.
End S.
