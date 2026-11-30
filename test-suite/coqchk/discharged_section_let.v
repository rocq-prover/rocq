(* rocqchk must accept this file. The discharged body of L holds the
   applications of k2, k0 and c to the section variable n, which the check
   of checker/checkDischarged.ml can bind (the value of k2 holds k0 n
   twice). The statement of L substitutes the section Let m, while the body
   keeps it, and the type of the section variable v depends on m, so m and
   v stay binders of the body that this check rewrites. *)
Section S.
Variable n : nat.
Definition k0 := n.
Definition k2 := k0 + k0.
Let m := S n.
Variable v : m = m.
Definition c := m + m.
Lemma L : v = v -> c = m + m.
Proof. intros _. exact (let _ : k2 = k2 := eq_refl in eq_refl). Qed.
End S.
