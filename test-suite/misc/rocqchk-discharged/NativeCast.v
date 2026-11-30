(* The file of misc/rocqchk_discharged_native_cast.sh. The body of L holds
   the key k2 n, the value of k2 holding k0 n twice, and the native cast
   ((nat : U) <<: Type@{v}), U unfolding to Set. rocq compile checks the
   cast inside the section, where n is a variable of the environment, and
   compares U with Type@{v} by CUMUL. rocqchk's stock check closes both
   types over the binder n of the cooked body, and compares fun n => U with
   fun n => Type@{v}, so U with Type@{v} by CONV, which refuses it. *)
Universe v.
Definition U : Type := Set.
Section S.
Variable n : nat.
Definition k0 : nat := n.
Definition k2 : nat := k0 + k0.
Lemma L : (k2 = k2) * Type@{v}. Proof. exact (eq_refl, ((nat : U) <<: Type@{v})). Qed.
End S.
