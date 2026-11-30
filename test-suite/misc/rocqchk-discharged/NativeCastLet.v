(* The kept-Let case of misc/rocqchk_discharged_native_cast.sh. The section
   Let m holds the native cast ((nat : U) <<: Type@{v}), U := Set, and stays
   a let-in binder of the body under the named variable n
   (CheckDischarged.split). L's statement does not mention m, so rocqchk
   accepts the statement; the stock check then types m's value under the
   binder n (CONV, refusing Set = v), while the rewritten check would type
   it over the named variable n (CUMUL, accepting Set <= v). Because kept
   Lets stay in sp.rest, find_keys's scan falls back on the native cast here
   too. *)
Universe v.
Definition U : Type := Set.
Section S.
Variable n : nat.
Definition k0 : nat := n.
Definition k2 : nat := k0 + k0.
Let m : Type@{v} := ((nat : U) <<: Type@{v}).
Lemma L : (k2 = k2) * Type@{v}. Proof. exact (eq_refl, m). Qed.
End S.
