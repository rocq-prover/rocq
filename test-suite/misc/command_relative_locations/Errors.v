Definition a := 1.

(* Locations of a warning and an error in later commands. *)
  #[deprecated(since="X")] Definition d := 1.
Definition e :=
   d.
Lemma z : True.
Proof.
  exact
    (a + tt).
Qed.
