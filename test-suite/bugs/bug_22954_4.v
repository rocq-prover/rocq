Module Type E. End E.
Module E0. End E0.
Create HintDb db.
Module M.
  Module F (Y : E).
    Axiom a : nat.
    Axiom b : a = 0.
    #[export] Hint Resolve b : db.
  End F.
End M.
Module M' := M.
Module A := M'.F E0.
Import A.
Goal A.a = 0.
Proof.
  auto with db.
Qed.
