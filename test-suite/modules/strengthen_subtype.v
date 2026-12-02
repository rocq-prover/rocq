Module Type T. Parameter x : Prop. End T.
Module M : T. Definition x := forall P : Prop, P. End M.

(* parameterised module type *)
Module Type S (X : T). Definition x := X.x. End S.
Module F (X : T) (Y : S X). End F.
Module FM := F M M.

(* plain module type naming M directly *)
Module Type U. Definition x := M.x. End U.
Module G (Y : U). End G.
Module GM := G M.
