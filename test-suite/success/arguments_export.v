Require Import Ltac2.Ltac2.

(** Tests for locality attributes on the [Arguments] command.

    The effects of [Arguments] (implicit arguments, scopes, renaming, ...) are
    registered in global tables which are keyed by the locality of the command.
    A [local] [Arguments] only has an effect inside the module it appears in,
    while a [global] one (the default outside sections) always has an effect.
    An [export] one only has an effect after the module is imported.

    The section cases are the discriminating ones: the effects of a local
    [Arguments] (the default in a section) disappear when the section is closed,
    while those of an [export] or [global] one survive. *)

(* infrastructure for testing bidi
   (we box because "f true : nat" is accepted by doing "bool2nat (f true)"
   instead of "f (bool2nat true)" when the bidi hint is off) *)
Coercion bool2nat (b:bool) := if b then 0 else 1.
Record Box A := box { unbox : A }.
Arguments box {_} &.

Ltac2 Type exn ::= [ DidntReduce (constr) ].

Abbreviation reduces x :=
  ltac2:(let x := open_constr:($preterm:x) in
         let v := eval simpl in $x in
         if Constr.equal x v then Control.throw (DidntReduce v)
         else exact tt)
  (only parsing).

(* The definitions below are all the identity function (forall A, A -> A).
   When the first argument [A] is implicit, [f tt] succeeds (with [A]
   instantiated by [unit]), otherwise it fails. *)

Module M.
  Definition fDefault (A : Type) (x : A) := x.
  Definition fLocal (A : Type) (x : A) := x.
  Definition fExport (A : Type) (x : A) := x.
  Definition fGlobal (A : Type) (x : A) := x.

  Arguments fDefault / [A] & x.
  #[local] Arguments fLocal / [A] & x.
  #[export] Arguments fExport / [A] & x.
  #[global] Arguments fGlobal / [A] & x.
End M.

(* default (SuperGlobal): the implicit argument and bidi hint are available outside the module *)
Check (M.fDefault tt).
Check M.fDefault (box true) : Box nat.
Check reduces M.fDefault.

(* local: the implicit argument is not available outside the module *)
Fail Check (M.fLocal tt).
Fail Check M.fLocal _ (box true) : Box nat.
Fail Check reduces M.fLocal.

(* export: the implicit argument is not available without importing *)
Fail Check (M.fExport tt).
Fail Check M.fExport _ (box true) : Box nat.
Fail Check reduces M.fExport.

(* global: the implicit argument is available outside the module *)
Check (M.fGlobal tt).
Check M.fGlobal (box true) : Box nat.
Check reduces M.fGlobal.

Arguments M.fGlobal _ _ / : clear implicits, clear bidirectionality hint.

Import M.

(* local: the implicit argument is not available outside the module even after import *)
Fail Check (M.fLocal tt).
Fail Check M.fLocal _ (box true) : Box nat.
Fail Check reduces M.fLocal.

(* export: the implcit argument is available after importing *)
Check (M.fExport tt).
Check M.fExport (box true) : Box nat.
Check reduces M.fExport.

(* global: the implicit argument is unchanged by importing *)
Fail Check (M.fGlobal tt).
Fail Check M.fGlobal _ (box true) : Box nat.
Fail Check reduces M.fGlobal.

Section S.

  Definition fdef (A : Type) (x : A) := x.
  Definition floc (A : Type) (x : A) := x.
  Definition fglo (A : Type) (x : A) := x.
  Definition fexp (A : Type) (x : A) := x.

  Variable T : Type.
  Definition gdef (x:T) := x.
  Definition gloc (x:T) := x.
  Definition gglo (x:T) := x.
  Definition gexp (x:T) := x.

  (* the default is local in a section *)
  Arguments fdef / [A] & x.
  Arguments gdef / & {_}.
  #[local] Arguments floc / [A] & x.
  #[local] Arguments gloc / & {_}.
  #[global] Arguments fglo / [A] & x.
  #[global] Arguments gglo / & {_}.
  #[export] Arguments fexp / [A] & x.
  #[export] Arguments gexp / & {_}.

  Check (fdef tt).
  Check (fdef (box true) : Box nat).
  Check reduces fdef.
  Check (gdef : T).
  Check reduces (@gdef).
  Check (floc tt).
  Check (floc (box true) : Box nat).
  Check reduces floc.
  Check (gloc : T).
  Check reduces (@gloc).
  Check (fglo tt).
  Check (fglo (box true) : Box nat).
  Check reduces fglo.
  Check (gglo : T).
  Check reduces (@gglo).
  Check (fexp tt).
  Check (fexp (box true) : Box nat).
  Check reduces fexp.
  Check (gexp : T).
  Check reduces (@gexp).

End S.

(* the effects of the default and [local] [Arguments] do not survive the section *)
Fail Check (fdef tt).
Fail Check (fdef _ (box true) : Box nat).
Fail Check reduces fdef.
Check gdef unit : unit -> unit.
Fail Check (@gdef _ (box true) : Box nat).
Fail Check reduces (@gdef _).
Fail Check (floc tt).
Fail Check (floc _ (box true) : Box nat).
Fail Check reduces floc.
Check gloc unit : unit -> unit.
Fail Check (@gloc _ (box true) : Box nat).
Fail Check reduces (@gloc _).

(* the effects of [global] and [export] [Arguments] survive the section *)
Check (fglo tt).
Check (fglo (box true) : Box nat).
Check reduces fglo.
Check (fexp tt).
Check (fexp (box true) : Box nat).
Check reduces fexp.
Check gglo unit : unit.
Check (@gglo _ (box true) : Box nat).
Fail Check reduces (@gglo).
Check reduces (@gglo _).
Check gexp unit : unit.
Check (@gexp _ (box true) : Box nat).
Fail Check reduces (@gexp).
Check reduces (@gexp _).
