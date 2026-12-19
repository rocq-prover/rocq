#!/usr/bin/env bash

set -e

export PATH=$BIN:$PATH
export OCAMLRUNPARAM=l=1M

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

cat > "$d/bug_6327.v" <<'EOV'
Definition Let_In_nat (v : nat) (f : nat -> nat) : nat := let x := v in f x.

Structure tagged_nat := tag { untag :> nat }.
Structure reified := reify { nat_of : tagged_nat }.

Definition const_tag n := tag n.
Definition let_in_tag := const_tag.
Canonical Structure add_tag n := let_in_tag n.

Canonical Structure reify_const n := reify (const_tag n).
Canonical Structure reify_let_in v (f : nat -> reified) :=
  reify (let_in_tag (Let_In_nat (nat_of v) (fun x => nat_of (f x)))).

Goal exists r, untag (nat_of r) = 0.
Proof.
  eexists.
  refine eq_refl.
Abort.
EOV

if ${coqc#"$BIN"} "$d/bug_6327.v" > "$d/out" 2>&1; then
  echo "bug_6327.v should not compile"
  exit 1
fi
cat "$d/out"
grep -q "Stack overflow" "$d/out"
