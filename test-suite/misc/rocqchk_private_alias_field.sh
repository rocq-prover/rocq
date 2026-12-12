#!/usr/bin/env bash

# rocqchk checks the fields of a module alias of a module that holds a
# Private Inductive against the unlocked copy of the inductive, then bounds
# them by the aliased module (Subtyping.check_subtypes). A forged alias whose
# field f matches on the private inductive differently from the aliased
# module's f must be refused, while the unforged library is accepted.

set -e

D=misc/rocqchk-private-alias-field

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

mkdir -p "$tmp/honest" "$tmp/swapped" "$tmp/forged"
cp "$D/Honest.v" "$tmp/honest/G.v"
cp "$D/Swapped.v" "$tmp/swapped/G.v"
$coqc -R "$tmp/honest" PrivateAliasField "$tmp/honest/G.v"
$coqc -R "$tmp/swapped" PrivateAliasField "$tmp/swapped/G.v"

# Positive control: the unforged library is accepted.
"$BIN"rocqchk -o -R "$tmp/honest" PrivateAliasField PrivateAliasField.G

ocaml "$D/graft.ml" "$tmp/honest/G.vo" "$tmp/swapped/G.vo" "$tmp/forged/G.vo"

if "$BIN"rocqchk -o -R "$tmp/forged" PrivateAliasField PrivateAliasField.G > "$tmp/forged.log" 2>&1; then
  echo "rocqchk accepted a forged alias field that matches on a private inductive"
  cat "$tmp/forged.log"
  exit 1
else
  status=$?
fi

if [ "$status" -ne 129 ] || ! grep -qFx "Fatal Error: Module typing error" "$tmp/forged.log"; then
  echo "unexpected rocqchk failure for the forged alias field (exit $status)"
  cat "$tmp/forged.log"
  exit 1
fi
