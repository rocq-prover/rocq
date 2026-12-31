#!/usr/bin/env bash

# rocqchk must accept legitimate aliases of modules declaring a Private
# Inductive (including across files), while continuing to reject forged .vo
# files that eliminate a private inductive externally or mismatch mind_private
# across an alias.

set -e

D=misc/rocqchk-private-alias

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

rm -f "$D"/*.vo "$D"/*.vok "$D"/*.vos "$D"/*.glob

# (a) Cross-file honest alias of a module declaring a Private Inductive.
$coqc -noinit -R "$D" PrivateAlias "$D/Producer.v"
$coqc -noinit -R "$D" PrivateAlias "$D/Importer.v"
"$BIN"rocqchk -o -R "$D" PrivateAlias PrivateAlias.Importer

# Compile base libraries for the forged .vo checks.
$coqc -noinit -R "$D" PrivateAlias "$D/ForgeBase.v"
$coqc -noinit -R "$D" PrivateAlias "$D/ForgeExtMatch.v"

# (b) Positive control: re-marshaling without mutation must still be accepted.
mkdir -p "$tmp/out_noop"
ocaml "$D/forge.ml" "$D/ForgeBase.vo" "$tmp/out_noop/ForgeBase.vo" noop
"$BIN"rocqchk -o -R "$tmp/out_noop" PrivateAlias PrivateAlias.ForgeBase

check_rejected() {
  local mod="$1"
  local mode="$2"
  local expected="$3"
  local src="$mod.vo"
  local outdir="$tmp/out_$mode"
  local log="$tmp/$mode.log"

  mkdir -p "$outdir"
  ocaml "$D/forge.ml" "$D/$src" "$outdir/$src" "$mode"

  if "$BIN"rocqchk -o -R "$outdir" PrivateAlias "PrivateAlias.$mod" > "$log" 2>&1; then
    echo "rocqchk unexpectedly accepted forged $mod ($mode)"
    cat "$log"
    exit 1
  fi

  if ! grep -q "$expected" "$log"; then
    echo "unexpected rocqchk failure for forged $mod ($mode): expected '$expected'"
    cat "$log"
    exit 1
  fi
}

# (c) External pattern-match on a forged private inductive alias must be rejected.
check_rejected ForgeExtMatch both-private "CaseOnPrivateInd"

# (d) Forged alias where M.t is private and N.t is public must be rejected.
check_rejected ForgeBase m-priv-n-pub "Module typing error"

# (e) Forged alias where M.t is public and N.t is private must be rejected.
check_rejected ForgeBase m-pub-n-priv "Module typing error"
