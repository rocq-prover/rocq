#!/usr/bin/env bash

# rocqchk accepts a module alias of a module that holds a Private Inductive,
# but it must not accept a library that matches on a private inductive type
# through Include, whether the including module is sealed or not.

set -e

D=misc/rocqchk-private-include-scope

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

rm -f "$D"/*.vo "$D"/*.vok "$D"/*.vos "$D"/*.glob

check_rejected() {
  local mod="$1"
  local log="$tmp/$mod.log"
  local compile_log="$tmp/$mod.compile.log"
  local status

  if $coqc -R "$D" PrivateIncludeScope "$D/$mod.v" > "$compile_log" 2>&1; then
    cat "$compile_log"
  else
    status=$?
    if [ "$status" -eq 1 ] &&
       grep -qE '^(Error: )?(Case analysis on private inductive [^[:space:]]+|case analysis on a private type) is not allowed\.$' "$compile_log"; then
      cat "$compile_log"
      return 0
    fi
    echo "unexpected compile failure for $mod (exit $status): expected private-inductive case-analysis refusal"
    cat "$compile_log"
    exit 1
  fi

  if "$BIN"rocqchk -o -R "$D" PrivateIncludeScope "PrivateIncludeScope.$mod" > "$log" 2>&1; then
    echo "rocqchk accepted a match on a private inductive type through Include in $mod"
    cat "$log"
    exit 1
  else
    status=$?
  fi

  if [ "$status" -ne 129 ] || ! grep -qFx "Fatal Error: Module typing error" "$log"; then
    echo "unexpected rocqchk failure for $mod (exit $status): expected exit 129 and 'Fatal Error: Module typing error'"
    cat "$log"
    exit 1
  fi
}

# Check both the FullStruct signature and the sealed Struct implementation.
check_rejected IncludeMatch
check_rejected SealedIncludeMatch
