#!/usr/bin/env bash

# rocqchk must refuse declaration aliases that coqc never writes:
# - parameter: M2.c becomes an alias of M1.c in the type of M2, where both
#   are declared-only, M1.c := true and M2.c := false; a client proves False.
# - label: in a functor F (P : S), F.k := P.X.d becomes an alias of P.X.d,
#   which F A turns into an alias of A.X.k := true instead of A.X.d := false;
#   a client proves False.
# - missing-const: X.d becomes an alias of Y.d, declared after X, so the
#   target is not yet in the environment when X.d is checked.
# - missing-ind: X.I becomes an alias of Y.I, declared after X, so the
#   target is not yet in the environment when X.I is checked.
# - chained-const: X.d becomes an alias of Z.d, itself an alias of Y.d.
# - chained-ind: X.I becomes an alias of Z.I, itself an alias of Y.I.
#   In both chained cases, the target is already in the environment but is
#   not canonical.
# See misc/rocqchk_delta_alias.sh for forged aliases between definitions.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=ForgedAliases

for case in parameter label; do
  C=$D/$case
  F=$(forged_dir $case)
  build "$C/honest" Lib Client
  build "$C/donor" Lib Client
  forge $case "$C/honest/Lib.vo" "$F/Lib.vo"
  forge client "$C/donor/Client.vo" "$F/Lib.vo" "$ROOT.Lib" "$F/Client.vo"
  accept $case "$C/honest" Lib Client
  refuse "$case-lib" "Module typing error" "$F" Lib
  refuse $case "Module typing error" "$F" Lib Client
done

for case in missing-const chained-const missing-ind chained-ind; do
  C=$D/$case
  F=$(forged_dir $case)
  build "$C/honest" Lib
  forge $case "$C/honest/Lib.vo" "$F/Lib.vo"
  accept $case "$C/honest" Lib
  refuse $case "Module typing error" "$F" Lib
done
exit $fail
