#!/usr/bin/env bash
# A native cast in an opaque proof made inside a section, which rocqchk's
# check of discharged opaque proofs (checker/checkDischarged.ml) leaves to
# the stock check (checker/checkDischargedKeys.ml: find_keys).
#
# misc/rocqchk-discharged/NativeCast.v holds an honest L whose body holds
# the key k2 n and the native cast ((nat : U) <<: Type@{v}), U := Set. The
# stock check closes the two types of a native cast over the whole rel
# context (Nativeconv.native_conv), here the binder n of the cooked body,
# and compares fun n => U with fun n => Type@{v}: U with Type@{v} by CONV,
# Set = v, which it refuses. Over the named variable n, the rewritten check
# would close them over nothing and compare U with Type@{v} by CUMUL,
# Set <= v, which it accepts.
#
# misc/rocqchk-discharged/NativeCastLet.v puts the same native cast in a
# section Let m, which stays a let-in binder of the body under n
# (CheckDischarged.split) and is scanned as part of sp.rest; L's statement
# does not mention m.
#
# For both files, rocqchk must give L the verdict and the output of the
# stock check alone, and the stock check must decide L. Without the
# fallback on a native cast, the native-compiler warning that the rewritten
# check prints at the cast makes rocqchk drop that check
# (CheckDischarged.accepted_silently), so this test passes there too; it
# fails where the rewritten check accepts a native cast in silence.
. misc/rocqchk-discharged/common.sh

status=0
for f in NativeCast NativeCastLet; do
  compile "$D/$f.v" "$f"
  ( same_verdict honest "$f"
    decided honest "$f" L "the stock check ran for" ) || status=1
done
exit $status
