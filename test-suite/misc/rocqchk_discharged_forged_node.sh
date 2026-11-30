#!/usr/bin/env bash
# The refusal of a node that the kernel's constructors do not build as it is
# by rocqchk's check of discharged opaque proofs
# (checker/checkDischargedKeys.ml: canonical, and its call in find_keys) on
# a forged file.
#
# misc/rocqchk-discharged/Node.v: Variable n : nat, k0 := n, k2 := k0 + k0,
# and L : n = n proved by let _ : k2 = k2 := eq_refl in
# (eq_refl n <: n = n), which binds k2 n and k0 n. The forged file stacks
# that VM cast, in L's stored proof, on a VM cast of eq_refl n to Prop:
# ((eq_refl n <: Prop) <: n = n), a stack that Constr.mkCast collapses to
# its outer cast, so that coqc never builds it (forge.ml cast). Cooking
# would rebuild the stack, and collapse it, where it puts the Rel of n in
# place of the variable n; the forged file holds that Rel already, so the
# cooked body holds the stack as it is.
#
# The stock check types both casts and refuses the inner one (ActualType).
# The rewritten check names n in its environment, so its substitution
# rebuilds both casts, and Constr.mkCast drops the inner one: without the
# refusal, it accepts. find_keys falls back on a node that the kernel's
# constructors do not build as it is, so the stock check decides L.
. misc/rocqchk-discharged/common.sh

compile "$D/Node.v" Node
forge cast Node L n
accepts Node L
stock_refuses forged Node 'Type error: ActualType' "the forged file is not refused as it was made to be"
same_verdict forged Node
decided forged Node L "the stock check ran for"
