#!/usr/bin/env bash
# The refusal of a variable (Var) by rocqchk's check of discharged opaque
# proofs (checker/checkDischargedKeys.ml: find_keys, meet_leaf) on a forged
# file.
#
# misc/rocqchk-discharged/Var.v: Variable n : nat, k0 := n, k2 := k0 + k0,
# and L : n = n proved by let _ : k2 = k2 := eq_refl in eq_refl n, which
# binds k2 n and k0 n. The forged file names the n of eq_refl n, in L's
# stored proof, rocqchk_block_0 (forge.ml var), which cooking leaves as the
# variable it is.
#
# The stock check refuses the cooked body: it types the variable
# rocqchk_block_0 in an environment that holds none (UnboundVar). The
# rewritten check names the first variable of the named block, n,
# rocqchk_block_0 (CheckDischarged.block_id) in its environment: without the
# refusal, the variable of the body is that one, eq_refl n has type n = n,
# and it accepts. find_keys falls back on a Var in the terms that it reads,
# so the stock check decides L.
. misc/rocqchk-discharged/common.sh

compile "$D/Var.v" Var
forge var Var L n rocqchk_block_0
accepts Var L
stock_refuses forged Var 'Type error: UnboundVarrocqchk_block_0' "the forged file is not refused as it was made to be"
same_verdict forged Var
decided forged Var L "the stock check ran for"
