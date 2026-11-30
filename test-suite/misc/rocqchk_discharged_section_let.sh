#!/usr/bin/env bash
# coqchk/discharged_section_let.v, whose own test requires only that
# rocqchk accept it, must be decided by the rewritten check of
# checker/checkDischarged.ml: its section Let m, and the variable v whose
# type mentions m, stay binders of the body that the check rewrites
# (CheckDischarged.split), and a check that fell back on them would still
# be accepted there.
. misc/rocqchk-discharged/common.sh

compile coqchk/discharged_section_let.v Let
accepts Let L
