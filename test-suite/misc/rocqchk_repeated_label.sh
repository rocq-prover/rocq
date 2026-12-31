#!/usr/bin/env bash

# rocqchk must refuse a structure that gives one label to two fields in one
# of the two namespaces of coqc. One holds the constants, the rewrite rule
# blocks and the types and constructors of inductive blocks. The other holds
# the modules and module types. The environment keeps the last field with a
# label, so the second field replaces the first after the fields between
# them were checked against it. rocqchk must also refuse an inductive block
# whose label is not the name of its first type: the environment names the
# block by its label, but the labels compared are the names of the types and
# constructors. In each case below, forge.ml forges the library, and relinks
# the client, if there is one, to the forged library:
# - axiom: Axiom ax : False, proof : False := ax and twin : unit := tt,
#   with twin labelled ax. The client proves False with proof.
# - registered: int : Set := Empty_set, zero : int := Int 0 and
#   boom : False := match zero return False with end, with int registered
#   as the int63 type and a parameter int : Set inserted before it. The
#   registration is checked on the parameter, the definition replaces it,
#   and the client proves False with boom.
# - modtype: two module types T and U, with U labelled T.
# - inductive: two inductive types I and J, with J labelled and named I.
# - typename: the same types, with J named K but still labelled J.
# - no-type: the same types, with no type in the block labelled J.
# - constructor: c : unit := tt and an inductive type K with the
#   constructor k, with k named c.
# The files that coqc compiles must be accepted, and so must shared/Lib.v,
# whose labels repeat as coqc lets them.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=RepeatedLabel
L=$D/repeated-label

# relink <case> <dir>: the forged Client.vo of case <case> in <dir>, with the
# forged Lib.vo in <dir> as its dependency.
relink() {
  local c=$L/$1 f=$2
  forge client "$c/Client.vo" "$f/Lib.vo" RepeatedLabel.Lib "$f/Client.vo"
}

objects="twice among its constants, inductive types, constructors and rewrite rules"
misnamed="declares an inductive block with the label J, which is not the name of its first type"

build "$L/shared" Lib
accept shared "$L/shared" Lib

C=$L/axiom
F=$(forged_dir axiom)
build "$C" Lib Client
accept axiom "$C" Lib Client
forge relabel "$C/Lib.vo" "$F/Lib.vo" twin ax
relink axiom "$F"
refuse axiom "RepeatedLabel\.Lib declares the label ax $objects" "$F" Lib Client

C=$L/registered
F=$(forged_dir registered)
build "$C" Lib Client
accept registered "$C" Lib Client
forge int0 "$C/Lib.vo" "$F/Lib.vo" zero
forge register "$F/Lib.vo" "$F/Lib.vo" RepeatedLabel.Lib.int
forge repeat-parameter "$F/Lib.vo" "$F/Lib.vo" int
relink registered "$F"
refuse registered "RepeatedLabel\.Lib declares the label int $objects" "$F" Lib Client

C=$L/modtype
F=$(forged_dir modtype)
build "$C" Lib Client
accept modtype "$C" Lib Client
forge relabel "$C/Lib.vo" "$F/Lib.vo" U T
relink modtype "$F"
refuse modtype \
  "RepeatedLabel\.Lib declares the label T twice among its modules and module types" \
  "$F" Lib Client

C=$L/inductive
F=$(forged_dir inductive)
build "$C" Lib
accept inductive "$C" Lib
forge rename-in-block "$C/Lib.vo" "$F/Lib.vo" J J I
forge relabel "$F/Lib.vo" "$F/Lib.vo" J I
refuse inductive "RepeatedLabel\.Lib declares the label I $objects" "$F" Lib

F=$(forged_dir typename)
forge rename-in-block "$C/Lib.vo" "$F/Lib.vo" J J K
refuse typename "RepeatedLabel\.Lib $misnamed" "$F" Lib

F=$(forged_dir no-type)
forge drop-types "$C/Lib.vo" "$F/Lib.vo" J
refuse no-type "RepeatedLabel\.Lib $misnamed" "$F" Lib

C=$L/constructor
F=$(forged_dir constructor)
build "$C" Lib
accept constructor "$C" Lib
forge rename-in-block "$C/Lib.vo" "$F/Lib.vo" K k c
refuse constructor "RepeatedLabel\.Lib declares the label c $objects" "$F" Lib

exit $fail
