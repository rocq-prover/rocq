#!/usr/bin/env bash

# rocqchk must refuse a library that makes a registration of a primitive
# type that coqc does not make. The typing of a primitive literal
# uses the registered constant: with int : Set := Empty_set registered as
# the int63 type, Int 0 has the type int, and a match on it proves False.
# In each case of register-type/, forge.ml adds such a registration of the
# int63 type. In donor, sealed, functor and dual it also gives z (zero in
# donor) the body Int 0:
# - donor: the definition int.
# - sealed: M.int, a parameter in the type of M, which M defines.
# - functor: R.M.int, where R := F N. Only the type of R declares it, as a
#   parameter, and N defines int.
# - dual: the parameter int, with the canonical name of the definition N.int.
# - other: int of the earlier library Base.
# - twice: MI.int of honest/Lib.v, which registers it already.
# The libraries that coqc compiles, among them honest/Lib.v, must be
# accepted.

set -e

. misc/rocqchk-delta-alias/forge-lib.sh
ROOT=RegisterType
R=$D/register-type

not_a_parameter="is registered as the primitive type int63_type, but it is not a parameter"

C=$R/donor
F=$(forged_dir donor)
build "$C" Lib
accept donor "$C" Lib
forge int0 "$C/Lib.vo" "$F/Lib.vo" zero
forge register "$F/Lib.vo" "$F/Lib.vo" RegisterType.Lib.int
refuse donor "$not_a_parameter" "$F" Lib

# client_case <case> <error> <name> [<canonical>]: the forged Lib.vo of
# <case> registers <name>, with the canonical name <canonical> if it is
# given, and its forged Client.vo gives z the body Int 0.
client_case() {
  local name=$1 c=$R/$1 error=$2 f
  shift 2
  f=$(forged_dir "$name")
  build "$c" Lib Client
  accept $name "$c" Client
  forge register "$c/Lib.vo" "$f/Lib.vo" "$@"
  forge int0 "$c/Client.vo" "$f/Client.vo" z
  forge client "$f/Client.vo" "$f/Lib.vo" RegisterType.Lib "$f/Client.vo"
  refuse $name "$error" "$f" Client
}

client_case sealed "$not_a_parameter" RegisterType.Lib.M.int
client_case functor \
  "Retroknowledge registration for unknown constant RegisterType\.Lib\.R\.M\.int" \
  RegisterType.Lib.R.M.int
client_case dual \
  "is registered as the primitive type int63_type, but the registration gives it another canonical name, RegisterType\.Lib\.N\.int" \
  RegisterType.Lib.int RegisterType.Lib.N.int

C=$R/other
F=$(forged_dir other)
build "$C" Base Lib
accept other "$C" Lib
cp "$C/Base.vo" "$F/"
forge register "$C/Lib.vo" "$F/Lib.vo" RegisterType.Base.int
refuse other \
  "is registered as the primitive type int63_type, but an earlier library declares it" \
  "$F" Lib

# The forged library of case twice is made from the honest one.
C=$R/honest
F=$(forged_dir twice)
build "$C" Lib
accept honest "$C" Lib
forge register "$C/Lib.vo" "$F/Lib.vo" RegisterType.Lib.MI.int
refuse twice "is registered twice as a primitive type" "$F" Lib

exit $fail
