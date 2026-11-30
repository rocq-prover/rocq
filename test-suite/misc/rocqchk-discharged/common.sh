# Shared by the misc/rocqchk_discharged_*.sh tests that run rocqchk on the
# files of this directory, honest or forged by forge.ml, to see which check
# decides an opaque proof made inside a section (checker/checkDischarged.ml).
# Each sources it from test-suite/, where the misc rule runs it with $coqc
# and $BIN exported.
#
# The rewritten check, the try, runs only with the VM off, rocqchk's
# default, and only while every debug component that is on is one that it
# vouches for. -d vmlambda turns it off and, with the VM off, prints
# nothing and changes nothing else (CheckDischarged.keeps_the_try), so
# rocqchk -d vmlambda is the stock check alone. -d discharged prints which
# check decided each opaque proof.
set -eu

D=misc/rocqchk-discharged
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

# compile <file.v> <name>: compile <file.v> as the library T.<name> in
# $d/honest.
compile() {
  mkdir -p "$d/honest"
  cp "$1" "$d/honest/$2.v"
  if ! $coqc -native-compiler no -R "$d/honest" T "$d/honest/$2.v" > "$d/compile.log" 2>&1; then
    echo "FAILURE: compile failed: $1:"
    cat "$d/compile.log"
    exit 1
  fi
}

# forge <command> <name> <argument>...: write $d/forged/<name>.vo, the
# honest one forged by forge.ml <command>.
forge() {
  local command=$1 name=$2
  shift 2
  mkdir -p "$d/forged"
  if ! ocaml "$D/forge.ml" "$command" "$d/honest/$name.vo" "$d/forged/$name.vo" "$@" > "$d/forge.log" 2>&1; then
    echo "FAILURE: forge.ml $command $name $* failed:"
    cat "$d/forge.log"
    exit 1
  fi
  cat "$d/forge.log"
}

# chk <log> <dir> <name> <rocqchk option>...: rocqchk, with the options,
# checks T.<name> in $d/<dir>; its output goes to <log>, its exit status to
# $rc.
chk() {
  local log=$1 dir=$2 name=$3
  shift 3
  rc=0
  "$BIN"rocqchk "$@" -R "$d/$dir" T -norec "T.$name" > "$log" 2>&1 || rc=$?
}

# decided <dir> <name> <constant> <check>: rocqchk -d discharged on T.<name>
# in $d/<dir> says that <check>, "the rewritten check accepted" or "the
# stock check ran for", decided T.<name>.<constant>.
decided() {
  chk "$d/path.log" "$1" "$2" -d discharged
  if ! grep -qF "$4 T.$2.$3" "$d/path.log"; then
    echo "FAILURE: rocqchk -d discharged on $1/$2.vo did not print \"$4 T.$2.$3\":"
    cat "$d/path.log"
    exit 1
  fi
  echo "  $1/$2.vo: $4 T.$2.$3"
}

# accepts <name> <constant>: rocqchk accepts the honest T.<name>, and the
# rewritten check decides T.<name>.<constant>.
accepts() {
  chk "$d/honest.log" honest "$1"
  if [ "$rc" != 0 ]; then
    echo "FAILURE: rocqchk refused the honest T.$1 (exit code $rc):"
    cat "$d/honest.log"
    exit 1
  fi
  decided honest "$1" "$2" "the rewritten check accepted"
}

# stock_refuses <dir> <name> <error> <message>: the stock check alone
# (rocqchk -d vmlambda) refuses T.<name> in $d/<dir> with an error that the
# extended regular expression <error> matches; else print <message>.
stock_refuses() {
  chk "$d/stock.log" "$1" "$2" -d vmlambda
  if [ "$rc" = 0 ] || ! grep -Eq "$3" "$d/stock.log"; then
    echo "FAILURE: the stock check (rocqchk -d vmlambda) exited with code $rc on $1/$2.vo, where it must refuse it with /$3/: $4"
    cat "$d/stock.log"
    exit 1
  fi
  echo "  $1/$2.vo: the stock check refuses it with /$3/"
}

# same_verdict <dir> <name>: rocqchk exits with the same status on T.<name>
# in $d/<dir>, and prints the same output, error included, with the try on
# as with it off (-d vmlambda).
same_verdict() {
  local off
  chk "$d/off.log" "$1" "$2" -d vmlambda
  off=$rc
  chk "$d/on.log" "$1" "$2"
  if [ "$rc" != "$off" ] || ! cmp -s "$d/on.log" "$d/off.log"; then
    echo "FAILURE: rocqchk on $1/$2.vo exited with code $rc and printed this with the try on:"
    cat "$d/on.log"
    echo "and exited with code $off and printed this with the try off (-d vmlambda):"
    cat "$d/off.log"
    exit 1
  fi
  echo "  $1/$2.vo: exit code $rc and the same output with the try on and off"
}
