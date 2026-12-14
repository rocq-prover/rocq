# Shell functions for the misc/rocqchk_*.sh tests that source this file to
# forge .vo files with forge.ml. A test sources it from test-suite/, then
# sets ROOT, the logical name of its libraries. Forged files and rocqchk's
# output go in FORGE_TMP, a temporary directory removed on exit.

D=misc/rocqchk-delta-alias
fail=0
FORGE_TMP=$(mktemp -d)
trap 'rm -rf "$FORGE_TMP"' EXIT
LOG=$FORGE_TMP/out.log

# forge.ml is linked with the kernel, which recomputes the summaries stored
# in the terms it rewrites.
cp "$D/forge.ml" "$FORGE_TMP/forge.ml"
ocamlfind ocamlopt -thread -package rocq-runtime.kernel -linkpkg \
  "$FORGE_TMP/forge.ml" -o "$FORGE_TMP/forge"
forge() { "$FORGE_TMP/forge" "$@"; }

# forged_dir <name>: print the path of an empty directory <name> in FORGE_TMP,
# for forged files.
forged_dir() {
  local d=$FORGE_TMP/$1
  rm -rf "$d"
  mkdir "$d"
  echo "$d"
}

# build <dir> <file>...: compile <dir>/<file>.v, in that order, after
# removing the compiled files of an earlier run.
build() {
  local dir=$1 f
  shift
  rm -f "$dir"/*.vo "$dir"/*.vok "$dir"/*.vos "$dir"/*.glob
  for f in "$@"; do
    $coqc -noinit -R "$dir" "$ROOT" "$dir/$f.v"
  done
}

# chk <dir> <library>...: rocqchk on $ROOT.<library>... in <dir>.
chk() {
  local dir=$1 libs=() l
  shift
  for l in "$@"; do libs+=("$ROOT.$l"); done
  "$BIN"rocqchk -R "$dir" "$ROOT" "${libs[@]}" > "$LOG" 2>&1
}

# accept <case> <dir> <library>...: rocqchk must accept the libraries.
accept() {
  local name=$1
  shift
  if ! chk "$@"; then
    echo "rocqchk refused the files of case $name"
    cat "$LOG"
    fail=1
  fi
}

# refuse <case> <error> <dir> <library>...: rocqchk must refuse the
# libraries with an error that the extended regular expression <error>
# matches.
refuse() {
  local name=$1 error=$2
  shift 2
  if chk "$@"; then
    echo "rocqchk accepted the forged files of case $name"
    cat "$LOG"
    fail=1
  elif ! grep -Eq "$error" "$LOG"; then
    echo "unexpected rocqchk failure for the forged files of case $name"
    cat "$LOG"
    fail=1
  fi
}
