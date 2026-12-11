#!/usr/bin/env bash

set -e

. ../template/path-init.sh

rm -rf _test
mkdir _test
find . -maxdepth 1 -not -name . -not -name _test -exec cp -r '{}' -t _test ';'
cd _test

if which cygpath 2>/dev/null; then
  # separator is ; on windows
  OCAMLPATH="$OCAMLPATH;$(cygpath -m "$PWD"/findlib)"
else
  OCAMLPATH="$OCAMLPATH:$PWD/findlib"
fi
export OCAMLPATH
# build.mk compiles the local stub findlib package; it keeps the test
# self-contained instead of relying on an installed findlib package.
make -C findlib/foo -f build.mk clean
rocq makefile -f _CoqProject -o Makefile
cat Makefile.conf
grep -q '^COQMF_OCAML_PACKAGES = foo' Makefile.conf
grep -q 'requires = "rocq-runtime.vernac foo"' src/META.coq-test-suite
make -C findlib/foo -f build.mk
make
make byte
