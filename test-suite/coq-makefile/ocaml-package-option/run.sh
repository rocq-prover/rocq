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
grep -q '^COQMF_OCAML_PACKAGES = rocq-runtime.vernac foo' Makefile.conf
grep -q 'requires = "rocq-runtime.vernac foo"' src/META.coq-test-suite
# An explicit -ocaml-package must not add ltac on top of the vernac base.
if grep -q 'rocq-runtime.plugins.ltac' src/META.coq-test-suite; then
  echo 'unexpected rocq-runtime.plugins.ltac in generated META' >&2
  exit 1
fi
make -C findlib/foo -f build.mk
make
make byte

# Without -ocaml-package, the generated META keeps the default ltac requirement.
mkdir default
cp -r src theories default/
rm default/src/META.coq-test-suite
cat > default/_CoqProject <<'EOF'
-R src test
-R theories test
-I src
--no-rocq-package-warning
-generate-meta-for-package coq-test-suite

src/test_plugin.mlpack
src/test.mlg
src/test.mli
src/test_aux.ml
src/test_aux.mli
theories/test.v
EOF
(cd default && rocq makefile -f _CoqProject -o Makefile)
grep -q '^COQMF_OCAML_PACKAGES = rocq-runtime.plugins.ltac' default/Makefile.conf
grep -q 'requires = "rocq-runtime.plugins.ltac"' default/src/META.coq-test-suite
