#!/usr/bin/env bash
# With -position-free-library, an edit that only changes comments and layout
# gives a byte identical .vo, for the edited file and for its importers.

set -e

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

src=misc/position_free_library
mkdir "$d/lib" "$d/out1" "$d/out2" "$d/out3" "$d/out4" "$d/b1" "$d/b2"

# The source is compiled from the same path each time: the path is part of
# the positions, and we want to test the layout only.
build_a() { # source, output directory, flags
  cp "$src/$1" "$d/lib/A.v"
  $coqc -R "$d/lib" PFL $3 "$d/lib/A.v"
  mv "$d/lib/A.vo" "$2/A.vo"
  rm -f "$d/lib/A.glob"
}
build_a A.v "$d/out1" -position-free-library
build_a A_edited.v "$d/out2" -position-free-library
build_a A.v "$d/out3"
build_a A_edited.v "$d/out4"

cmp "$d/out1/A.vo" "$d/out2/A.vo"

# without the flag the edit changes the .vo: positions are stored
if cmp -s "$d/out3/A.vo" "$d/out4/A.vo"; then
  echo "the unflagged build does not depend on the layout, the test is void"
  exit 1
fi

# importers record the digest of A: same digest, same bytes
build_b() { # directory of A.vo, output directory
  cp "$d/$1/A.vo" "$d/lib/A.vo"
  cp "$src/B.v" "$d/lib/B.v"
  $coqc -R "$d/lib" PFL "$d/lib/B.v"
  mv "$d/lib/B.vo" "$2/B.vo"
  rm -f "$d/lib/A.vo" "$d/lib/B.glob"
}
build_b out1 "$d/b1"
build_b out2 "$d/b2"
cmp "$d/b1/B.vo" "$d/b2/B.vo"

# the cost: an imported declaration has no source position
cat > "$d/lib/C.v" <<EOT
From PFL Require Import A.
About foo.
EOT
cp "$d/out2/A.vo" "$d/lib/A.vo"
$coqc -R "$d/lib" PFL "$d/lib/C.v" > "$d/about_free" 2>&1
cp "$d/out4/A.vo" "$d/lib/A.vo"
$coqc -R "$d/lib" PFL "$d/lib/C.v" > "$d/about_pos" 2>&1
grep -q "Declared in library PFL.A, line" "$d/about_pos" || { cat "$d/about_pos"; exit 1; }
if grep -q "Declared in" "$d/about_free"; then cat "$d/about_free"; exit 1; fi

# the checker accepts a position-free library
cp "$d/out2/A.vo" "$d/lib/A.vo"
"$BIN/rocqchk" -silent -R "$d/lib" PFL PFL.A
exit 0
