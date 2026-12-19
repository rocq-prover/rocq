#!/usr/bin/env bash
# With -command-relative-locations, the locations recorded for a command
# count from the start of that command. An edit that only adds comments,
# blank lines or indentation between commands then leaves the .vo unchanged,
# and so the files that require it. What is printed (errors, warnings) and
# the .glob file still give positions in the file.

set -e

src=misc/command_relative_locations
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
mkdir "$d/lib"

# The source is always compiled as lib/A.v: the file name is part of the
# locations.
build() { # source, output name, flags
  cp "$src/$1" "$d/lib/A.v"
  $coqc -R "$d/lib" CRL $3 "$d/lib/A.v"
  mv "$d/lib/A.vo" "$d/$2.vo"
  mv "$d/lib/A.glob" "$d/$2.glob"
}
build A.v rel "-command-relative-locations"
build A_edited.v rel_edited "-command-relative-locations"
build A.v abs ""
build A_edited.v abs_edited ""

# The edit leaves the .vo unchanged under the option.
cmp "$d/rel.vo" "$d/rel_edited.vo"

# Without the option the .vo changes, as before.
if cmp -s "$d/abs.vo" "$d/abs_edited.vo"; then
  echo "Without -command-relative-locations the .vo should depend on the layout."
  exit 1
fi

# The .glob file gives positions in the file, with or without the option.
cmp "$d/rel_edited.glob" "$d/abs_edited.glob"

# A file that requires A records its digest: it is unchanged too.
buildB() { # A.vo to use, output name
  cp "$d/$1.vo" "$d/lib/A.vo"
  cp "$src/B.v" "$d/lib/B.v"
  $coqc -R "$d/lib" CRL "$d/lib/B.v"
  mv "$d/lib/B.vo" "$d/$2.vo"
}
buildB rel B_rel
buildB rel_edited B_rel_edited
cmp "$d/B_rel.vo" "$d/B_rel_edited.vo"

# The checker accepts the library.
cp "$d/rel_edited.vo" "$d/lib/A.vo"
"${BIN}rocqchk" -silent -R "$d/lib" CRL CRL.A

# Warnings and errors are reported at their place in the file.
cp "$src/Errors.v" "$d/lib/Errors.v"
if $coqc -command-relative-locations "$d/lib/Errors.v" > "$d/errors_rel" 2>&1; then
  echo "Errors.v should fail."; exit 1
fi
if $coqc "$d/lib/Errors.v" > "$d/errors_abs" 2>&1; then
  echo "Errors.v should fail."; exit 1
fi
diff -u "$d/errors_abs" "$d/errors_rel"
grep -q 'Errors.v", line 6, characters 3-4:' "$d/errors_rel"
grep -q 'Errors.v", line 10, characters 9-11:' "$d/errors_rel"
exit 0
