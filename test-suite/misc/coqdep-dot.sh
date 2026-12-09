#!/bin/sh
# Check that `rocq dep .` treats `.` as the current directory
# and looks for .v files recursively (bug #7326)
set -e
cd misc/coqdep-dot
$coqdep -worker @ROCQWORKER@ . > raw 2>&1
sort raw > out # avoid depending on inode order
diff -u --strip-trailing-cr out.ref out
