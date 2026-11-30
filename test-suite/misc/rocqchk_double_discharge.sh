#!/usr/bin/env bash
# rocqchk checks an opaque proof made inside sections in its discharged
# form, where each use of a section definition c is the discharged constant
# applied to the section variables, c x1 .. xn. The kernel's lazy machine
# keeps the reduced value of a constant, but each c x1 .. xn beta-reduces
# that value into a new closure, so no reduction of one use serves another.
# rocq compile checks the same proof at Qed inside the section, where c's
# value is reduced once. The checker therefore checks the discharged body
# with each c x1 .. xn bound once, by a constant of the environment
# (checker/checkDischarged.ml).
#
# The fixture: two nested sections (Variable a : bool in G, Variable b : bool
# in P); run, FUEL steps of a machine on a bool; at each of K levels
# s_i := run FUEL s_(i-1)r, sp_i := spec s_i and s_ir := relay s_i sp_i,
# which reads s_i twice; and the opaque
#   Lemma relay_same : forall c, s18 = c -> s18r = c
# whose body converts s18 with s18r inside an application. Each level reads
# the one under it twice, so without the binding the discharged check
# reduces the chain about 2^K times; with it, each c x1 .. xn is reduced
# once. K = 18, FUEL = 20000.
#
# Measured with a release build (OCaml 4.14.2): rocq compile takes 0.2 to
# 0.3 s of CPU at every K. rocqchk without the binding takes 3.1 s at
# K = 10, 12.4 s at K = 12, 49.2 s at K = 14 and 196.7 s at K = 16, four
# times as long for every two levels, so about 790 s at K = 18. With the
# binding, it takes under 0.5 s at K = 18. The test fails unless rocqchk
# accepts the file within a CPU limit of T = 6 s (ulimit -t).
set -eu

K=18
FUEL=20000
T=6

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

{
  cat <<HEAD
Fixpoint run (fuel : nat) (s : bool) : bool :=
  match fuel with O => s | S f => match s with true => run f false | false => run f true end end.
Definition spec (s : bool) : bool := negb (negb s).
Definition relay (s sp : bool) : bool := if sp then s else s.
Definition FUEL : nat := $FUEL.
Section G.
Variable a : bool.
Section P.
Variable b : bool.
Definition s0r : bool := orb true (andb a b).
HEAD
  for ((i = 1; i <= K; i++)); do
    echo "Definition s$i : bool := run FUEL s$((i - 1))r."
    echo "Definition sp$i : bool := spec s$i."
    echo "Definition s${i}r : bool := relay s$i sp$i."
  done
  cat <<TAIL
Lemma relay_same : forall c, s$K = c -> s${K}r = c.
Proof. intros c H. exact (eq_sym (@eq_sym bool s${K}r c H)). Qed.
End P.
End G.
TAIL
} > "$d/Fix.v"

$coqc -native-compiler no -R "$d" T "$d/Fix.v"

# The limit kills rocqchk with SIGXCPU (exit code 152) or SIGKILL (137). No
# core file is written. The subshell is on the left of ||, where set -e does
# not apply, so a limit that cannot be set ends it explicitly.
rc=0
( ulimit -c 0
  ulimit -t "$T" || exit 125
  exec "$BIN"rocqchk -silent -bytecode-compiler no -R "$d" T -norec T.Fix ) > "$d/check.log" 2>&1 || rc=$?
case $rc in
  0) ;;
  125)
    echo "FAILURE: could not set a CPU limit of $T s."
    exit 1 ;;
  137|152)
    echo "FAILURE: rocqchk was killed (exit code $rc) before it checked T.Fix within the CPU limit of $T s:"
    cat "$d/check.log"
    exit 1 ;;
  *)
    echo "FAILURE: rocqchk exited with code $rc on T.Fix:"
    cat "$d/check.log"
    exit 1 ;;
esac
