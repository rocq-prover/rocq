#!/usr/bin/env bash
# rocqchk checks an opaque proof made inside sections in its discharged form,
# and first tries it with some applications of section constants bound
# (checker/checkDischarged.ml). When that try does not accept, rocqchk runs
# the stock check, whose verdict and error stand. The try must print nothing
# of its own: rocqchk's output on a file must be the output of rocqchk
# without the try.
#
# Typing a native cast (<<:) whose two types are not syntactically equal
# prints the warning "Native compiler is disabled, falling back to VM
# conversion test." (kernel/nativeconv.ml: native_conv_gen), once each time
# it is typed. The try types the named block of the body
# (CheckDischarged.prepare: Typeops.infer_type of the block) before the
# chain gate decides; when it then falls back, the stock check types the
# same casts again, and a try whose output were not held back would print
# the warning once more than rocqchk without the try prints it.
#
# rocqchk tries a body only with the VM off (-bytecode-compiler no, its
# default; CheckDischarged.check), so every case that needs the try to run
# runs with the VM off.
#
# A check of a constant is the lines between "  checking cst:<constant>" and
# the next "  checking cst:" line, or the end, in rocqchk's output.
set -eu

d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

# must_accept <log> <message> <rocqchk argument>...: rocqchk, with its output
# in <log>, must accept the files. If it refuses them, print <message> and
# <log>, and exit 1.
must_accept() {
  local log=$1 message=$2
  shift 2
  if ! "$BIN"rocqchk "$@" > "$log" 2>&1; then
    echo "$message"
    cat "$log"
    exit 1
  fi
}

# mode_args <mode> <dir> <root>: set the array mode_argv to the rocqchk
# arguments that check <root>.Lib in <dir>, bound to <root>: with -o and
# -norec, and the VM on (vm) or off (novm), or with the default options,
# under which the VM is off (default).
mode_args() {
  case $1 in
    vm) mode_argv=(-o -bytecode-compiler yes -R "$2" "$3" -norec "$3.Lib") ;;
    novm) mode_argv=(-o -bytecode-compiler no -R "$2" "$3" -norec "$3.Lib") ;;
    default) mode_argv=(-R "$2" "$3" "$3.Lib") ;;
  esac
}

compile() { # <dir> <root>
  if ! $coqc -native-compiler no -R "$1" "$2" "$1/Lib.v" > "$1/compile.log" 2>&1; then
    echo "FAILURE: compile failed: $1:"
    cat "$1/compile.log"
    exit 1
  fi
}

# warnings <log> <constant>: the number of native-compiler warnings in the
# check of <constant> in <log>
warnings() {
  awk -v c="  checking cst:$2" '
    index($0, "  checking cst:") == 1 { p = ($0 == c) }
    p && /Native compiler is disabled/ { n++ }
    END { print n + 0 }' "$1"
}

# The honest file: Hypothesis H holds such a cast in its type, k0 := n, and
# L1 : True, using n and H, proved with let _ : k0 = k0 := eq_refl in I. Its
# body has a key, k0 n, and no chain, so the try types the named block, where
# H's type is, and falls back. L0 is the same lemma proved with I alone: no
# key, so the try falls back before it types anything
# (CheckDischargedKeys.has_key). rocqchk must print the warning as often
# while checking L1 as while checking L0. In mode default the VM is off and
# the try runs; in mode vm the VM is on and rocqchk tries no body, and
# the counts must be equal there all the same.
gen_honest() {
  cat <<'EOF'
Section S.
Variable n : nat.
Hypothesis H : (fun _ : 2 = 2 => True) (@eq_refl nat 2 <<: 1 + 1 = 2).
Definition k0 : nat := n.
Lemma L0 : True. Proof using n H. exact I. Qed.
Lemma L1 : True. Proof using n H. exact (let _ : k0 = k0 := eq_refl in I). Qed.
End S.
EOF
}

mkdir -p "$d/H"
gen_honest > "$d/H/Lib.v"
compile "$d/H" H

status=0
for mode in default vm; do
  mode_args "$mode" "$d/H" H
  must_accept "$d/h.log" "FAILURE: rocqchk ($mode) refused the honest file: rocqchk ${mode_argv[*]}" "${mode_argv[@]}"
  w0=$(warnings "$d/h.log" H.Lib.L0)
  w1=$(warnings "$d/h.log" H.Lib.L1)
  if [ "$w0" != "$w1" ]; then
    echo "FAILURE: rocqchk ($mode) printed the native-compiler warning $w1 times checking H.Lib.L1, and $w0 times checking H.Lib.L0:"
    cat "$d/h.log"
    status=1
  else
    echo "  honest file ($mode): $w1 warnings for L1, as for L0"
  fi
done

# The same honest file with both compiled conversions off (mode novm:
# -bytecode-compiler no, and the native compiler is disabled in the checker),
# so that the warning comes from the native conversion alone, and the try
# runs.
#
# Here the counts are pinned, not only compared with each other. Each lemma
# gets the warning exactly twice: once where rocqchk types the constant's own
# statement (Mod_checking.check_constant_declaration, outside the discharged
# check) and once where it types the body. The case above compares one lemma
# with another, so it cannot see a loss that takes the same line from both:
# holding the fallback's output back as well as the try's leaves 1 and 1,
# which passes every comparison. The pin fails it, and it fails just as well
# if the warning stops printing at all.
mode_args novm "$d/H" H
must_accept "$d/hn.log" "FAILURE: rocqchk (novm) refused the honest file: rocqchk ${mode_argv[*]}" "${mode_argv[@]}"
w0=$(warnings "$d/hn.log" H.Lib.L0)
w1=$(warnings "$d/hn.log" H.Lib.L1)
if [ "$w0" != 2 ] || [ "$w1" != 2 ]; then
  echo "FAILURE: rocqchk (novm) printed the native-compiler warning $w1 times checking H.Lib.L1 and $w0 times checking H.Lib.L0, where each must print it twice (the statement and the body):"
  cat "$d/hn.log"
  status=1
else
  echo "  honest file (novm): 2 warnings for L1 and 2 for L0, the statement's and the body's"
fi

# A body with a cast that the try accepts. M1 has a key and a chain
# (k2 := k0 + k0), so the try decides it, and its cast (I <: True) is a VM
# cast whose two types are syntactically equal, which conversion answers at
# once with the VM off (Vconv.vm_conv): nothing is printed, and the try keeps
# the body. The try no longer types a native cast of the body: M2 is M1 with
# the native cast (I <<: True), and the try falls back on it before it binds
# anything (CheckDischargedKeys.find_keys), so the stock check decides M2.
# M0 is M2 with no key, so the try falls back for it before it types
# anything. All run with the VM off, where the try runs. Three things must
# hold: the counts are equal (and nil, as without the try, where the stock
# check types those casts as silently), the try still accepted M1, and the
# stock check decided M2, which the debug flag discharged shows. Without the
# second, a fix that abandoned every try would pass this case while losing
# the fast path.
gen_accept() {
  cat <<'EOF'
Section S.
Variable n : nat.
Definition k0 : nat := n.
Definition k2 : nat := k0 + k0.
Lemma M0 : True. Proof using n. exact (let _ := (I <<: True) in I). Qed.
Lemma M1 : True. Proof using n. exact (let _ : k2 = k2 := eq_refl in let _ := (I <: True) in I). Qed.
Lemma M2 : True. Proof using n. exact (let _ : k2 = k2 := eq_refl in let _ := (I <<: True) in I). Qed.
End S.
EOF
}
mkdir -p "$d/A"
gen_accept > "$d/A/Lib.v"
compile "$d/A" A
mode_args novm "$d/A" A
must_accept "$d/a.log" "FAILURE: rocqchk refused the file whose try accepts: rocqchk ${mode_argv[*]}" "${mode_argv[@]}"
m0=$(warnings "$d/a.log" A.Lib.M0)
m1=$(warnings "$d/a.log" A.Lib.M1)
m2=$(warnings "$d/a.log" A.Lib.M2)
if [ "$m0" != 0 ] || [ "$m1" != 0 ] || [ "$m2" != 0 ]; then
  echo "FAILURE: rocqchk printed the native-compiler warning $m1 times checking A.Lib.M1, $m2 times checking A.Lib.M2 and $m0 times checking A.Lib.M0, where each must be 0:"
  cat "$d/a.log"
  status=1
else
  echo "  accepted try: no warning for M1, nor for M2, as for M0"
fi
must_accept "$d/a-trace.log" "FAILURE: rocqchk refused the file whose try accepts, with -d discharged: rocqchk -d discharged ${mode_argv[*]}" \
  -d discharged "${mode_argv[@]}"
if ! grep -qF 'the rewritten check accepted A.Lib.M1' "$d/a-trace.log"; then
  echo "FAILURE: the try did not accept A.Lib.M1, so the fast path no longer decides a body that holds a silent cast:"
  cat "$d/a-trace.log"
  status=1
else
  echo "  accepted try: -d discharged names A.Lib.M1 as accepted by the rewritten check"
fi
if ! grep -qF 'the stock check ran for A.Lib.M2' "$d/a-trace.log"; then
  echo "FAILURE: the try decided A.Lib.M2, whose body holds a native cast:"
  cat "$d/a-trace.log"
  status=1
else
  echo "  native cast: -d discharged names A.Lib.M2 as taking the stock check"
fi

# Each VM component the rule names, not one of them. With vmbytecode or
# vmlambda on, the try must not run at all. Holding the try's output back is
# sound only where its copy of a message is not the only one the run would
# print, and the VM keeps work across the try and the stock check
# (Vmsymtable.slot_for_getglobal caches the slot of a global), so the rule
# keeps the try off under its components rather than resting on the VM being
# off wherever the try runs. M1 is the body the try accepts above, and these
# runs keep the VM off as that one does, so only the rule can stop the try:
# under each of the two, the trace line must say the stock check ran, and a
# rule that lost one of the names fails here. -debug is not among them: it
# turns on every component, so the rule stops the try at the "all" entry of
# CDebug.get_flags before it reads a name, but the try would also be abandoned
# for printing there (hconstr prints inside it) with no rule at all, so such a
# run proves nothing.
for c in vmbytecode vmlambda; do
  must_accept "$d/a-debug.log" "FAILURE: rocqchk refused the file whose try accepts, with -d discharged,$c: rocqchk -d discharged,$c ${mode_argv[*]}" \
    -d "discharged,$c" "${mode_argv[@]}"
  if ! grep -qF 'the stock check ran for A.Lib.M1' "$d/a-debug.log"; then
    echo "FAILURE: with -d $c the try still decided A.Lib.M1, so a line that the VM printed inside the try could be the only one the run made:"
    grep -F '[discharged]' "$d/a-debug.log" || true
    status=1
  else
    echo "  -d $c: -d discharged names A.Lib.M1 as taking the stock check"
  fi
done
exit $status
