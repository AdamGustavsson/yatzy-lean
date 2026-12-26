#!/bin/sh
# Rebuild from Lean sources only. Use Lean 4.19.0 with leanc on PATH.
set -eu
cd "$(dirname "$0")"
case ${1:-proof} in
  proof|checks|fraction) ;;
  *) echo 'Usage: ./check-yatzy.sh [proof|checks|fraction]' >&2; exit 2 ;;
esac
if ! command -v lean >/dev/null || ! command -v leanc >/dev/null; then
  echo 'Install Elan or add Lean 4.19.0 and leanc to PATH. See README.md.' >&2
  exit 1
fi
version=$(lean --version)
echo "$version"
case "$version" in
  *"version 4.19.0,"*) ;;
  *) echo "Expected Lean 4.19.0. See lean-toolchain." >&2; exit 1 ;;
esac
# Resolve the toolchain before leaving the directory that pins it for Elan.
prefix=$(lean --print-prefix)
PATH="$prefix/bin:$PATH"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
build=$(cd "$build" && pwd)
cp ./*.lean "$build/"
cd "$build"
export LEAN_PATH="$build"
case $(uname -s) in
  Darwin) suffix=dylib; flags='-Wl,-no_data_const' ;;
  *) suffix=so; flags='' ;;
esac
compile_module() {
  lean -o "$build/$1.olean" -c "$build/$1.c" "$1.lean"
  leanc -O3 -fPIC -DLEAN_EXPORTING -c "$build/$1.c" -o "$build/$1.o"
}
check_module() {
  echo "Checking $1"
  lean -o "$build/$1.olean" "$1.lean"
}
compile_module Yatzy
compile_module YatzyExact
if [ "${1:-proof}" = fraction ]; then
  lean -c "$build/ExactRun.c" ExactRun.lean
  leanc $flags -O3 "$build/ExactRun.c" "$build/Yatzy.o" "$build/YatzyExact.o" -o "$build/fraction"
  "$build/fraction" 15
  exit 0
fi
# Keep the exponentially large referenceMass out of native initialization.
check_module YatzyPadding
check_module YatzyTurns
compile_module YatzyRoll
compile_module Certified
lib="$build/Certified.$suffix"
leanc $flags -shared "$build/Yatzy.o" "$build/YatzyExact.o" "$build/YatzyRoll.o" \
  "$build/Certified.o" -o "$lib"
echo 'Checking the original local invariants'
lean --load-dynlib="$lib" -o "$build/YatzyChecks.olean" YatzyChecks.lean
compile_module FactData
leanc $flags -shared "$build/Yatzy.o" "$build/YatzyExact.o" "$build/YatzyRoll.o" \
  "$build/Certified.o" "$build/FactData.o" -o "$build/Facts.$suffix"
echo 'Checking finite transition facts'
lean --load-dynlib="$build/Facts.$suffix" -o "$build/VerifiedFacts.olean" VerifiedFacts.lean
for mod in DiceProof MaxProof TableProof TurnProof; do
  check_module "$mod"
done
case ${1:-proof} in
  proof)
    echo 'Evaluating both 15-turn integer masses'
    time lean -j "${LEAN_JOBS:-10}" --load-dynlib="$lib" -o "$build/Compare.olean" Compare.lean
    check_module YatzyNumber
    check_module EndToEnd
    lean -DwarningAsError=true Audit.lean > audit.log
    cat audit.log
    for name in end_to_end optimal_interval equivalence; do
      line=$(grep -F "'Yatzy.Exact.$name' depends on axioms:" audit.log)
      # Fail closed on new axioms, including sorryAx.
      actual=$(printf '%s\n' "$line" | sed 's/.*\[//;s/\]//;s/, / /g' | tr ' ' '\n' | LC_ALL=C sort | paste -sd ' ' -)
      if [ "$actual" != "Classical.choice Lean.ofReduceBool Quot.sound propext" ]; then
        echo "Unexpected axioms for $name: $actual" >&2
        exit 1
      fi
    done
    echo 'End-to-end proof passed.'
    if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
      {
        echo '## Full end-to-end proof passed'
        echo
        echo 'Both exact integer evaluations agreed. Lean checked the optimal strategy, numerical interval, rounding and axiom dependencies.'
        echo
        echo '**Optimal expected score rounded to six decimal places** 248.439989'
        echo
        echo '```text'
        echo "$version"
        cat audit.log
        echo '```'
      } >> "$GITHUB_STEP_SUMMARY"
    fi ;;
  checks) echo 'Structural proof passed. Numerical comparison and final theorem skipped.' ;;
  *) echo 'Usage: check-yatzy.sh [proof|checks|fraction]' >&2; exit 2 ;;
esac
