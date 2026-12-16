#!/bin/zsh
# claudeM5: compile SecondReading.lean against a built kit and print the axioms of its results.
# usage: lean_check.sh KIT
#   KIT  the kit's Lake project (its `lean` folder) with the modules built, at the verifier's pin 5fb5915
#        or later. If it also holds S45's Rule30NegabinaryTripling (kit PR #680), the script checks that
#        this file's X is S45's X.
set -e
HERE=${0:A:h}; KIT=${1:A}; W=$(mktemp -d)
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP=$(cd $KIT && lake env printenv LEAN_PATH)
echo "kit $(git -C $KIT rev-parse --short HEAD), SecondReading.lean $(shasum -a 256 $HERE/SecondReading.lean | cut -c1-16)…"
N=(runLen_step_white_white decode_white decode_black_even not_both_periodic "not_both_periodic'"
   not_both_periodic_binary binaryDigit_eq not_both_periodic_digit centre_not_both forcing_iff_problem1
   decode_white_binary masked_obstruction window_periodic "not_both_periodic_digit'")
{ cat $HERE/SecondReading.lean; print; for n in $N; do print "#print axioms SecondReading.$n"; done } > $W/Ax.lean
cd $W; s=$(date +%s); LEAN_PATH="$LP" lean Ax.lean > ax.out 2>&1 && st=0 || st=$?
echo "compile: exit $st in $(( $(date +%s)-s )) s"; cat ax.out
if [ -f $KIT/.lake/build/lib/lean/Ruliology/CellularAutomata/Rule30NegabinaryTripling.olean ]; then
  { print 'import Ruliology.CellularAutomata.Rule30MaskedJen'
    print 'import Ruliology.CellularAutomata.Rule30NegabinaryTripling'
    sed 1d $HERE/SecondReading.lean
    cat <<'LEAN'

namespace SecondReading
open Ruliology.CellularAutomata Rule30Jen

/-- This file's row integer is S45's. -/
theorem X_eq_S45 (t : Nat) : X t = Rule30NegabinaryTripling.Signed.X t := by
  have h : ∀ n, read t n =
      Rule30NegabinaryTripling.Signed.read (Rule30NegabinaryTripling.Signed.row t) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show read t n + (-2) ^ n * bit (cell t ((t : Int) - n)) =
        Rule30NegabinaryTripling.Signed.read (Rule30NegabinaryTripling.Signed.row t) n +
          (-2) ^ n * Rule30NegabinaryTripling.Signed.bit (Rule30NegabinaryTripling.Signed.row t n)
      rw [ih]
      rfl
  exact h _

end SecondReading
#print axioms SecondReading.X_eq_S45
LEAN
  } > $W/SameX.lean
  LEAN_PATH="$LP" lean SameX.lean && echo "X_eq_S45 checked" || st=1
fi
cd /; rm -rf $W
exit $st
