#!/bin/zsh
# claudeM5: compile DamagePyramid.lean against a built kit and print the axioms of its results.
# usage: lean_check.sh KIT
#   KIT  the kit's Lake project (its `lean` folder) with Rule30Jen built, at the verifier's pin 5fb5915 or
#        later. If it also holds S45's Rule30NegabinaryTripling (kit PR #680), the script checks that this
#        file's read, child and mark are S45's.
set -e
HERE=${0:A:h}; KIT=${1:A}; W=$(mktemp -d)
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
LP=$(cd $KIT && lake env printenv LEAN_PATH)
echo "kit $(git -C $KIT rev-parse --short HEAD), DamagePyramid.lean $(shasum -a 256 $HERE/DamagePyramid.lean | cut -c1-16)…"
N=(damage_tick sign_top advance hold retreat_one retreat_long
   sign_advance_white sign_advance_black sign_hold sign_retreat_one)
{ cat $HERE/DamagePyramid.lean; print; for n in $N; do print "#print axioms DamagePyramid.$n"; done } > $W/Ax.lean
cd $W; s=$(date +%s); LEAN_PATH="$LP" lean Ax.lean > ax.out 2>&1 && st=0 || st=$?
echo "compile: exit $st in $(( $(date +%s)-s )) s"; cat ax.out
if [ -f $KIT/.lake/build/lib/lean/Ruliology/CellularAutomata/Rule30NegabinaryTripling.olean ]; then
  { print 'import Ruliology.CellularAutomata.Rule30Jen'
    print 'import Ruliology.CellularAutomata.Rule30NegabinaryTripling'
    sed 1d $HERE/DamagePyramid.lean
    cat <<'LEAN'

namespace DamagePyramid
open Ruliology.CellularAutomata.Rule30NegabinaryTripling

/-- This file's reading, tick and marks are S45's. -/
theorem same_read (a : Nat → Bool) (n : Nat) : read a n = Signed.read a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show read a n + (-2) ^ n * bit (a n) = Signed.read a n + (-2) ^ n * Signed.bit (a n)
    rw [ih]; rfl

theorem same_child (a : Nat → Bool) : child a = Signed.child a := by
  funext j; rcases j with _ | _ | j <;> rfl

theorem same_mark (a : Nat → Bool) : mark a = Signed.mark a := by
  funext j; rcases j with _ | _ | j <;> rfl

end DamagePyramid
#print axioms DamagePyramid.same_read
#print axioms DamagePyramid.same_child
#print axioms DamagePyramid.same_mark
LEAN
  } > $W/Same.lean
  LEAN_PATH="$LP" lean Same.lean && echo "same_read, same_child, same_mark checked" || st=1
fi
cd /; rm -rf $W
exit $st
