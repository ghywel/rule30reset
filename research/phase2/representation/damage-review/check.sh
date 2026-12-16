#!/usr/bin/env bash
# Argument: a built kit Lake project containing Rule30Jen and Rule30Diagonals.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
kit="$(cd "${1:-$here/../../../../Rule30PrizeKit/lean}" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
lp="$(cd "$kit" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$tmp:$lp"
echo "kit $(git -C "$kit" rev-parse HEAD)"
cp "$here"/../damage-pyramid/DamagePyramid.lean "$here"/*.lean "$tmp/"
cd "$tmp"
for m in masks retreats single; do
  python3 -B "$here/$m.py" > "$m.txt"
  diff -u "$here/$m.txt" "$m.txt"
  shasum -a 256 "$m.txt"
done
python3 -B "$here/graph.py" > Nine.lean
for m in DamagePyramid Growth Retreat Ride Discount Five Eight Nine Six; do
  shasum -a 256 "$m.lean"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
done
cat > Audit.lean <<'END'
import Retreat
import Ride
import Eight
import Five
import Six
import Nine
open DamagePyramid
#print axioms sign_top
#print axioms retreat_sign
#print axioms same_input
#print axioms both_signs
#print axioms collapse
#print axioms one_row_bound
#print axioms two_row_bound
#print axioms Ride.white
#print axioms Ride.ride
#print axioms Ride.growth
#print axioms Discount.tracks_exist
#print axioms Discount.discount96
#print axioms Discount.convergence_iff
#print axioms Discount.absolute_iff
#print axioms Discount.sum_recovers
#print axioms Eight.same_masks
#print axioms Eight.exact_damage
#print axioms Eight.ninth_not_triple
#print axioms Nine.prefix_nine
#print axioms Nine.nine
#print axioms Nine.no_nine
#print axioms Five.single_flip
#print axioms Five.same_masks
#print axioms Five.exact_damage
#print axioms Five.sixth_not_triple
#print axioms Six.six
#print axioms Six.no_six
END
lean Audit.lean | tee result
if grep -E 'sorryAx|ofReduceBool|trustCompiler' result; then exit 1; fi
