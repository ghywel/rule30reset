#!/bin/sh
# Lean 4.35.0, core only. Check in a fresh directory to exclude stale imports.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for name in Boundary Runs Inverse Spot
do
    lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
    leanchecker "$name"
done
lean -DwarningAsError=true --stdin <<'LEAN'
import Inverse
import Spot
open SplitForecast
#print axioms west_triangle
#print axioms driving_pair
#print axioms break_west
#print axioms through_run
#print axioms two_runs
#print axioms three_runs
#print axioms stays_01
#print axioms undo_run
#print axioms two_iff
#print axioms three_01_iff
#print axioms classify_444
#print axioms Spot.pin_east
#print axioms Spot.original
#print axioms Spot.through_76
#print axioms Spot.singles_through_77
#print axioms Spot.double_at_77
LEAN
