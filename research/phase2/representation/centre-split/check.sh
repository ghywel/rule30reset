#!/bin/sh
# Lean 4.35.0, core only. Check in a fresh directory to exclude stale imports.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
for name in Boundary Runs
do
    lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
    leanchecker "$name"
done
lean -DwarningAsError=true --stdin <<'LEAN'
import Runs
open SplitForecast
#print axioms west_triangle
#print axioms driving_pair
#print axioms break_west
#print axioms through_run
#print axioms two_runs
#print axioms three_runs
#print axioms stays_01
LEAN
