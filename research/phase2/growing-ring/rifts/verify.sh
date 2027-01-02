#!/bin/bash
# Run with a prebuilt kit, or build its imported module first as shown in README.md.
set -euo pipefail
cd "$(dirname "$0")"
kit=${1:-../../../../Rule30PrizeKit/lean}
kit=$(cd "$kit" && pwd)
export ELAN_TOOLCHAIN=$(cat "$kit/lean-toolchain")
export LEAN_NUM_THREADS=3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$kit/.lake/build/lib/lean:$work"
lean --version
for m in Rift Speed Sharp Seed; do
    lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
done
cat > "$work/Print.lean" <<'LEAN'
import Sharp
import Seed
#print axioms Rifts.all_waves
#print axioms Rifts.inside
#print axioms Rifts.speeds
#print axioms Rifts.shadow
#print axioms Rifts.phase_shadow
#print axioms Rifts.Sharp.cycles
#print axioms Rifts.Sharp.single_flip
#print axioms Rifts.example_seed
#print axioms Rifts.nine
LEAN
lean -DwarningAsError=true "$work/Print.lean"
python3 -B check.py
python3 -I profiles.py
python3 -I survey.py
