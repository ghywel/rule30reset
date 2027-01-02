#!/bin/bash
# Keep the two already submitted modules separate from the unmodified upstream kit.
set -euo pipefail
cd "$(dirname "$0")"
kit=$(cd "${1:-../../../../Rule30PrizeKit/lean}" && pwd)
here=$PWD
export ELAN_TOOLCHAIN=$(cat "$kit/lean-toolchain")
export LEAN_NUM_THREADS=3
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$kit/.lake/build/lib/lean:$work"
cp Fronts.lean Waves.lean Edges.lean Recovery.lean Necklace.lean ../rifts/{Rift,Speed,Sharp}.lean "$work"
cd "$work"
lean --version
for patch in "$here/../hearing/s75/assembly/kit/s75-kit.patch" "$here/../edges/s76/assembly/kit/s76-kit-a2dbf4d.patch"; do
    git apply --include='lean/Ruliology/CellularAutomata/Rule30TwoColumns.lean' \
        --include='lean/Ruliology/CellularAutomata/Rule30RingEdges.lean' "$patch"
done
cp lean/Ruliology/CellularAutomata/{Rule30TwoColumns,Rule30RingEdges}.lean .
for m in Fronts Waves Rule30TwoColumns Rule30RingEdges Edges Rift Speed Sharp Recovery Necklace; do
    lean -DwarningAsError=true -o "$m.olean" "$m.lean"
done
cat > Audit.lean <<'EOF'
import Edges
import Necklace
open Moving
#print axioms checked15
#print axioms checked12
#print axioms checked17
#print axioms untouched
#print axioms enter
#print axioms finite_enter
#print axioms trace
#print axioms forever
#print axioms fast_iff
#print axioms no_edge
#print axioms Rifts.recover
#print axioms Rifts.recover_ring
#print axioms Rifts.Necklace.distinguish
EOF
lean -DwarningAsError=true Audit.lean
