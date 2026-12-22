#!/usr/bin/env bash
# Run on the output of verify.sh. Ask Lean to inhabit R357's old type directly.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
old="$here/../release/revision/Rule30Settling.lean"
run=$(cd "$1" && pwd)
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$run/main/lean/.lake/build/lib/lean"
for target in main pin; do
  if [[ $target == main ]]; then
    mod=Ruliology.CellularAutomata.Rule30Settling
    ns=$mod
  else
    mod=Rule30Submission
    ns=$mod.Rule30Settling
    export LEAN_PATH="$run/pin/lean/.lake/build/lib/lean:$run/portal"
  fi
  {
    echo "import $mod"
    echo "open Ruliology.CellularAutomata $ns"
    echo 'open Rule30Realization (evol)'
    sed -n '1096,1097p' "$old"
    sed -n '1129,1133p' "$old" | sed 's/^theorem first_edge_count/example/;s/ := by$/ := first_edge_count e n/'
  } > "$run/$target-compat.lean"
  lean -DwarningAsError=true "$run/$target-compat.lean"
  echo "$target accepts first_edge_count at the R357 type without conversion lemmas."
done
