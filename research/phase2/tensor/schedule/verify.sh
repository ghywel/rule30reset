#!/usr/bin/env bash
# Run against a kit checkout at 89a5cce. Products and certificates stay local.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "$1" && pwd)
test "$(git -C "$kit" rev-parse HEAD)" = 89a5cce47c98980d9b0cf29176bb81c6856790dd
git -C "$kit" diff --quiet HEAD -- lean
mkdir "$2"
out=$(cd "$2" && pwd)
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
(cd "$kit/lean" && lake build Ruliology.CellularAutomata.Rule30EdgeLocation \
                              Ruliology.CellularAutomata.Rule30SeedLeftSide) > "$out/lake.log"
cd "$out"
cp "$here/Schedule.lean" .
export LEAN_PATH="$kit/lean/.lake/build/lib/lean:$out"
lean -DwarningAsError=true -o Schedule.olean Schedule.lean
leanchecker Schedule
cat > Claims.lean <<'LEAN'
import Schedule
open Ruliology.CellularAutomata.Schedule
#check front
#check one
#check four
#print axioms one
#print axioms four
LEAN
lean Claims.lean | tee lean.txt
! grep -q 'sorryAx' lean.txt
clang++ -std=c++17 -Wall -Wextra -Werror -O3 "$here/schedule.cpp" -o schedules
./schedules > schedule.txt
python3 "$here/late_entry.py" > entry.txt
python3 "$here/project.py" > projection.txt
python3 "$here/branch_returns.py" > branches.txt
python3 "$here/access_pair.py" > access.txt
python3 "$here/independent.py" > independent.txt
for name in schedule entry projection branches independent; do
  cmp "$name.txt" "$here/checks/$name.txt"
done
# LRAT byte streams can change with solver versions. The script checks
# each proof twice and replays the witnesses. Compare the formulas here.
cut -d' ' -f1-4 access.txt > access.formulas
cut -d' ' -f1-4 "$here/checks/access.txt" | cmp - access.formulas
echo "Both clock claims, the finite eastern restrictions and the alternating tests replayed."
