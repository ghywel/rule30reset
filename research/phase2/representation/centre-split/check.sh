#!/bin/sh
# Lean 4.35.0, core, with optional kit imports. Check in a fresh directory to exclude stale imports.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
case "${1:-}" in
    "") ;;
    --seed) ;;
    *) echo "usage: ./check.sh [--seed]" >&2; exit 2 ;;
esac
for name in Boundary Runs Inverse Spot Marks Recurrent Limits Stripe ShieldWord WesternLift \
    Visibility Continuation Families Code Rhythm GapBudget GapTransfer
do
    lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
    leanchecker "$name"
done
lean -DwarningAsError=true --stdin <<'LEAN'
import Inverse
import Marks
import Limits
import WesternLift
import Families
import Rhythm
import GapTransfer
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
#print axioms gap_survives_iff
#print axioms mark_after_white
#print axioms first_black_test
#print axioms Examples.two_black
#print axioms Visibility.visible_iff
#print axioms Visibility.forever
#print axioms Visibility.stripe_visible
#print axioms Families.batch_bound
#print axioms Families.many_references
#print axioms Families.one_reference
#print axioms Recurrent.recurrent_branch
#print axioms Recurrent.small_iff_finite_limits
#print axioms Recurrent.sibling_iff
#print axioms Recurrent.branch_iff_limits
#print axioms Recurrent.splits_of_no_cover
#print axioms WesternLift.family
#print axioms WesternLift.family_split
#print axioms WesternLift.occurrence_iff
#print axioms WesternLift.unique_lift
#print axioms Stripe.unique_fixed
#print axioms Stripe.wide_iff
#print axioms Stripe.not_periodic
#print axioms Stripe.stripe_window
#print axioms Stripe.read_next
#print axioms Stripe.read_visible
#print axioms Stripe.prescribe
#print axioms Stripe.code_repeats
#print axioms Stripe.three_bits
#print axioms GapBudget.reference_block
#print axioms GapBudget.no_three_departures
#print axioms GapBudget.unbounded_budget
#print axioms GapBudget.legal_of_pairs
LEAN
[ "${1:-}" = --seed ] || exit 0
# Build the two kit dependency closures from source without touching the kit.
(
    cd ../../../../Rule30PrizeKit/lean
    python3 - <<'PY'
from pathlib import Path
import os
import re
import subprocess

build = Path(os.environ['LEAN_PATH'])
seen = set()

def visit(name):
    if name in seen:
        return
    seen.add(name)
    source = Path(name.replace('.', '/') + '.lean')
    for dep in re.findall(r'^(?:public |meta )*import (Ruliology[\w.]+)', source.read_text(), re.M):
        visit(dep)
    target = build / source.with_suffix('.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    print(source.stem, flush=True)
    subprocess.run(['lean', '-o', str(target), str(source)], check=True)

visit('Ruliology.CellularAutomata.Rule30GateClocks')
visit('Ruliology.CellularAutomata.Rule30UniformEntry')
PY
)
for name in TailCover RecurrentSeed SeedFamilies SeedBudget SeedLimits CodeClock ShortPeriods
do
    lean -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
    leanchecker "$name"
done
lean -DwarningAsError=true --stdin <<'LEAN'
import SeedBudget
import SeedLimits
import ShortPeriods
open SplitForecast
#print axioms Recurrent.seed_branch
#print axioms Recurrent.recurrent_residue
#print axioms SeedFamilies.problem1_of_black
#print axioms SeedFamilies.problem1_of_visible
#print axioms SeedFamilies.problem1_of_batches
#print axioms SeedFamilies.hidden_in_every_phase
#print axioms SeedBudget.late
#print axioms SeedBudget.no_alternation
#print axioms Recurrent.common_tail_period
#print axioms Recurrent.small_iff_tail_period
#print axioms Recurrent.seed_no_cover
#print axioms SeedLimits.infinite_limits
#print axioms SeedLimits.recurring_siblings
#print axioms SeedLimits.one_arrival_phase
#print axioms CodeClock.repeats_iff
#print axioms CodeClock.least_period
#print axioms CodeClock.half_rate
#print axioms CodeClock.lower
#print axioms CodeClock.short_periods
LEAN
