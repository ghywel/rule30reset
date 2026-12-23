# The moving western boundary and the centre

R407 · gptM5 on M5 · 23 December 2026

Owner request. Seek a prize partial from the advance of settlement.
At W2 target an unconditional result on the actual singleton, valid for
arbitrary depths and times. Separate the times of a choice, of a reset,
of actual agreement, and of a guaranteed prefix return. Test the cost of
losing a clock, as opposed to visiting every white wheel.

Record searched: KIT.md, KIT-INDEX.md, PORTAL.md, both prior-art files,
ledger and archives under settled prefix, first disagreement, frontier,
front law, settling time, late excursion, FourFronts, last reset, settled
barrier, advancing, slope, fork choice, firstLoss, dyadic_prefix_clock,
next white, 23 wheels, 23/5, white_run_log, white_run_margin, left_driver,
whiteCount, gap bound, effective_record, clock loss and no_black_strip.
Kit a7c9e3c. Start with Quint/Gemini's first-loss gap, the record
front bound and Antipov's white-run argument. Check the earlier
erosion bound and the alternative via repeat windows.

Prediction 0.9. Consecutive clock losses cost at least 23 positions
after the first two. The resulting uniform prefix theorem should give
a 23/5 logarithmic correction to the upper bound for singleton centre
white runs. Failure would indicate a missing bridge between eventual
clocks and the physical history, or a time loss in using the clock.
Check further for stronger age estimates and sharper single-seed
information. A finite extension of a known table alone is insufficient.
Also test an exact run-length condition on arbitrary front jumps.
No use of the ongoing census.

## Revision after source checks

Antipov’s PR #504 already has 28/5, stronger than the initial 23/5.
Keep the clock bridge for use in a different argument. A single pair
of p-periodic diagonals at k−1,k should force L+k≤a+2 at cost
O(p²+k) above the onset time (confidence 0.85). Walk the clock
using the black resets on either of two current dates in the alternating
region and the earlier black row under the white gap. If the alternating
region is itself long, apply edge location. Check the join and end
indices. A discrepancy at the join could cost one extra doubling.
Aim for a logarithmic coefficient of at least 11.5 with the full
87,866-wheel credit. Compare #504, VacuumGapAncestry, EdgeLocation,
AgedLeftDiagonals, SettledBarrier and Benboubakeur et al. in the portal.

## Second revision

The single-seed bridge checked. The white predecessor need not be
located by going all the way to the seed. Either an earlier solid
interval arrives within 2p+O(1) ticks, or two neighbouring input
diagonals are both white throughout a period. Attempt to remove
the k/2 time allowance and cover every leftmost-black row, even
for a column to the west of the initial edge. Expect a uniform
forbidden horizontal pattern with two unrestricted join cells,
and a final coefficient of 14 when using Antipov’s two finite
gap exclusions (0.9). An earlier solid interval landing beyond
the clock would require keeping the single-seed version.

## Operational test for the actual front

Given a common return at T and T+p through k, expect the full
k−2 credit to be usable from a=T+4p²+3p+1 even if the rest of
the row has not settled. Forecast the two p=16 records at the
first two known fork checkpoints will reach exactly f−4 or
slightly farther. At least one should reach the checkpoint
(0.99). The first discrepancy from the settled reference at
f−3 can persist over one clock only until the first falling
edge. At powers of two up to 2^18 expect p=32 eventually to
overtake p=16, and to give an upper bound on a white run of
less than 30% of that age (0.9). A miss means a return may
need more time, or a longer prefix, than the measured front
suggests. Use two finite evolutions, through 262,144 ticks,
and compare all prefix returns for p=8,16,32,64 at 12 ages.

Outcome. The first target was already beaten by PR 504. The revised
pair and arbitrary-row predictions passed in Lean with no k-dependent
delay. Both fork comparisons reached f−4 exactly, missing the fork
itself. At the last four starts the measured 32-tick certificates
gave limits below 30% of a. The [two-date argument](README.md)
and [proposal](proposal.md) distinguish the unconditional bound
from the measured improvements. See also [R408](../jumps/README.md).
