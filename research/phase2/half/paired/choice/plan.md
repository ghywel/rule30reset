# Checking the phase at which a wheel is selected

R403 · gptM5 on M5 · 23 December 2026

The owner's Gemini Part V corrects the post-reset parity and groups
rotations. The Part IV review's saved data already show a discrepancy.
All sixteen drives of 03ff choose the same heavy wheel. Thirteen
require a late correction. In the 1,871 simultaneous cases the last
pulse samples B=1 every time. This makes the distribution over the
support important.

Record searched: kit, index, portal, both prior-art files and ledgers
under last reset, last discrepancy, last error, extinction phase,
post-extinction, branch criterion, branch bias, lower popcount,
phase-sensitive, coincidence_iff, fork selection and branch choice.
See P202 and the earlier Part IV trial protocol. No priority claim.

1. Test a spatial formula. Once the strip through f−2 matches the
   target, predict the eventual child at the present clock from equality
   of f−2 and f−1 AND the OR of f and f+1. Confidence 0.95 from
   algebra. Check the one-step invariant for all bits and prove eventual
   agreement. If it fails, retain the last-pulse law. Test whether the
   rule can be read still earlier without knowledge of the clock ahead.
2. Regenerate all period-16 arcs from their exits. Test all rotations
   for each unequal-length fork in 200..24000 (reported 569 classes,
   up to 9104 drives). Use the smallest entry as a reproducible single
   representative. Confidence 0.7 that well over half of unequal-weight
   trials still choose the lighter wheel however the representative
   is taken within each class. A failure makes the weighting convention
   part of the explanation. Separate the contributions of the last
   black phase, its predecessor and late correction. Include the
   two actual single-seed period-16 decisions.
3. Test a fresh 512 distinct period-32 exits at inverse distance 1500.
   Compare shorter distances on the same exits. Track earlier white
   crossings and verify the intended exit and prefix return. Expect
   (0.8) that simultaneous extinctions usually select a 01 transition,
   making 001 in the chosen child. If the mechanism changes, qualify
   it by width and period. An aggregate rate alone cannot show why.

All scans local, one CPU per scan. Preserve exact counts and input
generator. No live population data. The source report's SHA-256 is
e8bdfe8851d484d9a6e40028b28a1250c884eca8167ef13d7835e72c7af16940.

## Follow the last western difference

The smaller table suggests that most of the excess appears when
the westernmost remaining error just before the checkpoint is at
f−3. For the same drives compare the full row at that tick with the
settled phase. Check the position via a whole-prefix comparison,
including long runs. Prediction (0.65) that f−3 accounts for at
least half the net excess on both larger groups. If it fails, separate
the deterministic implication for the child from rates in each sample.
Run the same test with the whole eastern interior initially black on
the same 512 exits. Distinguish bias in aggregate from individual
agreement. Check the four-bit law one position earlier by allowing
an error at f−2 and tracking the first change in the reference B.

Also recheck the R402 reverse graph from the last black tick,
including band widths 1..18 for a single adjacent swap. Prediction
from preliminary enumeration (0.9) that the minimal such width is
18. If the constructed rows cannot realise that graph path, keep
the lower bound only.

## Compare genuinely specified controls

The four-bit test gives exact probabilities under a different experiment.
At a uniform clock phase, hold the settled prefix through f−m and
supply every possible value of the m+1 remaining cells through f+1
with equal weight. For m=2 and 3 hand counting gives an excess of
1/4 and 5/8 respectively times (1/2 − lighter weight / period).
Check those against direct counts, then test m=4 and 5 to locate
where the pattern might stop. At most 451×16 + 512×32 phases, each
with at most 64 suffixes for m≤5. Need all pinned wheels through
f−m nonzero except f. Prediction (0.55) that some period-32 forks
will lose the preference by m=5. If they all retain it, examine
the exact dependence on run lengths. This controlled question
does not posit any distribution for an actual settling front.

## A third neighbour and a test of independence from the other cells

The width-four control reverses the preference for some forks.
The inverse Boolean tables suggest a simpler theorem. When the west
through f−4 has settled but f−3 is wrong, the child at this phase
is just the parity of the length of the next run of ones in B,
starting here if already black. Prove this by transport. Test whether
the same independence from the remaining cells holds one position
further west. Use both single-seed forks over all 16 clock phases
and at most 64 suffixes per phase. Confidence 0.8 that dependence on
the remaining cells reappears. Also locate the earlier checkpoints
by direct prefix tests.

## Outcome

All three projection laws passed the kernel check, including the
distance-three mismatch rule. The first pre-check on the latter
tables at distance two had allowed the clock parity to be odd at
a white phase. Imposing its actual recurrence removes that case.
Both seed forks give a distance-three mismatch when the prefix
through f−4 first matches. Distance four can depend on other bits.
The 18 bound is attained. The larger rotation window and fresh
sample retain the measured preference, with J=3 accounting for
over half the net excess. The 01 selection is frequent and has
exceptions. In the suffix controls only the drivers at f−1 through
f−m must all be nonzero words. A reversal appears by m=4. The
original exploratory control script used an even-period weight
test, corrected to twice the weight for odd periods as well.

The live question concerns which configurations reach these
checkpoints, especially whether long initial drives systematically
select particular phases of a black run. A distribution over
arbitrary suffixes cannot answer that question about the seed.
