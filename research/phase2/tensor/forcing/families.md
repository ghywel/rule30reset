# Assemble separate moments of determinism

Write C for centre, W for west and Y for C OR east. One tick reads

    C(t+1) = W(t) XOR Y(t).

Compare two starts. Read observations in exactly this order, relative to each start.

    C(0), C(1), W(0), C(2), W(1), C(3), W(2), …

A difference on a C step is **heard**. This includes starting on different colours.
A first difference on a W step is **hidden**. The following C was already
read and agreed, so both W and Y changed, necessarily on white. If the
starts are t < u, the moving left edge guarantees a first difference by
the time C(u), W(u−1) have been compared. See [M304](../splits/README.md)
and the kit's [window theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean).

## A maximum with an exact recursion

Let R(B) be the largest number of starts in [0,B) such that **every pair**
is heard. A group with this property will be called a family. To compute
the maximum, separate the starts in the order above. A singleton scores 1,
an empty group 0. At a C choice **add** the two child scores. At a W choice
**take the larger**. This is exact by induction. Every pair from opposite
C children is heard, and no pair from opposite W children is heard. It
also computes the minimum number of classes into which the starts can be
partitioned with no heard pair within a class. At C the classes must be
disjoint, at W the same class labels can be reused.

A clock of period p after T implies R(B) ≤ T+p for every B. We can ask
for much more than a violation of one clock. For any cutoff N, phase
modulus p ≥ 1 and desired joint depth n, it suffices to find

    R(B) > N + p·2^(n+1).

Discard starts below N. Two remaining family members have the same phase
and the same first n+1 centre bits. Because they are heard, **all the
intervening W bits must already agree**. When the centres first differ,
one tick earlier we have a common joint past of at least n and a common
phase. Thus even one sequence of large families produces the audible
splits across all depths, cutoffs and clocks. The fixed pair of local
inputs follows by R284. [Payment.lean](Payment.lean) proves this in
`locate` and `width`. Aperiodicity follows by forgetting W in the matched
past and applying `clockFree`. We have no converse for the single seed.

For a second test mark a start clear when it is heard against **all earlier**
starts. This never needs to be revised on later data once each comparison
has reached its first difference. For any clear s, T+p > s. Otherwise
compare s with s−p. This is `firstFree`. This test differs from `Safe`
in the [cost argument](bill.md), which also looks for later partners.

## A fixed local obstruction

Here is a way to work backwards from failure. A marker is a finite joint
prefix ending at a current C, with previous W bits included. Call it
recurrent if it occurs at arbitrarily late starts. Define its width to be
the supremum of family sizes among all its actual occurrences.

**If R stays bounded, some recurrent marker has this property. At every
recurrent extension of it, the next C is forced across all visits, even
the early ones.** In fact such a marker extends any prescribed recurrent
marker. Choose a recurrent extension of smallest width k, including the
original as an option. Every longer recurrent extension also has width k.
At any of them, at least one next C and W choice occurs infinitely often,
and the resulting marker has width k. A single visit with the other next C
could be added to that whole family, contradicting minimality. This proves
the assertion. An extension can itself become nonrecurrent, so the result
does not give a finite state predictor on the entire orbit.

Consequently it would suffice to rule out this **one type of permanent
prediction**, even inside the extensions of just one recurrent marker.
One needs a fork in some recurrent extension of each such prefix. Only
one branch must keep returning. The other can occur just once.

There is a direct link to deterministic stretches. If Y is also forced at
one of those extensions, W is forced there by XOR. If Y is forced all
the way from a visit to a return to the same marker, and the entire
return word recurs, the forced path repeats forever whenever that marker
appears. Indeed every intermediate choice of C and W is unique, and
after the return the same rules apply again. Two such visits would violate
the moving edge. This supplies a concrete obstruction to a minimal marker.
The missing input is that the seed supplies such returns or other forks.
The argument allows unbounded gaps between the steps where different
families can be combined.

## One exact information balance

At any decision with a+b starts in its two children, assign it the cost

    (a+b)log₂(a+b) − a log₂ a − b log₂ b,    with 0 log₂ 0 = 0.

Add costs over C decisions and divide by B to obtain A. Do the same at W
decisions to obtain L. All internal terms cancel, giving A+L = log₂ B.
Moreover A ≤ log₂ R(B). For induction up the tree, put weights a/(a+b)
and b/(a+b) on the children. At a W node a weighted mean of log widths
is at most their maximum. At C the binary entropy of the weights plus
that weighted mean is at most the logarithm of the sum of widths, by
concavity of log. Empty branches have zero weight.

Hence a clock forces L ≥ log₂ B − log₂(T+p). At B=524288 the 19 bits
separating starts divide into 15.722654 heard and 3.277346 hidden,
including the initial centre with the heard bits. Even a slowly growing
deficit in the hidden share, measured in **bits** rather than as a
percentage, suffices. This does not require a positive entropy rate
per time tick. Compare the distinct unweighted counts in
[audibility.md](audibility.md). All logarithmic calculations are diagnostics.
The width is computed in integers.

## Force a split on a specific colour or word

Require the same initial centre and restrict where the first difference
may occur. At an eligible tick add the two next-C scores. At other ticks
take their maximum. Keep taking the maximum at every W choice. Eligibility
must be fixed by the common context up to that point. Examples are a black
centre, the last three centres 001, or Y determined at a lookback up to r
that fits entirely inside the matched history. These all force **W alone**
to change at the split. At the root take the larger initial-centre score.

[stretches.cpp](stretches.cpp) and [its table](stretches.txt) give the
following exact finite widths. The lookback r columns also allow black.
The last two columns require the indicated suffix entirely after launch.

| Starts | Any heard | Black | r ≤ 4 | r ≤ 22 | 01 | 001 |
|---:|---:|---:|---:|---:|---:|---:|
| 65536 | 18476 | 882 | 1565 | 1878 | 37 | 13 |
| 524288 | 127497 | 3238 | 7266 | 10340 | 79 | 21 |
| 1048536 | 243287 | 5236 | 12274 | 18272 | 96 | 24 |

The last row leaves 40 extra ticks for distinguishing starts. Every
comparison resolved by centre offset 34. [control.py](control.py)
independently checks all 276 pairs of the explicit 24 starts, with
contacts at offsets 2 to 17. For instance the two choices at the first
001 already separate 143 cross-pairs. A start can be used again deeper
in the tree. The 001 steps on a single path must be at least three ticks
apart. The [infinite control](renewal.md) builds the same effect without
long constant runs or unbounded powers.

There are 1456 clear starts in the last row. For s=1046395, all earlier
centre prefixes fail to match within 23 bits, and W never splits first.
Thus T+p ≥ 1046396 by the checked finite data and the Lean implication.
The unique centre prefix alone supplies this finite bound. This is a
diagnostic of where the first disagreements occur, with no claim of a
record window or a formal verification of the large computation.

## Why immediate audibility is a genuine restriction

As an algebraic control let z be 1 at powers of two and 0 elsewhere.
At index k append three bits to each stream

    C = 00z,     W = z0z,     Y = zzz.

The centre equation and Y ≥ C hold. C is aperiodic by its arbitrarily
long gaps. Yet every family has size at most five. Group starts by
phase modulo 3 and, for the two nonzero phases, also by the current
block's z. Within each group the first distinguishing block must start
by revealing z through W before C can differ. This control tests only
the local centre equation. It need not satisfy the rest of Rule 30.
