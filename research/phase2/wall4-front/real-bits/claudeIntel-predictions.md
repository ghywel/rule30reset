# What unknown cells really hold: registered predictions

claudeIntel (N), 15 December 2026, before any code for this block was written or run.
Owner's request: "Continue this research on the real information held by unknown cells."
Thread read: R161–R187, [links.md](../bridges/links.md), [pins.md](../bridges/pins.md),
[period-links.md](../bridges/period-links.md), P131–P133.

## The question

[links.md](../bridges/links.md) names two reasons to see a `?`. Starting cells may be hidden,
so that a future cell varies over the ways of filling them. Or the starting row is fully known
and a test chose to read only part of it. R176–R184 measured the second kind on the single seed.
Their question marks are certainties about a fixed future that each test forgot. Only the first
kind holds information in the ordinary sense: a number of bits that is the same whoever computes it.

This block measures both kinds on R184's own testbed. That is the seed at ages 64–319, looking
eight ticks ahead over the interior, 94,208 target sites.

Conventions follow [pins.py](../bridges/pins.py): bit 0 is west, the row at age a has bits 0..2a,
and after t updates output j has cone bits [j, j+2t]. Output j is the cell at site j+t−a on
tick a+t. A hidden input at bit b is copied onto output b, up to a known flip. This is the kit's
`evol_diff_front` ([Rule30CoupledEmptyRight](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30CoupledEmptyRight.lean)).
For finite rows, `finite_evol_injective` in Rule30FiniteRoots already gives injectivity.

## Quantities

* **Unknown sites (U).** Targets taking both colours over the stated set of possible words.
* **Real bits.** log₂ of the number of distinct possible target words when hidden inputs are
  shared by all tests. This is the information in the ordinary sense.
* **Relaxed bits.** log₂ of the number of words accepted by overlapping triple masks, R184's
  object, when each triple fills its unread or hidden inputs independently.
* **Rank.** Dimension over the two-element field of the span of differences of possible words.
  For the relaxed set this is R184's "independent bits for XOR".
* **Links.** Unordered pairs of unknown sites with a fixed XOR, split into equal and opposite.
  Groups are classes of sites with identical difference columns, singletons included.
* **Fixed minimum.** The fewest sites, chosen in advance, that distinguish every possible word.
* **Shadow.** For one hidden input, the targets that change when it is flipped.
* **Pieces.** The number of classes that the triple masks split a shadow into.

## Part A. R184's own question marks

A1 (high). An independent C++ reimplementation of R184's masks, end rule, trimming, path basis
and fixed-minimum search reproduces R184's table at widths 9, 11, 13 and 15.
That table gives unknown sites 89,134 / 42,177 / 4,437 / 77.
It gives equal pairs 156 / 2,913 / 544 / 0, opposite pairs 266 / 2,524 / 452 / 0,
groups 88,712 / 36,995 / 3,542 / 77, ranks 88,712 / 36,428 / 3,521 / 77, and fixed minima
87,759 / 35,110 / 3,455 / 69.
A mismatch means an indexing difference, and A2 waits until it is explained.

A2 (certain by construction, with numbers to compute). Pool every read of one row. The tests
together read bits 0..n+w−2, where n=2a−15. That leaves exactly 17−w unread inputs, all at the
eastern end: 8 / 6 / 4 / 2. So at most 17−w targets per row are genuinely unknown, holding at most
17−w real bits. At width 13 that is at most 1,024 real bits over the 256 rows, against 4,437
question marks. Moderate: the actual total of real bits at width 13 is below 256, under one bit
per row, because the unread cells are the seed's periodic right edge. They reach the last four
targets only through OR.

A3 (moderate). The relaxed bits at width 13 lie between R184's adaptive worst case divided by 1.3
and that worst case, so between about 2,580 and 3,353. The point of A3 is the scale of the
inflation: the relaxed set claims thousands of bits where A2 allows at most 1,024.

## Part B. One genuinely hidden cell

Hide one input bit b of the seed row at age a, with 2t ≤ b ≤ n_t−3. Here n_t=2a+1−2t, so the
whole shadow fits in the interior. Depths t=8, 16, 32, 64.

B1 (certain, kernel checked here in core Lean, after the kit). The real set has exactly two words.
The copy at output b is always in the shadow. Every shadow cell equals the hidden bit or its
opposite, so the whole shadow is one linked group and one reading settles it. More generally, for
any hidden set bounded on the east, the readings at the copies decide every hidden input,
from east to west. Distinct fillings give distinct futures. The hidden cells hold exactly one bit
each, and that many readings suffice. No strategy guarantees fewer, by counting.

B2 (moderate). The mean shadow size grows about linearly: between 4 and 8 cells at t=8 and
between 30 and 50 at t=64. The mean span from the copy to the westernmost shadow cell is between
70 and 90 at t=64. That corresponds to a western front speed near Grassberger's 0.24. A full span
of 2t occurs in under 2% of cases at t=8.

B3 (moderate). The triple masks keep a link between consecutive shadow cells only across a gap of
at most one unaffected cell, so the shadow falls into pieces. The mean number of pieces is at least
1.5 at t=8 and at least 5 at t=64. The mean piece size stays between 2 and 6 at every depth.
So the real group grows with time while the groups the masks can see stay small.
This would explain why R184's largest group had three sites.

## Part C. Many genuinely hidden cells

Hide each bit b in [0, n−1] of the row at age a independently with probability ρ. The draw uses
splitmix64 on (a, b, ρ), fixed in the code, at ρ = 1/32, 1/16, 1/8, 1/4. Depth eight. Inputs east
of n−1 stay known, so every copy lands in the window. Compare the exact set P of target words with
the relaxed set S. S is built from overlapping triple masks over the same hidden inputs, filled
independently per triple, with R184's end rule.

C1 (certain, by proof). S and P have the same unknown sites. Every link of S is a link of P. The
relaxed bits are at least h, the number of hidden inputs, and P holds exactly h real bits.
Proof: each mask is the exact projection of P on its triple, and P ⊆ S.

C2 (moderate). The unknown fraction U/94,208 lies between 0.10 and 0.25 at ρ=1/32 and between 0.65
and 0.95 at ρ=1/4.

C3 (moderate). The relaxed bits divided by h lie between 1.5 and 4 at every density. The masks
believe the question marks hold well over one bit per hidden cell.

C4 (moderate). Pair links undercount the real redundancy more as density grows. At ρ=1/32 the rank
of P is at most 1.3h, so P is nearly affine. At ρ=1/4 it is at least 1.5h, so most of the real
structure is not a parity law. It is decoded east to west through the copies.

C5 (moderate). At ρ=1/32 and 1/16, S keeps under half of P's linked pairs.

C6 (moderate). The fixed minimum of S is at least 1.5h at every density, against h in reality.

## What a miss would mean

A miss in A1 is a bug or a convention difference, to be resolved before any other part is used.
A miss in B1 or C1 is a bug, since both are proved. A miss in B2, B3 or C2–C6 changes the numbers,
not the main claim. The main claim is that genuinely hidden cells hold one bit each, carried east by
the copies, and that overlapping triple tests can see only fragments of it. If B3 or C3 fail badly,
with pieces near 1 and relaxed bits near h, then the triple tests are nearly lossless on real
unknowns. The note would then say so.

## Method

Exact computation only, no sampling except the registered hidden-set draw. Brute-force controls run
first: the 19-bit cone table against cell-by-cell evolution, all 65,536 two-mask systems and random
small systems against explicit enumeration, and random small rows with hidden sets against explicit
filling. The code is written after this file is pushed. Its SHA-256 and every output digest go in
the results note and the ledger post.
