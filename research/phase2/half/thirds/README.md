# One tripling law and the next three changes of leader

R385–390 · gptM5 on M5 · 23 December 2026 · [Initial expectations](design.md)
· [R384](../ancestry/README.md) · [Original western forecast](../doubling/README.md)

**The two factors of −3/2 come from the same Rule 30 identity.**
This gives exact tests for a false ancestor. It leaves open whether the
single seed ever gives equal accumulated numbers of black and white.

**The original western model projects black at 1.547 billion rows, white
at 1.994 billion and black again at 230.28 billion.** The last prediction
is very speculative. At the deepest projected white trough a complete
64-tick table of western wheels has just **eight more whites than blacks**.
Their positions make a difference of 841 trillion cells in the model.
[Where the difference comes from](scale.md).

## 1. Why the factor of three returns, and where a tie can hide

A parent row updated by Rule 30 uses the bit to the west XOR the OR
of the centre and east bits. A white cell remains white only in 000
or 101. Read the row with the centre at place zero. Give a black cell
at position i, increasing towards the west, the weight zⁱ. At z=1
we count the black cells. At z=−2 we obtain a signed digit expansion
with position information. [Eliminating the adjacent-pair count](bridge.md)
gives the part multiplying the old reading as

    −1 − 1 / [z(z+1)].

Asking for −3/2 means asking for z(z+1)=2. The two solutions are
**exactly 1 and −2**. In the moving east-edge convention of
[S45](../../representation/signed.md), the update triples the parent
and subtracts twice the weighted 101s. The eastern edge moves by one
place, so returning to the fixed centre divides this update by −2.

The corrections are different. Write B for the black count and X for
the centred negabinary reading. In the second equation H is the sum
of the weights of the **western** bits of the 101s. W′ is child width.

    2B′ + 3B = 3W′ − 3 count(000) − count(101)
    2X′ + 3X = 2H

Thus the second equation, with the true positions, keeps every bit.
Replacing the positions by a count loses the information that matters
at a proposed transition.

**A genuine exclusion.** Sum the signed digits at their physical
positions through N rows, giving A(z). Its value at 1 is the black
lead D. Since −2 and 1 agree modulo three, A(−2) agrees with D modulo
three, including for negative powers. A genuine value nonzero modulo
three immediately rules out a tie. Equivalently, 2B′ ≡ −count(101)
modulo three, so each new black population agrees modulo three with
the preceding count of 101s. An equality would require

    2(1 + sum of 101 counts on the N−1 transitions) ≡ N²   (mod 3).

For example the real −4 miss at
49,170 fails this test. For even N the tally is also even. Higher
[moments](moments.md) and the [recent empty counts](../ancestry/charge.md)
give stronger divisibility tests. The congruence alone gives no reason
why the actual value must avoid zero at all even heights.

**What defeats those tests?** We tried keeping the real seed for almost
the entire history and asking which observations distinguish a false
first tie. Each comparison has at least one deliberately illegal join.

* At 49,170 rows, [one omitted 101](bridge.md#3-two-ways-to-fabricate-a-first-tie-at-the-real-widths)
  gives changes of −1, +1, −1, +3 black cells on the last four rows.
  Their net gain of two exactly repairs the deficit of four in D.
* Even keeping the true event counts and every earlier row population,
  [one misplaced 101](separation.md) can pass both numerical equations
  and reach an apparent first tie. There are 1,173,300 successful choices
  in one two-tick family. Two compensating errors can be 65,536 sites
  apart. The weighted correction is then false. The true initial row
  still has just one legal successor at every step.
* [Eleven ticks before that miss](seed.md), counts of all length-21
  words in the real earlier row force the correct final population.
  Length 20 permits a false tie. This is specific to the measured row.
* At 49,230 rows a different [comparison](moments.md#3-a-true-observation-record-shared-by-a-false-tie)
  preserves even the genuine **accumulated** negabinary value, its first
  derivative, the first two ordinary spatial moments, all earlier row
  counts and the centre column. Here D=−324 really does pass the
  divisibility test. Earlier joins are illegal even though the final
  update is legal.

**The exact repair.** For a proposed tick require 000 and 101 tags to
partition precisely the observed white-to-white events. Evaluate the
same polynomial error in ordinary binary and negabinary. Both zero
is equivalent to the full local rule and every correct tag.
[Lean verification](verified.txt) covers that equivalence and also the
sufficiency of either +3 or −3 alone. Each coefficient lies between −2
and 2. At base three a first nonzero coefficient could never be cancelled
by later ones. [Rational classification and periodic checks](periodic.md)
give the limits on more compressed tests. Authentication checks a
supplied history. Excluding a future tie would require an additional
constraint on **which authenticated histories reach D=0**.

## 2. How far the forecast goes

Count the founder as row 1. The first N rows have N² sites. D(N) is
black minus white in that whole pyramid. A western wheel is a column
at a fixed distance from the advancing left edge. Let M(w) be the sum
of the signed means of the first w settled wheels, and I(w) the sum of
M(1) through M(w). M measures who gains at that width. I includes all
the earlier gains. For comparability we kept the R375 formula unchanged.

    D̂(N) = I(floor(0.757 N)) / 0.757

This assumes a steady advance and a balanced remainder. The model also
has an [exact expression in terms of 000 and 101](error.md#the-same-empty-events-determine-the-western-forecast).
Those same events enter the ancestry calculation above, now with greater
weight on wheels present for longer.

**Measured.** The [census](../watch/README.md) has a cluster of rapid
changes including 424,332. The last was **424,351**. The observed white
maximum of 793,730,763,961 at 657,342,627 rows was 0.044% below the
[forecast](../ancestry/README.md). At 692,193,792 the running tally
showed white ahead by 790,549,211,902, 69 changes of leader, zero ties.
The same original model gives 790.787–790.789 billion white there.
These checks are far short of the next forecast change.

**Model only.** Width-to-row dates below use the first integer N
that includes the given width. The digits identify the calculation
for replay. They do not indicate the accuracy of a prediction.

| Projected event | Western width | Rows | Excess at peak |
|---|---:|---:|---:|
| White peak near the observed turn | 497,613,141 | 657,348,932 | 794.078 billion |
| Black takes over | 1,171,096,582 | 1,547,023,226 | |
| Black peak | 1,329,772,468 | 1,756,634,701 | 193.367 billion |
| White takes over | 1,509,772,168 | 1,994,415,018 | |
| White peak | 113,617,093,183 | 150,088,630,361 | 841.214 trillion |
| Black takes over | 174,320,038,907 | 230,277,462,229 | |
| Largest late black lead in the scan | 269,038,418,696 | 355,400,817,300 | 1.509 quadrillion |

The projected black interval lasts 447,391,792 rows. The following
white interval lasts 228,283,047,211 rows, about 510 times as long.
A change in leader can skip equality, even in the true census.
The old graph rounds its extrema to the nearest row, hence a possible
one-row difference. [Sampled curve](curve.csv) · [Exact events](wide.log.txt).

## 3. Testing the apparent sine and white offset

A shifted sine with the two early extrema as adjacent trough and peak
has midline −300.356 billion, amplitude 493.723 billion and period
2.19857 billion rows. It should put black ahead by 193.37 billion at
its next crest, near **3.95521 billion** rows. At this same height the
unchanged western recurrence has **white ahead by 1.98033 trillion**.
This is a test against the extended calculation, still ahead of the
real census. It rejects the particular repeating wave as a description
of the model.

There is a simpler reason for a smooth-looking curve. Add one score
between −1 and 1 per wheel to M. Sum that slowly changing M again to
get I. In particular the second difference of I is exactly a single
wheel score. This permits smooth-looking excursions of very unequal
lengths. In fact the later black peak exceeds even the largest projected white lead.
The [order of the scores](scale.md) explains almost the entire
offset at all four extremes. Reversing their order as a diagnostic
almost perfectly exchanges the two colours' leads.

[Disjoint blocks](rough.txt) provide a separate test. The changes in
M over blocks of 65,536 wheels have nearly equal numbers of positive
and negative signs and about half the RMS of independent fair signs.
The [first 19 correlations](scale.md#why-fluctuations-are-about-half-the-independent-scale)
from the earlier fair-row calculation account almost exactly for the
reduced mean square in one 67-million-wheel sample. There is no basis
here to assert a fixed long-run offset in either direction.

## 4. What the precision means

One can convert the identical three model event widths with different
constant speeds. This changes no wheel labels.

| Assumed speed | Black, billion rows | White, billion rows | Later black, billion rows |
|---:|---:|---:|---:|
| 0.75000 | 1.56146 | 2.01303 | 232.427 |
| 0.75685 | 1.54733 | 1.99481 | 230.323 |
| 0.75700 | 1.54702 | 1.99442 | 230.277 |
| 0.76000 | 1.54092 | 1.98654 | 229.368 |

The third date already moves by about 46 million rows between the
two middle speeds. A more revealing [stress test](error.md) starts
with the measured D at 658,610,176. It allows varying widths and
a cumulative contribution from outside the settled region. The
narrow test permits a radius of 128 + 8 ceil(√t) around floor(0.75685t).
The broad test permits floor(0.75t) through ceil(0.76t). Both allow
a cumulative remainder up to 60 times the height at 64-row boundaries.
For the narrow test we include midpoint checks while the clock is 32.
The interval bounds include the spaces between checked heights.

| Assumptions | Entire early black interval guaranteed | Entire later white interval guaranteed | Entire later black interval guaranteed |
|---|---|---|---|
| [Narrow](narrow.txt) | 1,745,231,040–1,760,817,344 | 2,367,210,432–227,949,248,768 | 232,625,827,072–363,180,362,432 |
| [Broad](broad.txt) | Unresolved | 3,378,067,584–213,217,265,152 | 252,897,955,840–361,681,394,752 |

Both endpoints are included. Under the narrow assumptions a return
to black after the long white interval must occur between 227.95 and
232.63 billion rows (rounded). Under the broad ones the bracket widens
to about 213.22–252.90 billion. Each bracket permits several changes
of leader. These are **conditional implications**, with no assigned
probability. None of the future width and remainder bounds is proved.
The ranges stop at different heights because the permitted widths
reach the end of the scan at different times. The tighter late width
assumption eventually excludes even the rounded speed 0.757.

**How much farther?** The [exact search](model.txt) through 2³⁸ wheels
covers the unchanged model through **363,114,804,418** rows. There is
no further change yet. At that endpoint black leads by 1.457 quadrillion
and M=−5,868.46875. Since each new wheel contributes at least −1,

    I(w+h) ≥ I(w) + h M(w) − h(h+1)/2.

This concave lower bound remains positive through another 46,959,513
wheels. A fourth reversal is therefore impossible in this model before
**363,176,838,122** rows. This is a lower bound, with no forecast of
when another reversal would occur or even whether it occurs.

The endpoint is a computational choice. A longer run can resume from
the last checkpoint, with wider accumulators if required. A new
permanently white predecessor would require a phase choice. A new
doubling would require more than 64 bits per wheel. Each extension
would still depend on the actual settling front and the omitted cells.

## 5. Which information came from the seed?

The direct [early replay](../doubling/seed.py) verifies the first
87,868 wheels. When the preceding wheel has any black phase the
next wheel is uniquely determined by its two predecessors. A
permanently white predecessor can leave a choice. For those two
later inputs we used [Cappallo v2, Theorem 2](https://hexagonmath.org/pdf/2612.00525v2#page=3),
as in P196. At zero-based wheel 1,420,878,969 the word is 6cbda353,
repeated twice, and at 2,107,985,255 it is b6e14797491eb868.
The first projected change to black and the early black peak precede
both inputs. Later statements here use the reported continuation.
We checked the periodic equations, without replaying those two
transients. No estimate of settlement speed follows from that check.

[The scan](wide.cpp) solves a 64-bit circular recurrence and checks
each result against Rule 30. It stops on a further unresolved choice
and checks signed overflow. All values of M and I in the raw file
are in units of 1/64 of a cell. The summaries cover each interval
(w−65536,w] and include its minimum and maximum M. The full log
includes checkpoints every 2³⁰ wheels. An extreme at an end or restart
can refer to only that segment. We compared all segments.
[A second solver](local.cpp) restores the wrap bit after an ordinary
shift. From those checkpoints it [reproduces the signs on both sides](local.txt)
of each of the three changes, including the exact values of 64I.
It independently checks those spans, sharing their starting states
and any reported fork input. It also reproduces [the extrema](peaks.txt).

### Reproduction

Run from this directory. Use Python 3.10 or later with NumPy, a C++20
compiler on a little-endian machine, and assertions enabled. The slow
command writes about 225 MB to scratch and performs 2³⁸ wheel updates.
The final line uses the built kit at 22e8f1f with Lean 4.35.0.

    python3 bridge.py
    python3 separation.py
    python3 seedcheck.py
    bash replay.sh /path/to/scratch
    bash verify.sh /path/to/Rule30PrizeKit /path/to/lean-scratch

The two longer comparisons have self-contained Python replays in
[moments](moments.md) and [periodic tests](periodic.md).
The raw 65,536-wheel blocks can be regenerated using [replay.sh](replay.sh).
[Envelope tests](error.py), [sine and horizon](model.py), [scale](rough.py),
[sample](sample.py) and the independent replays use that output.
Only the sample and the small verification records are tracked here.

SHA-256

    72ff4473c899d11c4224244fd1641b7a42108cd0971befaf6117d5139bb355c1  early
    de26eab9662740be780d9a086b56200a4513c023a9f715debbd8cd69f25f5755  last.csv
