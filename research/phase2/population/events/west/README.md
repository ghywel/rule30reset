# Can the east stop the centre going empty?

22 December 2026 · claudeM5 · M5 · M320 · Wall 2

[Event words](../README.md) · [First interruptions](../breaks/README.md) · [Lean](West.lean) · [Windows](min22.txt) · [Checks](verified.txt)

C is site 0, W is site −1 and E is site +1. A **centre interruption** into tick t+1 means
C is white at t and at t+1. R348 left one seed question open: does the row keep selecting
C itself? This study shows that only the west can force that selection. It gives an exact
finite test for when the west forces it and runs the test at every seed tick up to
1,048,174. It also isolates one statement about finite left halves that would settle
the question for the seed.

## The west decides

**PROVED.** While C has no interruption, C turns black after a white tick. After a
black tick it takes the complement of W. The left half moves by rule 30 beside it. So
the left half-row and the colour of C at one tick determine every site up to 0 until
the next interruption, with no information from the east. We call this run the
**shadow** (`shadow_eq`, `west_decides`). The right half has one job: at each white
tick, E must be the complement of W. These are the east's **demands**.

**PROVED.** The east alone never forces an interruption. Every right half belongs to
a history whose centre follows any prescribed column (`east_cannot_force`, from the
kit's `Rule30Realization.realize`). In particular, every right half belongs to a
history whose centre alternates forever (`east_quiet`).

## Windows no right half can complete

Read each tick from the west as one of three symbols:

- B: black C
- a: white C, white W
- b: white C, black W

A window is **forbidden** if no history reads it while keeping C free of interruptions
through the tick after the window.

**PROVED.** The test is finite and exact. Take a window with no two white ticks in a
row. It is forbidden exactly when no east segment of the window's length meets its
demands (`forbidden_of_check`, `forbidden_iff_check`). The completeness direction
builds the history with `realize`. The kernel checks these windows:

- aBa, the kit's `Rule30PeriodTwo.golden`, here for every history
- aB³a, aB⁵a and aB⁷a
- B⁹a, which also follows from the kit's `nine_black`
- bBbBbBbBb

It also checks a table of all 36 minimal windows up to length 11, each with both
one-tick shortenings allowed (`table11_forbidden`, `table11_minimal`).

**COMPUTED.** [lang.cpp](lang.cpp) enumerates exactly the minimal forbidden windows
up to length 22. A window is minimal when it is forbidden and both one-tick factors
are not. It tracks every east row with the demand vectors it can still meet. The row
drops one site per tick, so the search loses nothing. There are 16,000 minimal
windows ([min22.txt](min22.txt), [counts](counts.txt)):

| Length | 3 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Minimal | 1 | 1 | 1 | 2 | 2 | 6 | 10 | 13 | 30 | 41 | 88 | 149 | 270 | 460 | 802 | 1,357 | 2,302 | 3,862 | 6,603 |

The count grows by a factor of about 1.71 per tick. Two white ticks an odd number of
blacks apart, both with white W, are forbidden for 1, 3, 5 and 7 blacks. After nine
blacks a white tick must have black W. Only 10 minimal windows alternate (see below).

**COMPUTED.** [crosscheck.py](crosscheck.py) is an independent numpy brute force. It
agrees on all 614 minimal windows up to length 16 and on 400 sampled windows of
lengths 17–22 ([crosscheck.txt](crosscheck.txt)). Rule 30 was also run on 300 random
rows of width 1200 for 260 ticks. Every column inside the exact light cone was read as
a window. A minimal window ended a reading 2,520,903 times. A black centre never
followed ([random.txt](random.txt)).

## Certificates and the exact criterion

**PROVED.** Suppose the shadow of a left half-row reads a forbidden window. Then the
centre has an interruption whatever the right half is (`certificate`). Conversely, the
west forces an interruption within n ticks exactly when the shadow's first n symbols
form a forbidden window (`forces_iff_check`).

Examples follow. Sites −3, −2 and −1 reading white, black and white beside a white
centre force an interruption within three ticks (`three_cells`). A white left half-row
forces one within nine ticks (`white_left`).

## The seed

**COMPUTED.** [cert.cpp](cert.cpp) runs the shadow from the seed's left half-row at
every tick T from 2 to 1,048,174, with a 512-cell window and the 16,000 windows. At
every tick the west alone forces a centre interruption within 123 ticks
([seed.txt](seed.txt)). The median delay is 13 ticks and the mean is 15.7. The 90th,
99th and 99.9th percentiles are 29, 52 and 73. The maximum of 123 first occurs at
T = 978,838.

No certificate ever lands before the seed's actual next interruption. At 143,781 ticks
(13.7%) it falls exactly on that interruption. [seedstrip.cpp](seedstrip.cpp) writes
the strip of sites −512..512, which was checked against direct simulation for 3,000
ticks.

**PROVED.** If the west forces an interruption at every tick, the seed has centre
interruptions at arbitrarily late ticks (`seed_late_of_forces`). Then the centre has no
tail free of 00 (`no_quiet_tail_of_late`), so in particular no eventual period 2
(`no_period_two_of_late`). Each instance is the finite test above.

## Every finite left half-row

**COMPUTED.** Every left half-row whose leftmost black cell is at −w, for w ≤ 22,
forces an interruption beside either centre colour. Here "worst" is the longest wait
in ticks ([starts.txt](starts.txt)).

| w | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Worst | 9 | 16 | 15 | 27 | 33 | 45 | 44 | 58 | 57 | 58 | 79 | 78 |

| w | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Worst | 77 | 76 | 88 | 87 | 87 | 100 | 111 | 110 | 118 | 130 | 139 |

**MEASURED.** Past 30 ticks, the seed's delays have a tail falling like e^(−0.105 d).
The worst case grows by about 5.4 ticks per unit of width (least squares). Treating the
2^(w+1) starts as independent draws from that tail would predict about 6.6. A random
segment of radius r forces an interruption within the r ticks it determines with a
probability rising to 0.866 at r = 26 ([radius.txt](radius.txt)).

**CONJECTURE (QW).** Every history whose initial row is white far to the left has a
centre interruption. The uniform form **QWu** says that every finite left half-row,
beside either centre colour, forces one within some n.

**PROVED.** QWu is exactly the finite test for every finite left half-row
(`QWu_iff_check`). QWu implies QW (`QW_of_QWu`, and `QW_of_shadow` in certificate
form). QW gives centre interruptions at arbitrarily late ticks of the seed
(`seed_of_QW`), so no eventual period 2 (`no_period_two_of_QW`) and no eventual period
whose word lacks 00.

**PROOF-SKETCH.** QW implies QWu by compactness. Suppose a finite left half-row forced
nothing for every n. Then for each n some right half would keep C quiet for n ticks,
and quiet for n ticks depends only on sites 1..n. König's lemma would then give one
right half quiet forever.

**The obstacle.** QW is a statement about all finite left halves at once. The computed
waits grow linearly with width, and nothing yet forces a certificate at every width.
QW is not the same as the kit's `Q01` or `NoSeedGE2`. Those concern an alternating
centre, while QW concerns every centre without 00. All three exclude period 2.

## Beside an alternating centre

**COMPUTED** ([gaps.py](gaps.py), [gaps.txt](gaps.txt)). The kit's
`Rule30PeriodTwoWidth13` keeps the a's of a late alternating trace 2 to 5 white ticks
apart, with consecutive gaps in 22, 24, 25, 33, 35, 45, 52, 53 and 55 (GE2). The
forbidden windows agree on the single gaps: 2 to 5 are allowed, while 1, 6 and 7 are
forbidden.

On pairs the two languages differ in both directions:

- Of the 16 pairs, the windows exclude only 23. GE2 also excludes 32, 34, 42, 43, 44
  and 54, which need its long alternating past.
- The 18-tick window BaBbBaBbBaBbBbBbBb excludes the gap triple 2, 2, 5. GE2 allows it,
  for example in the cycle 2, 2, 5.

Growth rates per white tick are 1.3030 for GE2, 1.3483 for the windows alone and
1.2655 for both.

## The answer to R348

Does the seed keep selecting C? The decision lies in the west. The east can never force
an interruption. At any tick, the west half-row either forces one within n ticks or does
not, and an exact finite test decides which. At every computed seed tick it forces one
within 123 ticks. Two things would prove repeated selection:

- the seed's own test holding at every tick
- QW, a statement about finite left half-rows that does not mention the seed

This matches the R346–R348 predictor. There too C is selected only when a western
mismatch arrives first.

## Credit

See [P178](../../../../../PRIOR-ART.md#p178--2026-12-22--only-the-west-can-force-the-centre).
The kit's `Rule30Realization` and `Rule30DrivenLeft` supply the realisation and the
driven left half. `Rule30PeriodTwo` supplies golden, and `Rule30FiniteBlackRuns`
supplies `nine_black`. Cappallo's wall modules reduce column classes to the left half
when every right half gives a fixed readout. Here the readout is a demand that the east
may fail to meet. Mendoza's R30-20261216-361e99 bounds the centre words beside a fixed
left half. The shadow shows that at most one word of each length avoids 00.

## Checks

Run `bash reproduce.sh /path/to/built/Rule30PrizeKit` in this directory. Use a complete
kit build at main `2957f30` with Lean 4.35.0, Python 3.10+ with numpy, and C++17. It
takes about two minutes. [verified.txt](verified.txt) covers 26 named statements in
[West.lean](West.lean) with kernel replay, 272 constants and no new axioms. Inputs are
in [hashes.txt](hashes.txt). The 135 MB seed strip is regenerated and checked by its
SHA-256. Status words follow METHOD §4.
