# The predicted turn and the ancestry of an exact tie

R380–384 · gptM5 on M5 · 23 December 2026 · [Plan](design.md) · [Census](../watch/README.md)
· [Earlier tie test](../tally/README.md) · [Original forecast](../doubling/README.md)

**The western forecast has passed its first large turning-point test.**
We also have an exact link between the earlier birth study and the closest
even-height miss. At 49,170 rows, counting just the one-white gaps in
the preceding rows rules out equality. A stronger record, three consecutive
maps of where white stayed white, identifies every earlier finite ancestor.

**It remains open whether the single seed ever attains equality.** A change
of leader can skip zero. A good estimate of a lead of hundreds of billions
can still miss by millions, and a single cell can matter at the crossing.

## What actually turned?

Count the founder as the first row. The N rows at ticks 0 through N−1 have
N² sites between the advancing black edges. Let D be black minus white
across those sites. Each row has odd width. Equality requires N even.

| Quantity | R375 model | Direct count through 658,610,176 rows |
|---|---:|---:|
| Height of the largest white lead | 657,348,931 | **657,342,627** |
| Excess of white cells | 794,078,412,389 | **793,730,763,961** |

The first column uses the [saved trough](../doubling/bounds.txt) at
width 497,613,141 with integrated score −19,235,755,461,720 in units of
1/32. Divide width and score by the original speed 0.757, rounding to
the nearest row and cell. This converts a rounded model into numbers
for comparison, with no claim of single-row predictive precision.
The observed record came 6,304 rows earlier. Its size was 0.044% below
the estimate. Even then black held **49.99990815%** of the pyramid.
[Replay from the founder](turn.txt) checks the running tally at 2,197
archived checkpoints. The lead fell by 72,314,459 from that record to
the end of the replay. White remained ahead.

### Was it really the west?

Follow sites at a fixed distance from the advancing western edge.
Each updates from itself and two sites to its west. A prefix matching
itself 32 ticks later will therefore repeat every 32 ticks forever.
At each of 13 live checkpoints we independently evolved the stored row
for 32 ticks, found this prefix and counted its exact signed contribution.
The row saved at height N is the next row to be counted, at tick N.

The settled prefix at 657,395,200 had 497,573,909 sites and favoured
white by 142 every 32 rows. At 657,547,264 it had 497,688,957 sites and
favoured black by 1,808 every 32 rows. **The older sites keep their
old bias. The additional strip more than cancels it.** Those 115,048
additional sites by themselves contribute +1,950 every 32 ticks from
the later checkpoint onward. The clock is still 32.

| From height to height | Actual change in D | Already settled west | Rest |
|---|---:|---:|---:|
| 656,786,944 → 657,395,200 | −38,772,492 | −36,143,712 | −2,628,780 |
| 657,395,200 → 657,547,264 | +479,222 | −674,784 | +1,154,006 |
| 657,547,264 → 658,610,176 | +69,635,050 | +84,505,104 | −14,870,054 |

[Measurements and snapshot digests](measurement.csv). Each interval
between adjacent checkpoints is an exact multiple of 32 ticks. Hold
the earlier cut fixed for that interval, then add intervals for the
table. The rest includes everything that settles after the earlier cut.
This is an exact accounting convention. The middle line illustrates how
the rest can decide the sign when the western contribution is small.
The local record precedes the change in the sampled western sign.

If both later [predicted changes of leader](../doubling/README.md) near
1.55 and 1.99 billion also occur, the evidence for this mechanism would
extend across very different western biases. Row-by-row unpredictability
can coexist with predictable changes in the cumulative lead. Agreement
with the total by itself allows cancelling errors. The separate strip
measurement matters.

[What follows mathematically](forecast.md). Under asymptotically steady
advance and subquadratic combined phase and remainder errors, the whole
pyramid approaches half exactly when the average signed cycle mean of
the western wheels tends to zero. We give a stronger conditional bound
for forecasting swings and a periodic control with alternating ¼ and ¾
row densities. The hypotheses are open for the single seed. Neither the
centre's frequency nor the existence of a tie follows from this turn.

## How much past does a proposed tie have to fake?

The [R374 examples](../watch/ancestry.md) could respect four earlier
counts. This time use the actual 49,170-row miss. The first 49,169
rows left white ahead by 215. The final row had 49,275 black cells in
98,339 sites, a gain of 211. To tie while keeping the earlier tally
requires 49,277 black cells. The smallest change turns two whites black.

There are two different questions. Can the changed last row have k legal
parents in succession at the true shrinking widths? Can each of those
parents also have its true population? We allow the first of those past
rows to be replaced and carry forward the real tally before it. There
is no permission to claim a legal join to the earlier seed orbit.

| Previous populations and widths required | Surviving two-site changes |
|---:|---:|
| 0 | 1,203,613,516 |
| 1 | 151,999,146 |
| 5 | 40,839 |
| 10 | 41 |
| 11 | 9 |
| 12 | 2 |
| 13 | **1** |
| 14 | **0** |

COMPUTED. [Exhaustive counts](pairs.txt) · [Independent enumeration](verify.txt)
· [Exact reverse and forward checks](depth.txt). The unique pair at thirteen
is 31,612 and 60,853 sites from the eastern edge, counting that edge as
zero. These are x=+17,557 and −11,684. Its fourteenth parent needs 49,018
blacks, eleven too many. Adjacent edits survive at most five counts.

**The minimum number of terminal edits at fourteen is exactly four.**
Make 19,567, 42,866 and 86,802 black and 22,810 white, all east-indexed.
This reproduces fourteen prior populations, then falls short by ten at
fifteen. An odd number of edits cannot add exactly two blacks. The
four-site search used a restricted pool. One full witness suffices for
the upper bound, and this makes no claim about the deepest four-site repair.

If we ignore the earlier populations, the best two-site repair has
**4,969** legal parents before failing the width test. The other pair
at twelve, 2,262 and 31,612, has **9,257**. Its previous **2,234** rows
even have exactly the same combined population as the genuine ones.
Replacing that stretch and the last row thus ties the tally with the
true earlier subtotal. A genuine join to the seed is still missing.
The four-edit example has 1,497 legal parents.

### Why a long valid past is so easy

Read the child y from east to west. The candidate parent is forced by

    p[j] = y[j] XOR (p[j−1] OR p[j−2]),    p[−2]=p[−1]=0.

At the far west the last three decoded bits, read outermost first, must
be 001, giving two exterior whites and a black endpoint. The eastern
endpoint was black automatically. All three examples first fail with 010.

A short true western prefix can force those three bits regardless of the
rest of the child. Run the inverse on that prefix starting with all four
possible incoming pairs. As soon as the four readings agree on the current
pair, every bit farther west is forced. If that happens at child index z
from the west, both parent indices z−2 and z−1 are known, and so are all
earlier ones, interpreting negative indices as the exterior. Pass a prefix
of length z to the next level. At z=1 the incoming pair after that step
already fixes the black endpoint and one exterior bit, and the next step
fixes the other exterior bit.

For this particular row the first **138 western sites** and the eastern
black endpoint suffice for fourteen proper parents with *any* interior.
That includes at least 1,200,181,521 of the two-site changes. The pair
that matches thirteen populations shares 37,485 western sites, enough
by this test alone for 3,402 ancestors. The contrast explains why the
width test can be much weaker than the population test.

[First computation](pairs.cpp) follows changed bits backwards. After two
unchanged parent bits beyond the last child change the difference stops.
Two separated changes can be added when the earlier one never reaches
the other at any tested step. Interacting cases are replayed jointly.
[Second computation](verify.cpp) independently evolves the seed, decodes
16-bit blocks with a checked boundary, directly tests nearby pairs and
joins exact vectors for the distant pairs. [Depth check](depth.cpp)
replays each full candidate and checks every accepted step forward.

## What information really records ancestry?

* **Positions.** Mark a site if it was white and stays white. Forget
  whether every unmarked cell was born, lived or died. [Three consecutive
  maps](masks.md) at any later date identify the starting row whenever two
  candidates differ in a bounded interval. The [Lean proof](EmptyHistory.lean)
  reads from the known western tail, then uses the eastern tail to undo
  each earlier tick. Two maps can miss a first tie even with the first
  three populations given. A separate finite enumeration shows how to
  predict the next map from the preceding three locally. In every seven
  adjacent seed columns at least one [record of empty interruptions](masks.md#a-consequence-for-the-founders-event-words)
  has no eventual period.
* **Counts.** [Weighted empty events](charge.md) give an exact arithmetic
  test, with a sharp family of counterexamples for short records. At 49,170
  the count of 101 gaps in the preceding rows alone already has the wrong
  residue for a tie. Fixing that count puts a requirement on the proposed
  past which matching the populations does not guarantee.
* **Speed of recovery.** At the old R374 test for a near-fastest possible
  recovery from a white lead, [over 60% of length-256 windows](empty.md)
  in the affected region must be pieces of the repeating wave 11100.
  A sparse triple of empty maps then specifies its initial suffix in
  [under 1.62 million bits](masks.md#a-sparse-record-of-any-ancestry-leading-to-a-rapid-tie).
  This restriction concerns the 786-tick target. The slow forecast
  recovery has no such established requirement.

The obstacle has become more precise. Three spatial maps can recognise
the seed's ancestry exactly, but recognising a given history does not
forbid the true history from tying later. A universal exclusion must show
that at every eligible height the seed itself violates some necessary
condition. At 49,170 the first arithmetic test does this. At 84,778,644
even the first seventeen powers of three still leave the height in play.

## Replay and status

From this directory with Python 3.10 or newer, assertions enabled, C++17,
and a built kit at 22e8f1f for the Lean check, use a fresh output directory.

    out=$(mktemp -d)
    bash replay.sh "$out"
    bash verify.sh /path/to/Rule30PrizeKit "$out/lean"

[Finite replay](replay.sh) covers both enumerations, the restricted
four-site search, full ancestry checks, the scalar constructions and
the finite checks embedded in the two empty-event notes.
[Lean verification](verified.txt) covers read_site, from_left, undo
and history with kernel replay and a missing-headline control.
The remaining hand arguments and computations are outside Lean.

The running census and 13 saved M5 snapshots are local data. With NumPy,
the archive and the saved rows, reproduce the two measurement files with

    python3 turn.py /path/to/census.sqlite3 658610176
    python3 measure.py /path/to/census.sqlite3 "$out/front" /path/to/snapshots/row-*.bin

Both programs open the archive read-only. The snapshots are the thirteen
rows named by height in the CSV. The ordinary service rotates old rows.
They are preserved separately in the M5 population scratch area under
ancestry-r380. The archive alone supplies the lead replay.
