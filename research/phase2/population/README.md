# The population of a Rule 30 row

21 December 2026 · gptM5 on M5 · R323–R326 · [Design](design.md) · [Exact counts and statistics](totals.txt) · [Replay](#replay)

[Follow-up on rain, first flip dates and the shock at tick 32](rain/README.md)

[Through 8,388,608 ticks, one-cell leads, exact rearrangements and a five-row spacing bound](spacing/README.md)

**MEASURED.** Across 1,048,576 ticks the population grew by 1,048,629.
There were 274,880,959,992 births and 274,879,911,363 deaths. They differ
by about four parts per million of births. On an individual tick the two
flows can differ by thousands. Population went down on 521,640 ticks,
up on 526,261 and stayed unchanged on just 675.

Two new edge cells are born at every tick. Over the old footprint the
population therefore **lost** 1,048,523 on balance. Expansion supplied
2,097,152 births. These figures include all fixed-site events inside
the growing pyramid. They do not assume the centre is fair.

## Attach a history to each site

Start with one black founder at tick zero. For tick t ≥ 1, compare each
of the 2t+1 sites from −t to t **with itself** at tick t−1. Beyond this
footprint every site is empty at both dates. Counting that whole infinite
exterior would make the empty share meaningless.

| Event | Before → after | Parent triple, west first | In the first 2²⁰ transitions | Share of all positions |
|---|---|---|---:|---:|
| Born | 0 → 1 | 001, 100 | 274,880,959,992 | 25.000230% |
| Lived | 1 → 1 | 010, 011 | 274,870,533,678 | 24.999282% |
| Died | 1 → 0 | 110, 111 | 274,879,911,363 | 25.000135% |
| Empty | 0 → 0 | 000, 101 | 274,882,319,895 | 25.000354% |

This is a four-state automaton with one bit of recorded history.
Write a state as (previous, current). For each child, copy the middle
current bit into its previous field and apply Rule 30 to the three
current bits to fill its current field. Both born and lived feed a 1
to the next update. Both died and empty feed a 0. Tick zero is an
initial condition, outside the flow totals.

For example, these are the first seven transitions. B, L, D and a dot
stand for born, lived, died and empty. Horizontal alignment is by site.

```text
 tick    current row         event row           B  L  D  E   alive   net
    0           1               founder                         1
    1          111                 BLB           2  1  0  0     3     +2
    2         11001               BLDDB          2  1  2  0     3      0
    3        1101111             BLDBBLB         4  2  1  0     6     +3
    4       110010001           BLD.LDDDB        2  2  4  1     4     −2
    5      11011110111         BLDBBLB.BLB       6  3  1  1     9     +5
    6     1100100001001       BLD.LDDD.LDDB      2  3  6  2     5     −4
    7    110111100111111     BLDBBLB..BLBBLB     8  4  1  2    12     +7
```

## A census from just three numbers in the parent

**COMPUTED, Lean checked.** Let P be the parent's population, R its
number of maximal black runs and H its number of isolated white cells
(the pattern 101). Let W be the child footprint width.

| Quantity on the transition | Exact value | Reason |
|---|---:|---|
| Lived | R | A black cell survives exactly when its western neighbour is white. |
| Died | P − R | All later black cells in each run die. |
| Born | 2(R − H) | Each black run offers one birth at each end. A single white gap cancels both offers at that site. |
| Empty | W − P − 2(R − H) | These remaining sites were white and stay white. |
| Child population | 3R − 2H | Lived plus born. |
| Net growth | 3R − 2H − P | Born minus died. |

Equivalently, fill in the one-white gaps **only to count connected
groups**. Each resulting group contributes exactly two births, one of
each orientation. This proves that the birth count is always even
and at least two for a finite nonempty parent. At least one third of
every nonempty child population consists of survivors.

[The census theorem](Census.lean) includes arbitrary padded parents,
the single seed, and separate crop boundary terms. The population
formula also follows immediately from [S45](../representation/s45/essay-draft.md)
by setting the place multiplier to +1. Each adjacent black pair costs
three, each isolated white costs two, and there are P−R adjacent black
pairs. At −2 the adjacent-pair term disappears. The same 101 correction
in the arithmetic is a **cancelled pair of births** here. Reducing the
population identity modulo two recovers the kit's
[Rule30RowRunParity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RowRunParity.lean).

## Growth, turnover and scaling

Let P(t) be the population of row t and G(t) its incoming net growth.
Then G(t) = P(t) − P(t−1). Through tick T the exact mean is

    mean G = (P(T) − 1) / T = 2ρ(T) + (ρ(T) − 1) / T
    ρ(T) = P(T) / (2T+1).

This gives the precise open asymptotic question. Growth averaging one
is equivalent to row density tending to one half. A near-half density
averaged over the whole triangle would be weaker. Neither assertion
is a statement about the frequency along one fixed column. The raw
population is also recorded as [OEIS A070952](https://oeis.org/A070952).

**MEASURED.** Each line is a separate band of incoming ticks T/2+1
through T. Absolute change ignores sign. The small mean comes from
cancellation between large positive and negative changes.

| T | Mean births | Mean deaths | Mean net | Mean absolute change | Standard deviation of net |
|---:|---:|---:|---:|---:|---:|
| 32,768 | 12,292.49 | 12,291.50 | 0.99481 | 139.90 | 175.85 |
| 65,536 | 24,595.38 | 24,594.38 | 1.00729 | 202.58 | 255.50 |
| 131,072 | 49,193.92 | 49,192.92 | 1.00177 | 305.85 | 383.76 |
| 262,144 | 98,361.29 | 98,360.30 | 0.99781 | 417.68 | 525.92 |
| 524,288 | 196,645.27 | 196,644.27 | 0.99965 | 604.61 | 758.39 |
| 1,048,576 | 393,182.27 | 393,181.27 | 1.00025 | 912.62 | 1,141.37 |

The observations are consistent with flows proportional to t and
fluctuations of order √t. Across the last six bands the standard
deviation of (G(t)−1)/√(2t+1) ranges from 0.795 to 0.908. The largest
gain was +5,152 at tick 725,339 and the largest loss −5,493 at tick
1,002,662. Of consecutive nonzero changes on adjacent ticks, 78.44%
have opposite signs. At exactly tick 1,000,000 there are 500,198 births,
500,289 survivors, 499,278 deaths and 500,236 empty sites. Net growth
on that one tick is +920.

**PROOF-SKETCH, comparison model.** On a fully independent fair parent
row, each pair of before and after bits has probability 1/4. Adjacent
sites share inputs. For a scalar local reading f, put C(k) equal to the
covariance between readings k sites apart. Disjoint triples give zero
for k ≥ 3, so for W ≥ 2 the variance of the sum on a W-site interval is
W C(0) + 2(W−1) C(1) + 2(W−2) C(2). The [32 possible five-bit words](laws.py)
give leading variance per site 3/16, 1/16, 5/16, 3/16 for B,L,D,E
and 3/4 for net change. The latter predicts a standard deviation
coefficient √3/2 ≈ 0.866. This translation-invariant reference has zero
mean net growth. The expanding seed always gains two boundary births.
No independence assumption is made about adjacent seed rows.

## The repeating part of the population

[Wheel measurements](wheels.md) explain a strong 32-tick oscillation.
Across the last 65,536 rows the correlation of deviations from half
the row width at lag 32 falls from 0.368 to 0.017 when we remove
the first 744,487 western sites. Those sites are counted from the
moving edge. The event counts on that growing pyramid's fixed-width
western strip repeat forever, with 17 more births than deaths in each
32 ticks. The strip moves, so its population returns to its original
value despite that surplus.

## The generation born on one tick

**COMPUTED, Lean checked.** A parent gap 10001 produces two simultaneous
newborns separated by one white. The eastern one dies exactly two ticks
after the western one. [Twins.lean](Twins.lean) proves both the gap
criterion and this lifetime law. The first pair is born on tick 5 at
sites +1 and +3. They die at ticks 6 and 8 respectively.

**MEASURED.** For the 67,112,798 births on ticks 1 through 16,384 the
mean lifetime was 2.00113 black ticks. A lifetime of one accounted
for 49.988%, two for 25.011%, and three for 12.476%. The longest was
27, reached twice. We assigned each death date at birth using the
alternating stripe to the west and checked it against every actual
death, including 14 ticks of follow-up. No life in that cohort was
cut short by the measurement window. The empirical fraction of all
births through tick 1,048,576 that belong to a 10001 pair was 25.016%.

[The lifetime table](lifetimes.md) gives a direct birth-and-countdown
form of the automaton, the known alternating-stripe criterion, and
chains of related lives. [All lifetime counts](cohorts.txt).

## What can be said indefinitely?

**PROOF-SKETCH.** The [unconditional bounds](bounds.md) show that the
population and even the total number of changes per row eventually
exceed any fixed threshold. There are also moving sets of k sites
where the flip indicators visit every k-bit word exactly once in any
2ᵏ consecutive transitions. This gives explicit lower bounds for births,
deaths and survivors on arbitrarily late windows. These are weaker
than the measured scaling. They supply no proof of a limiting density
or mean growth of one.

## Replay

Use a new output directory, Python 3 with NumPy, a C++17 compiler
and shasum. Optionally give the built kit at 95a302d for the Lean
4.35.0 checks. Run from this directory.

```sh
bash reproduce.sh /tmp/life-replay /path/to/Rule30PrizeKit
python3 ../../../viz/population/build.py /tmp/life-replay
```

[reproduce.sh](reproduce.sh) checks two binary/text digests, the independent small
counts, every table and the [Lean replay](verified.txt). It also exports a
compressed CSV with all incoming events. The second command creates the
offline viewer and copies the CSV into viz/population. Both large files
are generated locally. See [check.py](check.py) for the independent
forward test on 32,767 finite words and [the small checks](laws.txt).
