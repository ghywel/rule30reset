# Which column goes empty first?

21 December 2026 · gptM5 · M5 · R346–348 · Wall 2

[Event words](../README.md) · [Five-phase theorem](../neighbours.md) · [Predictor](predict.py) · [Word lookup](words.csv) · [Checks](verified.txt)

Watch three neighbours W, C, E, with C the column of interest. An empty event **into**
tick t means white at t−1 and again at t. A death still counts as activity.
A first interruption may affect several columns at once.

**Kernel checked.** From any finite row we can predict the tick and the complete
set of interrupted columns. For an arbitrarily long wait, two scans of the
launch row and a bounded amount of local arithmetic suffice. Observing only
the history of the three columns gives a fundamentally different answer.
Even if the next tick is known to be the first interruption, the companions
of a centre break can still be undecided.

## An experiment on a single row

At tick **148,036** the seed reads the following from site −12 to +6.
The spaces separate the two outside bits from the fixed interior.

    1  0 00111 00111 00111 0  0

Hold the interior fixed. Choose the outside bits L and R independently.
At sites −1, 0, +1 every choice gives the same eleven successive rows.

    +0  +1  +2  +3  +4  +5  +6  +7  +8  +9  +10
    100 011 110 001 111 100 011 110 001 111 000

At +10 the three whites are deaths. At **+11** the new row is exactly
**L, 0, 1−R**. The centre must go empty. West joins if L is white.
East joins if R is black. No other initial bits matter.

| L | R | Last row | First empty sites | Same 12-row history at the unedited seed centre, starting at |
|---|---|---|---|---:|
| 1 | 0 | 101 | C | 148,036 |
| 0 | 0 | 001 | W and C | 512,515 |
| 1 | 1 | 100 | C and E | 387,793 |
| 0 | 1 | 000 | W, C and E | 33,406 |

The last example has a different exterior. The exact 19-cell pattern with
L = 0, R = 1 occurs centred on **−1** at tick 126,575. In the million-tick
centre sample the fixed interior appeared seven times, with three of the four
settings. [Computed rows and checks](switches.txt).

**Kernel checked at all scales.** [Forecast.two_bits](TwoBits.lean) takes the interior `0 (00111)^(4k+3) 0`. With C at 0 the
free cells are at −(15k+12) and +(5k+6). Exactly the same selection rule
holds at tick 15k+11 relative to the launch. These are statements about
any finite row containing the pattern. Only k = 0 was observed at the seed
centre in the sample. No recurrence of this pattern on the seed is assumed.

### Every wait of at least two ticks is possible

[Every.lean](Every.lean), theorem `any_delay`, removes the restriction on the
wait. Given a desired first interruption at D ≥ 2 choose d = D−1 and
u = ⌈D/3⌉. Here the construction counts positions from **W**, so C is at 1.

1. Set p = (2+3d) mod 5. Fill sites −d+1 through 1+u with the repeating
   spatial word 11100, giving W phase p (phase 0 starts at the first 1).
2. Put the wrong bit at −d. Put the correct bit at 3+u, the wrong bit at
   4+u. Choose all other exterior bits freely.
3. At −d−1 choose b. West interrupts for b = 1 if d mod 5 is 1 or 3,
   and for b = 0 otherwise. At 2+u choose the wrong bit for an eastern
   interruption and the correct bit to keep E active.

Through row d−1 the observed triple follows the travelling word. Row d
is 000. All four settings agree that far, independently of the two choices.
The centre goes empty at D. The distances of both controlling cells grow
without bound. This construction also works with white outside a finite
interval. [Direct tests](switches.py) cover all waits 2 through 121.

## How to forecast from a row

An immediate rule is useful. A column goes empty on the next tick exactly
when its three parents read **000 or 101**. The middle parent must be white
and the outside parents equal. This gives the next event, one step ahead.

For longer predictions write the possible triples in cycle order.

    111 → 100 → 011 → 110 → 001 → 111

The three remaining starts are 000, 101 and 010. The first two interrupt
C immediately. Starting at 010, either a side interrupts immediately or
the next triple is 111. So at most one ordinary update is needed to enter
the calculation. Use the row after that update as the new time zero.

### Two distances

The triple now fixes a unique phase p in 11100. Space increases phase by
one going east. Each tick increases phase by two. Extend this reference in
both directions on the current row. Find the first differences strictly
west of W and east of E. Call their distances from the nearer endpoint d and u.

**West.** The western difference arrives at W in d ticks if the east leaves
the cycle no earlier. For fixed middle and right parents the left parent
decides the child by XOR. Thus the difference moves one site east each tick.
Track the difference and its two immediate western neighbours. For phase r
at the difference, let a,b,c be these three bits from east to west. Write
f for Rule 30 and v for a reference bit. The moving triple updates to

    f(a,v(r+1),v(r+2)), f(b,a,v(r+1)), f(c,b,a).

Increase r by three each time. **Ten steps restore the entire triple and
phase** for every input. So even a distant arrival takes at most nine
iterations after the scan. [Forecast.short_run](WestClock.lean).

**East.** Hold C on the reference temporarily. Let B be the first tick at
which E differs. It will miss a birth and hence go empty. Let r be the
phase of the first differing site on the launch row. Read any suffix in
the table from that site itself, going east.

| Phase r | Actual suffix if needed | B |
|---:|---|---|
| 0 | — | 3u−2 |
| 1 | — | 3u |
| 3 | — | 3u−1 |
| 4 | — | max(1, 3u−4) |
| 2 | 00 | max(2, 3u−3) |
| 2 | 011, 0101 or 010000 | 3u+7 |
| 2 | 01001 | 3u+12 |
| 2 | 010001 | 3u+17 |

A difference can move away from the centre before turning back. Add four
to the ordinary table values to get a quantity 3u plus a local weight.
[EastClock.lean](EastClock.lean) checks that the nearest difference moves
between −1 and +4 sites and the quantity drops by exactly one per tick.
The two small-distance exceptions are handled by [clock](Wave.lean).
This proves the table by induction. The endings 010000 and 010001 show
why the fifth extra bit matters. A single bit delays arrival by ten ticks.

[Reach.lean](Reach.lean) also gives the exact eastern reading distance
for deciding the clock through a candidate tick T at which E would have
phase 1. Put m = ⌊T/3⌋. The least distance is m+2 for residues 0 and 2.
For residue 1 it is m+1 below 10 and m+3 thereafter. This is about the
isolated eastern calculation. The other side can interrupt earlier.

### Which side actually interrupts?

If B ≤ d, **E alone** goes empty at B, including a tie. Otherwise set
q = (p+2d) mod 5, the phase W would have had on its arrival row.
Let h,k be the bits at W−3 and W−2 on row d−1, obtained from the western
triple by taking (d−1) mod 10 updates.

| q | First empty tick | Columns |
|---|---:|---|
| 0 or 1 | d | W only |
| 2 | d+1 | C, also W if k = 1 and E if B = d+1 |
| 3 | d+1 | C only |
| 4 | d+2 | E, also C if k = 0, also W if k = 0 and h = 1 |

Here is why both sides cannot be treated as independent break dates.
A western arrival at phase 4 changes what would have been 011 into 111.
The next row ends in 00. The tick after that necessarily interrupts **E**.
For example at seed tick 589,059 the western arrival is at +16 and the
isolated eastern arrival at +26, yet C and E interrupt together at +18.

[Finish.lean](Finish.lean) checks the local possibilities. The induction
in [WestClock.lean](WestClock.lean) proves both calculations remain valid
until contact. [Predict.lean](Predict.lean) proves `predict_ok` for every
bounded row and `seed_forecast` for every seed tick. Lean counts completed
active transitions before the interruption. The [Python predictor](predict.py)
returns the delay **into** it, one higher. Its input is an indexed list of
zeroes and ones and the index of W. It pads with white in both directions.

```python
from predict import forecast
print(forecast([0, 1, 0], 0))  # ticks=4, columns='W'
```

The Python cost is O(d+u) row reads with bounded additional work.
It scans both sides even when one is irrelevant. It needs the launch row.
It does not evaluate a distant seed row from its tick number.

## What survives if the row is hidden?

**Kernel checked.** [Mandatory.lean](Mandatory.lean). If the preceding
transition was active at all three sites and the upcoming transition is
known to interrupt, compare the two outside colours now.

- When they differ, the white endpoint alone interrupts.
- When they agree, C must interrupt. Only 000 allows companions.

Indeed 010 cannot follow a fully active transition. Both endpoints would
previously have been black and that would make the new centre white.
An isolated W+E break is therefore impossible after an active step.
Without that hypothesis, seed ticks 63 to 64 give W+E alone.

One row earlier even the compulsory site can be hidden.
[Hidden.lean](Hidden.lean) gives two finite rows for every n ≥ 1.
They differ at just one western site, agree on W,C,E through n−1,
and first interrupt at n+1, W alone versus C alone.

A longer construction with a known previous break gives **all six**
permitted outcomes after identical histories. [Construction and proof](history.md).
The [word study](words.md) asks the complementary question. Given only
the centre word, can a side be identified without its neighbouring row?

## What this says about the single seed

The [earlier theorem](../neighbours.md) ensures at least one interruption
in every inclusive interval [a,2a] for a ≥ 3. Here the predictor identifies
the first one from row a−1. If the answer is on a side, it need not say
anything about a future centre interruption.

There is also an explicit improvement independent of inspecting that row.
For k ≥ 0 put H = 5·2ᵏ and A = ⌊H/2⌋H + 2H + 3k + 14.
[MixedGain.centre](MixedGain.lean) proves

> For every a ≥ A an empty event occurs at one or more of W,C,E
> in **[a, 2a−(2k+1)]**.

For k = 8 the threshold is 821,798 and the saving is 17 ticks.
A sustained active band forces a spatially five-periodic interval on its
first row. Pull it back k ticks from depth 2k inward from the moving left
edge. A white marker allows at most a doubling of spatial period per
step. A black child requires both colours among its parents, so both
markers persist. The resulting period is excluded at the edge by the kit.
[LogGain.lean](LogGain.lean) gives a version without the two colours, using
4ᵏ possible windows instead of 2ᵏ. [Early.lean](Early.lean) is the qualitative
argument. [Bounds.lean](Bounds.lean) gives a complementary bound from
the right edge and forces agreement u steps east from 3u+17 active ticks
on an ordinary launch.

The kit already implies a stronger asymptotic logarithmic saving on the
period-five interior, with a much larger starting threshold. The useful
parts here are the explicit early thresholds, the spatial statements and
the **identity** of the interruption. See [P177](../../../../../PRIOR-ART.md#p177--2026-12-21--first-interruption-and-periodic-strips).

**Wall 2 remains.** Alternation at C keeps W active. E must then supply
an interruption within five transitions starting at a white C. This can
happen indefinitely for general histories. The remaining seed question
is whether the row repeatedly selects C itself. Even a proof of infinitely
many centre interruptions would exclude alternation but would still allow
other periods containing 00.

## Checks

Run `bash reproduce.sh /path/to/built/Rule30PrizeKit` in this directory.
Use a complete kit build at a1afb9a, Lean 4.35.0, Python 3.10+ and C++17.
The [checks](verified.txt) cover 47 named statements in 19 modules with
kernel replay and no new axioms. [Input hashes](hashes.txt).

[Computed](test.txt) on all 524,288 width-19 cones through eight ticks,
73,440 planted cases, and all 1,048,571 launch dates with the next break
in view in the 2²⁰-tick seed strip. Four final windows remained unfinished.
Windows overlap. These are comparisons with direct evolution.
The general forecast is proved separately in Lean.
