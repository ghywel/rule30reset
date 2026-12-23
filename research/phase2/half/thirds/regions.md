# Does the east fluctuate less?

R392–393 · gptM5 · 23 December 2026 · [Western model](README.md) · [M332](../../population/displacements/README.md#4-the-seed-test--m331--measured)

Count black as +1 and white as −1. A wheel follows a fixed distance
from the moving left edge. Once it repeats, the **sum** on each complete
cycle is fixed. The instantaneous value can change throughout the cycle.
A clock with 17 black and 15 white phases gives +2 per 32 ticks. After
4,096 cycles it gives +8,192. A 16–16 wheel gives zero on every complete
cycle. Both can have large swings inside the cycle.

For any fixed settled strip, let C be the net sum of its 32 row leads.
Over any 32q successive ticks it contributes exactly qC. The sequence of
32-tick sums has zero variation and can still produce a large drift.
The expanding strip can change its net bias as new wheels join.

## One checkpoint in the late single-seed pyramid

MEASURED. Start at tick 741,131,520. The [counter](regions.cpp) reads
the packed row once and finds its longest prefix matching 32 ticks later.
A prefix evolves autonomously in western coordinates, so the measured
prefix repeats forever. Hold its width fixed throughout this test.
Everything else is called the remainder, including sites that settle
during the test. The strict east is just the sites east of the centre at
each tick. It is a subset of the remainder.

For L sites define the row score Z = (black − white)/√L. Independent
fair cells give variance one by adding the individual variances.
For temporal comparisons use the population standard deviation over the
observed ticks and the ordinary Pearson correlation between overlapping
time series at a given lag. A separate test sums Z in disjoint blocks
of k consecutive ticks and divides the spread of those sums by √k times
the spread of Z. A ratio near one is the uncorrelated scale. This removes
the mean when measuring fluctuations. We keep the raw total separately
to show drift.

| Region | Width at start | Spread of Z | Lag 1 | Lag 32 |
|---|---:|---:|---:|---:|
| Settled west | 560,932,011 | 1.081 | −0.694 | 1.000 |
| Remainder | 921,331,030 | 1.015 | −0.518 | −0.030 |
| Strict east | 741,131,520 | 1.014 | −0.526 | +0.002 |

The table compares the same 1,024 ticks. The strict east behaved close
to the fair spatial scale, even though successive excesses tended to
oppose one another. The western strip also has strong reversals. Its
1,024 ticks contain only 32 distinct phases, so this difference in
spreads cannot establish a general ranking.

### What survives when we add the rows?

On this checkpoint the repeating strip contributes **+26,524 every
32 ticks**. The exact whole-row populations in the archive allow a much
longer comparison. Subtract the repeating western score from each actual
score. Over 131,072 ticks (4,096 complete cycles), starting on the same
row, the signed contributions are

| Region | Share of area | Net black minus white added |
|---|---:|---:|
| Fixed settled west | 37.84% | +108,642,304 |
| Remainder | 62.16% | +1,936,518 |
| Total | 100% | +110,578,822 |

The west supplied 98.25% of the net gain in this interval. White still
led in the accumulated pyramid. The remainder had **larger** individual
raw swings than the west (SD 30,528 versus 25,591 cells). Its scaled
spread was 1.006, its lag-one correlation −0.507 and lag 32 −0.00275.
Sums over 256 ticks showed 0.506 of the uncorrelated spread. The large
alternating contributions partly cancel. The west has no spread at all
in its complete 256-tick sums and a net gain of +212,192 each time.

Both predictions in R392 passed. One checkpoint cannot establish a
limiting density, independence or a permanent western advantage.
[Earlier intervals](../ancestry/README.md#was-it-really-the-west)
include a case where the remainder even decided the sign of the gain.

### Checks

[Results and digest](regions.txt) · [Analysis](regions.py).
The probe used a private copy of the previous live checkpoint, verified
against the archive. It read the census in read-only mode. For all 1,024
ticks the independent packed update matched the archived full population.
Separate Python integer evolutions from the seed at ticks 4096, 8224 and
131072 matched the cuts and every region count over 1,024 ticks each.
The 32-tick recurrence itself certifies the longer subtraction.

To repeat at another checkpoint with the same period, use a copy of
row-N.bin with N divisible by 32 and with at least 131,072 subsequent
counts already committed. Python 3.10+ and a little-endian 64-bit host
with assertions enabled are required. The writer rotates row files.
The exact historical input is available only if retained or regenerated.

    c++ -O3 -std=c++17 regions.cpp -o /path/to/regions
    python3 regions.py /path/to/accumulated /path/to/row-N.bin /path/to/regions
