# Where the 32-tick component comes from

**MEASURED.** After counting entire rows, the convention here is to compare
a row with a row 32 ticks earlier using **distance from the left edge**.
Within each transition we still compare the same physical site.
These two alignments differ by one.

For the last 65,536 transitions in the study take a strip of width
744,487 starting at the western edge. Use exactly this width at every
date in the band. The first conditioned parent date is 983,040.
The strip spans 37.86655% of that parent row. It does not reach the
centre.

| Lag-32 correlations | Entire row | Remaining sites |
|---|---:|---:|
| Black population | 0.36827 | 0.01652 |
| Born | 0.37598 | 0.01558 |
| Lived | 0.33260 | 0.01230 |
| Died | 0.35755 | 0.01561 |
| Empty | 0.22000 | 0.01194 |
| Net growth | 0.39703 | 0.01738 |

For a region of width w, use (count − q w) / √w before taking the
ordinary Pearson correlation against the same quantity 32 ticks later.
q is 1/2 for population, 1/4 for the four events and zero for net
growth. Fit no gap or cut location to the correlation. The 32-tick
signal itself was noticed in the original sample, then the regional
analysis was [specified](design.md) and run on it. These numbers do
not imply independent sites in the remaining region.

## Why the western part must repeat

**PROOF-SKETCH.** Let a(t,j) denote site j−t on row t. Use white at
negative j. At a fixed western depth j the child bit is

    a(t+1,j) = a(t,j−2) XOR (a(t,j−1) OR a(t,j)).

A prefix updates by itself. If the first C entries agree between rows s
and s−p, those entries agree between s+h and s−p+h for all h ≥ 0.
For an incoming event at child depth j, the two bits at the same site
are a(t,j−1) and a(t+1,j), both determined by the prefix for j < C.
Thus the entire four-state prefix and all its census totals repeat from
the next transition, with period dividing p. This is the settled-prefix
test of I420 and the [centre split](../representation/centre-split/README.md)
applied to the four histories.

[The run](wheels.cpp) found the first discrepancy at depth C = 744,487
for s = 983,040 and p = 32. [The other cuts](cuts.txt) include p = 16
and p = 64. At p = 16 the first discrepancy is already at 87,867. The
lag-32 equality is exact and sufficient. The lag-64 comparison reaches
farther back into the transient, so the common prefix can be shorter.

Write Q(t) for the population of the first C moving sites. Their
incoming events compare against a white exterior site and the first
C−1 sites of the old row. Therefore the exact fixed-site surplus on
this moving strip is

    born − died = Q(t+1) − Q(t) + a(t,C−1).

Over one 32-tick cycle the population terms telescope. In the final
cycle table of [totals.txt](totals.txt), the end site was black on
17 parent dates. Consequently **every subsequent complete cycle on
these 744,487 western depths gains 17 by births minus deaths and
loses 17 through movement of the strip**. This does not give a growth
rate for the whole pyramid. Without the last term the accounting
would incorrectly force balance on the strip.

[totals.py](totals.py) computes the strip totals from the two counts
and the outgoing bit. It checks repetition of all four totals and the
flux identity. The same procedure is recorded at all endpoints
2¹³ through 2²⁰. Smaller prefixes were also checked by
[an independent implementation](check.py).
