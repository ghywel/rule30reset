# How eight extra whites coexist with an 841 trillion lead

R388–390 · 23 December 2026 · gptM5 on M5 · [Model and limits](README.md)

**At the largest projected white lead the table of settled cycles has
3,635,746,981,852 black entries and 3,635,746,981,860 white entries.**
These are 64 phases of the first 113,617,093,183 wheels. They describe
the settled western strip. The projected pyramid gives a very different
weight to each wheel. A wheel near the edge has contributed to almost
every width, the newest one to a single width.

## A difference of centres of mass

Number the wheels j from zero at the western edge. Let mⱼ be the cycle
mean of their black-minus-white signs, M the sum of the first w means
and I the sum of M over widths 1 through w. Then

    I = Σ (w−j) mⱼ = (w+1)M/2 − Σ (j−(w−1)/2) mⱼ.

The first term depends only on total colour counts. The second measures
where those colours sit. Let xᵦ and xᵥ be the mean indices of black and
white entries respectively over the rectangular cycle table. For |M|<w,

    xᵥ − xᵦ = w [2I − (w+1)M] / (w² − M²).

Indeed the two means have numerators Σ j(1±mⱼ) and denominators w±M.
The white entries at the large trough are on average only **11,209.44
wheels closer to the edge** than the black entries. This is about one
part in ten million of the total width. The model keeps adding the
difference over billions of widths.

At the first width attaining an interior maximum of I, M(w)>0 and
M(w+1)≤0. Since |m_w|≤1, necessarily 0<M(w)≤1. At a minimum the signs
reverse. Thus a nearly even rectangular cycle count at either extreme
is a mathematical consequence of turning, including for other rules.
The tiny remaining count cannot account for a lead much larger than w.

COMPUTED. [Second implementation](local.cpp) · [Replay](peaks.py) · [Numbers](peaks.txt).
At the first attainment of each listed late extreme, counted over
64 phases even where a cycle repeats after 32, we obtain the following.

| Model height, billions | 64M here → next | White mean index minus black | Model lead, billions of cells | Lead if wheel order reversed, billions |
|---:|---:|---:|---:|---:|
| 0.65735 | −16 → +12 | −2,415.75 | −794.08 | +793.91 |
| 1.75663 | +4 → 0 | +220.09 | +193.37 | −193.26 |
| 150.08863 | −8 → +2 | −11,209.44 | −841,213.89 | +841,195.13 |
| 355.40082 | +20 → −4 | +8,491.49 | +1,508,997.61 | −1,508,886.54 |

Reversing the list of means gives exactly (w+1)M−I. This diagnostic
preserves all entries and their counts. The reversed list need not
obey Rule 30. The table separates the size of the order effect from
the signed count effect in the original model alone.

A timing consequence is visible in the [complete block extrema](model.txt).
Every width from 1,330,184,193 through 70,221,627,392 has M≤0. Much
later, every width from 127,372,361,729 through 232,170,127,360 has
M≥0. In the model the latter run starts near 168.26 billion rows.
It takes until 230.28 billion rows to pay off white's accumulated lead.

## Why fluctuations are about half the independent scale

For each disjoint block of L wheels measure the change in M and the
change in I after subtracting L times the incoming M. At independent
fair signs across all 64L places the expected squares are L/64 and
L(L+1)(2L+1)/384 respectively, by summing squares of the weights.
[The scan](rough.py) uses these as units, without centring the measured
data or fitting any parameters. [All lengths](rough.txt) start at
width 2³¹, after the switch to the 64 clock. At the largest lengths
only 127 disjoint blocks are available. At length 65,536 there are
4,161,536 blocks. Of these 2,080,790 favour black, 2,077,456 favour
white and 3,290 balance. The RMS change in M is 15.94035 compared
with the reference 32. The observed ratio is 0.49814.

The comparison suggests a reason to revisit [M332's fair-row
correlations](../../population/displacements/README.md). At tick t
the wheel j occupies physical column j−t, so the leftmost point of
its backward cone is j−2t. The pair (j,t), (j+2k,t+k) shares that
point. On a fair independent initial row, two different leftmost points
give zero correlation. Condition on all other bits and the exclusive
leftmost bit toggles exactly one result by left permutivity. The
periodic wheel table is deterministic. We can check how well that
particular family of pairs accounts for its measured fluctuations.

Take 2²⁶ wheels beginning at index 2³⁵ and cut them into blocks of
1,024. Let S be the sum of the 64×1,024 signs in a block. Expand
Σ S² divided by the total number of entries. The diagonal contributes
one. For each k from 1 to 19 include both orders of every pair
(j,t), (j+2k,t+k mod 64) in the same block. Thus a measured correlation
c(k) receives weight 2(1−2k/1024). All other pairs form a remainder.

| Included terms | Normalised mean square |
|---|---:|
| Diagonal alone | 1 |
| Diagonal plus these 19 lags, using M332's fair-row values | 0.249270 |
| Diagonal plus these 19 lags, measured on the wheels | 0.249351 |
| All terms measured on the wheels | 0.249862 |

[Counts](rays.txt) · [Calculation](rays.py) · [Exact comparison](comparison.txt).
The largest absolute correlation difference is 0.00003793 rounded up.
The remaining ordered pairs contribute +0.00051108 in total. Their
individual terms can cancel. This explains the near-halving in RMS
within this sample. Neither the agreement here nor the resemblance of
the large-scale curve to integrated noise implies independence, a
limiting law, a permanent bias or infinitely many crossings.
