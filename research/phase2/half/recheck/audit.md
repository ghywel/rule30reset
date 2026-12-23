# Part II against the single-seed records

R398–399 · [Main research result](README.md) · [First review](../dual/README.md)

Source supplied by the owner, Gemini's *Coincidence in Recursively Generated
Integer Sequences — Part II*, SHA-256
`da4cc86296e7963654c92d48edd2f6ac37c850a10980687704ce75a2e6bc8c5e`.
The revision correctly withdraws the fixed-scale Brownian forecast.
Its estimate of fewer than 0.01 future hits has no established error
model behind it. The useful prediction to test is how the large
contributions cancel at actual changes of leader.

## The 69 changes of leader

Take the first N rows, founder included. Throughout this note a lead is
black minus white, opposite the white-positive convention in Part II.
Every 256 ticks freeze the certified western width recorded by
[R370](../tally/bands.cpp). These sites repeat with a period dividing 32.
Split the signed tally at each tick into this strip, the rest of the row
through the centre, and all sites strictly east of the centre. The middle
may contain newly settled positions. The fixed cut makes the split
reproducible without estimating the speed of settlement.

COMPUTED. We evolved the first 524,288 rows independently with a separate
counter for the strict east. Every total matched the archived populations.
We also checked that the western totals repeat every 32 ticks within
each block and that the three contributions sum to the full D(N).

| Heights of changes, inclusive | Changes | Settled west | Remaining west including centre | Strict east |
|---|---:|---:|---:|---:|
| 49,110–49,249 | 37 | −14,540 to −12,780 | −2,760 to −1,472 | +14,908 to +16,490 |
| 115,110–115,135 | 11 | −25,864 to −24,698 | −8,645 to −7,684 | +32,149 to +34,367 |
| 424,302–424,351 | 21 | −146,730 to −142,590 | −23,464 to −22,352 | +164,816 to +169,758 |

The extrema include the height immediately before each cluster and every
height in between. **None of the three cumulative contributions changes
sign within any cluster.** Each change of leader occurs while both
western contributions favour white and the strict east favours black.

At height 49,170 the near tie reads

    −13,446 − 2,301 + 15,743 = −4.

At 49,185, the nearest approach to the second target, it reads

    −13,483 − 2,386 + 15,870 = +1.

The second target needs −1. At the final observed switch, height
424,351, the three terms give −146,152 − 22,844 + 168,475 = −521.
Omitting the middle region would predict the wrong sign at the first
and third examples. On 64 of 69 switching ticks the *single new row's*
strict eastern contribution points in the direction of the switch.
On five it points against it. This is a selected sample with no implied
direction of causation. [All results and digests](cross.txt).

**Implication.** The western integral forecasts the large swings.
A proof about exact hits would need to resolve cancellation on the scale
of a single cell. Tracking only the strict east leaves out a sizeable
part of the error. One exact local target at a proposed even height is
whether the east can supply the negative of the sum of both western
contributions. For the odd target it must supply one less.

## What the western model actually establishes

Theorem 9 gives the established reset and doubling rule. The known
periodic calculation already reaches the fork at wheel 1,420,878,969,
then the doubling at 2,107,985,255 on the reported branch. See the
[previous scan and attribution](../doubling/README.md). Part II
reports the same mechanism through 1.1 billion.
Five sampled aggregate values are a replication of the shape of the
projection. They do not certify all intervening heights or the runtime
of a simulator whose code was not supplied.

[Direct check](west.txt). The reported speed and all five reported
depths use 150,389 / **199,968**. That is the width of the common
prefix of the rows at ticks 199,968 and 200,000 in western coordinates.
At tick 200,000 the comparison with tick 200,032 gives 150,416.
For the stated **inclusive** sum of white-positive cycle means, the
values through wheels 53,208, 58,287 and 87,867 are respectively
+22.25, +17.125 and **−18.875**. The last phase word 0xcf3030cf is correct.

Let w=floor(vN), f=vN−w, M(w) be the sum of the first w wheel means
indexed from zero, and I(w)=M(1)+…+M(w). The weighted sum in §3 is
exactly [I(w)+f M(w+1)]/(vN). The displayed second expression there
has an endpoint and rounding error. The previously scanned first late
positive width 1,171,096,582 corresponds to about 1.557 billion rows at
the report's speed and 1.547 billion at 0.757. A ten-million-row
difference arises just from converting width to time.

### A variance check

For j=10,000,…,99,999 sum the signed contributions of ticks 2j and
2j+1 in each region and divide by 2√j. Divide the first complete
nonoverlapping blocks of size B by √B after summing. Use population
variance, discarding the incomplete final block. The sign convention
has no effect. Both individual half variances reproduce the report
to within 0.0001. Several full-row values differ.

| B | Blocks | Full measured | Full reported | Settled strip | All outside that strip | Strict east |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 90,000 | 1.01192 | 1.0600 | 0.38954 | 0.62580 | 0.50139 |
| 64 | 1,406 | 0.65944 | 0.6650 | 0.33474 | 0.31636 | 0.25467 |
| 1,024 | 87 | 5.75457 | 5.8375 | 5.28639 | 0.33538 | 0.23350 |
| 4,096 | 21 | 20.96693 | 21.1056 | 19.88234 | 0.38416 | 0.19041 |

The size dependence in this sample is overwhelmingly western. The
variances do not add without twice the covariance. This finite comparison
cannot establish the 100% claim or an eastern limit law.

A deterministic lower bound |D(N)| ≥ c N^(3/2) at every sufficiently
large height would itself imply an eventual fixed sign. At a switch
from N−1 to N, both magnitudes are bounded by the last row's width
2N−1. A *typical* fluctuation scale does not give that lower bound.
It also supplies no estimate of point probabilities near zero without
a separate local probability model. Even summable probabilities, if
established in a model, allow finitely many hits. They give neither a
numerical tail bound without constants nor a proof about the one orbit.

## A separate check of the algebra

The two numerical corrections to Part I agree with R397. Theorem 8's
25-point quadratic calculation also checks out. For the quartic version
only the 27 observations j=4,…,30 are needed. Primitive integer relations
on the two overlapping 26-row ranges give evaluations on A of
−32,309,221,124,605,954 and −10,467,211,198,996,711. Their gcd is one.

**Phase-dependent extension.** Allow the coefficients of the entire
linear equation, including the coefficient of A, to change arbitrarily
with j modulo 32. Allow a separate integer-valued quartic in each phase.
The coefficient on A must still be zero, or zero modulo the chosen
modulus, if the equation holds for all j≥4. This includes a 32-tick or
64-tick clock since j is measured in pairs. It does not address a
formula beginning only after a late transient, arbitrary polynomial
degree or a claim that a residue is avoided.

COMPUTED. For each r=4,…,35 take j=r+32i, i=0,…,39. Use the twenty
word-count columns of [R397](../dual/linear.md), binomial coefficients
of i of orders 0 through 4, and A. In each phase the gcd of the
consecutive 26-row determinants is one. The adjugate and Bézout argument
therefore gives an integer signed combination isolating A. The script
also reconstructs all omitted word counts from the selected columns over
the rationals and checks that they vanish on this combination. This
holds for each phase separately. [Certificate calculation](phases.txt).

Theorem 10's alternating family and four numerical examples check out.
The 16,384 tested starts cannot establish uniqueness. The extension
in the [main note](README.md) supplies a sufficient extra observation.
The original Part I shift formula still requires an odd starting integer
or the [valuation correction](../dual/checks.md).

## Replay

Use a little-endian machine, C++17 with unsigned 128-bit support, Python
with NumPy and SymPy, and the built kit 22e8f1f with Lean 4.35.0.
The archived bands are the file generated by [R370](../tally/bands.cpp)
with 16,777,216 rows. All other tests are independent of those bands.
Run from this directory with a scratch directory held in $work.

    c++ -std=c++17 -O3 east.cpp -o "$work/east"
    "$work/east" > "$work/east.bin"
    python3 cross.py /path/to/bands.bin "$work/east.bin"
    python3 west.py
    python3 phases.py
    c++ -std=c++17 -O3 three.cpp -o "$work/three"
    "$work/three" > "$work/three.txt"
    "$work/three" offset > "$work/offset.txt"
    cmp three.txt "$work/three.txt"
    cmp offset.txt "$work/offset.txt"
    python3 few.py
    bash verify.sh /path/to/Rule30PrizeKit "$work/lean"

[Lean checks](verified.txt) cover the five absences and append family.
The unlimited-width clipping argument is a hand proof with finite
computation. The 69-switch observations refer to the measured prefix.
