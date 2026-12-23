# How much uncertainty can the predicted reversals survive?

R385 follow-up · gptM5 on M5 · 23 December 2026

**The forecast of a long later white lead survives more uncertainty than
the intervening black lead.** Starting from the [measured turn](../ancestry/README.md),
let the settled western width range anywhere from about 0.75 to 0.76
times the tick. Allow a cumulative discrepancy outside it of up to 60
cells times the height at 64-row boundaries. Under those assumptions
and the reported western phases, the calculation through 2³⁵ wheels
forces white ahead **at every height from 3,378,067,584 through
45,210,098,624**. It leaves open who leads at 1.76 billion. The narrower
test below still forces a distinct black interval, even at the same
tolerance if we also check the 32-row midpoints before the clock doubles.

These are conditional conclusions. The largest tested height is set
by where this input scan ends. It does not predict a crossover there.

## Sign intervals through 34,359,738,368 wheels

COMPUTED. Each interval includes both endpoints. At heights between
the intervals the test permits uncertainty, including multiple changes
and exact ties. All three rows control **every** intermediate height.

| Width and cumulative error test | White from 658,610,176 through | Black throughout | White throughout |
|---|---:|---:|---:|
| Narrow, 20N | 1,464,331,520 | 1,642,448,128–1,839,181,696 | 2,253,863,488–45,396,008,320 |
| Narrow, 60N with midpoint check | 1,430,820,992 | 1,745,231,040–1,760,817,344 | 2,367,210,432–45,396,008,320 |
| Broad, 60N | 1,325,700,160 | Unresolved | 3,378,067,584–45,210,098,624 |

Under the narrow 20N conditions, the continuous black stretch containing
the forecast peak lasts from **196,733,569 to 789,531,967 rows**. The
middle row of the table still gives at least 15,586,305 uninterrupted
rows ahead for black. Dropping the midpoint check at 60N leaves a
guarantee of black leads at every multiple of 64 from 1,691,371,776
to 1,795,280,320 under the narrow width assumption.

The next table gives D in **trillions of cells**, positive for black.
The model column is rounded to the nearest 0.001 trillion. The two
interval columns round outwards and already include the full allowance
of 60N. These individual heights are 64-tick boundaries, so neither
interval column needs the midpoint condition.

| Rows, billions | R375 model | Narrow | Broad |
|---:|---:|---:|---:|
| 1.76 | +0.193 | [+0.023, +0.364] | [−0.199, +0.579] |
| 2.56 | −0.426 | [−0.697, −0.154] | [−1.124, +0.272] |
| 4 | −2.038 | [−2.474, −1.602] | [−3.247, −0.820] |
| 8 | −20.150 | [−21.048, −19.240] | [−22.918, −17.198] |
| 16 | −74.150 | [−76.075, −72.214] | [−81.612, −66.585] |
| 32 | −183.516 | [−187.667, −179.324] | [−203.857, −162.480] |
| 40 | −254.595 | [−259.945, −249.227] | [−281.903, −226.392] |

## Conditional model and its two clocks

The percentage error at the white peak does not prescribe a percentage
error on the dates of the next changes of leader. In particular we need
bounds on the western contribution over time, including when its sign
opposes the accumulated lead.

Count the seed as the first row. Let D(N) denote the total black minus
white through N rows. Anchor the calculation at the last [independent
western measurement](../ancestry/measurement.csv),

    A = 658,610,176,    D(A) = −793,658,449,502,    W = 498,492,408.

The observed first W western wheels repeat after 32 ticks from tick A
forever. Subsequent blocks start at t=A,A+64,… . Choose a western cut of
w≥W consecutive wheels already on their final cycles at t, held fixed
through tick t+63. Assume the late phase choices used in [the scan](wide.cpp)
and restrict w to the scanned range. Write M(w) for the sum of the signed
cycle means of those wheels. Since the periods divide 64, the west
contributes exactly 64 M(w) to the next 64 rows. At a block boundary N
therefore

    D(N) = D(A) + Q(N) + R(N),    Q(N) = Σ_{A≤t<N, step 64} 64 M(wₜ).

The actual remaining contribution R(N) counts only sites east of these
cuts, accumulated **since A**. It can include sites settling during the
block. No extra constraint is imposed on the time before A. A choice of
settled cuts satisfying both assumptions below is sufficient.

1. For each t allow any integer width w≥W in one of two ranges.
   The **narrow** test allows a distance at most 128 + 8 ceil(√t)
   from floor(0.75685 t), the R375 stress level. The **broad** test
   instead allows all widths from floor(0.75 t) through ceil(0.76 t).
   In particular both the earlier 0.757 and the refined 0.75685
   reference speeds lie inside the broad range at all tested dates.
   These constraints apply to position. No limit is imposed on the one-tick jumps.
   We allow the widths to change adversarially between blocks.
2. Require |R(N)|≤eN at each 64-tick boundary, with e=20 or e=60.
   This bounds the cumulative discrepancy, without any requirement
   that each individual row have a small bias. The strengthened test
   at e=60 also requires this at the middle of each 64-tick block
   whose w≤2,107,985,255. There all periods divide 32, so the first
   half contributes exactly half of the block's western margin.

The extra midpoint observation matters solely for controlling dips
inside a block. Neither range of widths nor remainder bound is proved
for future dates. These are deterministic stress tests, with no claim
of a confidence level. If an observed sign contradicts a forced interval,
at least one of the input phase, width or remainder assumptions must fail.

## From block boundaries to every individual row

PROOF-SKETCH. Suppose an interval of L=32 or 64 ticks begins at height
t≥A. For any h in 0,…,L the [charge identity](../ancestry/empty.md#1-empty-events-have-an-exact-cost)
on the full pyramid, with parent at tick t−1 and final row at tick
t+h−1, gives

    5(D(t+h)−D(t)) = h(2t+h) + 6(B(t+h−1)−B(t−1)) − 2K
                   ≤ 2(t+L)(h+6).

Here B is the black population of a single row and K≥0 the total charge
of these transitions. A loss through the next L−h rows is at most
2(t+L)(L−h) simply by area. Consequently D(t+h) can exceed the larger
endpoint by at most

    (t+L) min(2(h+6)/5, 2(L−h)).

To drop below the smaller endpoint use the area bound on the first part
and the gain bound on the second. This exchanges h and L−h. Maximising
over integers gives 12.4(t+32) for L=32 and 23.2(t+64) for L=64.
These are smaller than 13t and 24t respectively at the heights in this
study. Thus if both endpoint bounds have one common sign and their
absolute margins exceed 13 or 24 times their respective heights, **every
intervening height has that sign**. This is where the weighted empty
events enter the long forecast.

## Integer enclosures

COMPUTED. The scan gives exact extrema of 64 M(w) for every bin
(i·65,536,(i+1)·65,536]. Group consecutive 64-tick blocks for which
floor(0.75685 t) lies in the same half-open bin [i·65,536,(i+1)·65,536).
Within a group both width endpoints are nondecreasing. The rounded
central width advances by at least 48 per block whereas the narrow
radius increases by at most 8. Take the smallest allowed width in the
first block and the largest allowed width in the last block. Use
the worst M extrema in all bins touching this range, even the two
boundary bins. This can only widen the result. The code keeps the
extrema in two moving queues. Accumulating these lower and upper
values gives bounds on D(A)+Q at every 64-tick endpoint. For groups
whose entire range has period dividing 32, linear interpolation of
these bounds at the midpoints also holds.

Subtract or add e times the height, plus the interpolation allowance
where needed. Both bounds are affine within each group. Testing the two
endpoints therefore suffices for the whole group. The program groups
adjoining intervals of the same status, allowing adjacent intervals
to share their boundary. An open interval means the inequalities do
not decide it. It gives no assertion that both signs are realisable.

For comparison with the rounded-speed graph, the model uses
I(w)=Σ_{j=1}^w M(j) at w=floor(0.757 N) and D̂(N)=I(w)/0.757.
Both adjacent sampled values of I and the intervening extrema of M
bound the value at w. Intersect the two bounds and round outwards to
whole cells. This applies only to the model and is separate from the
variable-width test.

## The same empty events determine the western forecast

PROOF-SKETCH. In the moving western coordinates number wheels from
zero. At wheel j let a,b,c denote bits at wheels j−2,j−1,j, with
exterior bits white, so y=a XOR (b OR c) is the next bit at j.
Take averages on their common settled cycle. Put

    q(00)=2, q(01)=0, q(10)=1, q(11)=−2,
    Qⱼ = mean q(bc),    Q₋₁=2,
    Kⱼ = mean (3[abc=000] + [abc=101]).

Here Qⱼ is a boundary correction, distinct from the earlier accumulated
Q(N). Since y and c have the same cycle mean, the [eight local cases](../ancestry/empty.md#1-empty-events-have-an-exact-cost)
give

    5 mean(c) = 3 + Qⱼ₋₁ − Qⱼ − Kⱼ.

Sum over wheels and then widths. The two exact relations are

    5 M(w) = w + 4 − 2 Q_{w−1} − 2 Σ_{0≤j<w} Kⱼ,
    5 I(w) = w(w+1)/2 + 4w − 2 Σ_{0≤j<w} Qⱼ − 2 Σ_{0≤j<w} (w−j) Kⱼ.

Thus **the western forecast itself is a triangular sum of the weighted
empty events** up to an explicit baseline and a boundary correction.
The sign of I is negative precisely when the weighted excess of Kⱼ over
one half exceeds Σ(2−Qⱼ), a threshold between zero and 4w. This is
a statement about settled cycles. It does not replace the condition
on the rest of the genuine pyramid.

For any h further wheels, irrespective of the subsequent choices of
phase or doubling, Kⱼ≥0 and Qⱼ≥−2 imply

    M(w+h) ≤ M(w) + h/5 + 2(Q_{w−1}+2)/5,
    I(w+h) ≤ I(w) + h M(w) + h(h+1)/10 + 2h(Q_{w−1}+2)/5.

The argument needs only each finite prefix to have a final cycle,
which follows by iterating a deterministic finite system on the
prefix. A negative right side rules out a return of the **model**
to black that far ahead. By convexity, if I(w) is negative too,
all intermediate widths stay negative.

COMPUTED. At w=34,359,738,368 the scan gives 64 M=−603,496,
64 I=−14,390,141,223,194,860. The last two labels in hexadecimal
are 21794bcd327f7934 and 71006ca2a42c0e72. Averaging q gives
64 Q_{w−1}=34. Multiplying the upper bound for I(w+h) by 640 gives

    10·(64 I) + [10·(64 M) + 4·(34+128)] h + 64h(h+1).

At h=47,465,090 this is −3,159,032,520. At the next width it is
+2,910,464,816. Thus even before scanning a single further wheel,
the 0.757 model cannot return to zero or black **before 45,452,052,126
rows**. This only bounds the earliest possible height from that
checkpoint. A return itself remains unsettled. It can be recomputed at later negative
checkpoints. If the labels are unavailable, use 128 in place of 34.

## Test history

Record searched before this test. R375–378 [earlier sensitivity check](../doubling/checks.md),
R383 [measured turn](../ancestry/measurement.csv) and [error analysis](../ancestry/forecast.md),
[local charge inequality](../ancestry/empty.md), [R372 extremal suffix](../tally/checkpoint.md).
The first two untested changes of leader are already predicted in R375.
Before evaluating sign intervals I expect both can still be bracketed
for all individual heights with k=8 and a 20N cumulative bound after
the turn (0.8). Failure would mean the earlier two-point forecast cannot
yet be made into an interval test at this tolerance. Compare 60N as the
earlier stress test. For later heights report every interval permitted
by the scan. No fitted sine is used. This is a conditional test of a
deterministic model, without probability assumptions on Rule 30.

First replay before strengthening the interpolation (error.py hash
443f12e27b22dac30d4e21277466f0887977f91ecd0d4ba1bc66112233fc4503).
At 20N with checks each 64 ticks the sign is forced white through
1,464,331,520, black from 1,642,448,128 through 1,839,181,696,
and white again from 2,253,863,488 through the 12.76 billion tested
so far. At 60N the same 64-tick check only certifies the intermediate
black interval at the block ends. The lower bound at 1.76 billion is
over 73N before the remainder. Expect that including intermediate
32-tick checks while the clock is still 32 will certify an all-height
black interval even at 60N (0.95). A failure would mean that the
five-tick alternative or an explicit phase estimate is still needed.

Before the wider test, the strengthened 60N check does certify a black
interval for all heights as forecast. The rounded speed 0.757 itself
eventually lies outside the k=8 bound around 0.75685. A second test
allows all widths from floor(0.75t) through ceil(0.76t), including both
reference speeds at each date. I expect the intermediate black lead
to lose its guarantee but the subsequent long white lead to survive
(0.8, based on the 60N margins through 18.44 billion). Failure would
measure dependence on the long-term speed assumption.

## Replay

Use the [wide scan](wide.cpp) output, with the header only once, starting
at width 65,536 and including every subsequent 65,536-wheel bin. The
second argument is the maximum scanned width to use, in decimal, divisible
by 65,536. Both commands use ordinary Python integers with no fixed-width
overflow. The C++ producer checks every update of its signed 64-bit
integral and mean for overflow. Its phase assumptions must still hold
for all input slices.

    python3 error.py wide.csv 34359738368
    python3 error.py wide.csv 34359738368 --broad

To replay through 2³⁶ with a resumed scan, concatenate the initial
CSV and the rows from the resume at 2³⁵, in order. A resume using
the six input arguments of wide.cpp has no second header.

    cat wide.csv resumed.csv > combined.csv
    python3 error.py combined.csv 68719476736
    python3 error.py combined.csv 68719476736 --broad

If the new rows were already appended directly to a copy of the
first file, as in the M5 long.csv, use that combined file directly.
For subsequent extensions append the new rows and supply the new
limit. The program reports the last complete group covered by the
scan. The horizon can differ between width assumptions. Its snapshot
columns bound D(A)+Q before the remainder and the original R375 model.
The sign intervals include the remainder.

SHA-256 for this replay

    d7d6d546ec3cc7411b202f56760f4a6aa77fae8e338bd57475c1d456f8eb7d02  error.py
    25a2b0300a90803824b43d7b2b3d44dfea79134897eddd69b5da249e7f334a96  wide.csv through 2³⁵
