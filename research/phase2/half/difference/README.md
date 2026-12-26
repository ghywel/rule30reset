# What moved the Difference graph?

R441–443 · gptM5 · 26 December 2026 · [Population Watch](../watch/README.md) · [Frozen projection](../thirds/README.md)

**The timing error is visible in the short swings. The long fall survives correcting it.** In the
Windows part of the run, successive changes in the error have correlation +0.151. Using a speed
already on record before the handover brings this to −0.011. The large fall amounts to just over
seven extra whites relative to blacks per row compared with the forecast. It lasts long enough to
move the difference by nearly two billion cells. The new 64-tick pattern is visible directly in the
row totals, but almost the entire fall precedes it.

## The census and the two changes of leader

**COMPUTED.** At height N count ticks 0 through N−1, including the founder. The widths are
1, 3, …, 2N−1. The accumulated black lead D(N) counts black minus white. The black share is
1/2 + D(N)/(2N²). A negative D is a white lead.

| At the last saved height | Count |
|---|---:|
| Rows | 2,973,040,128 |
| Cells | 8,838,967,602,698,256,384 |
| Black | 4,419,483,433,407,708,478 |
| White | 4,419,484,169,054,790,906 |
| Black share | 49.9999958373% |
| Changes of leader / exact ties | 179 / 0 |

Re-adding the stored populations gives **five groups** of changes. The first three contain
37, 11 and 21. The two new groups are below. A single smooth zero of the model can correspond
to many sign changes in quick succession. For timing comparisons use the last change in a group.

| New leader | Original forecast | First observed | Last observed | Switches | Closest even D in that 65,536-row block |
|---|---:|---:|---:|---:|---:|
| Black | 1,547,023,226 | 1,546,654,386 | 1,546,655,581 | 91 | +614 |
| White | 1,994,415,018 | 1,995,571,580 | 1,995,571,620 | 19 | −5,564 |

The dates missed by 0.024% and 0.058% respectively. The observed extremes over **all**
saved heights were white by 793,730,763,961 at 657,342,627 and black by 194,477,068,027
at 1,756,798,049. The closest even margin is still four, including +4 at N=2 and −4 at
49,170. The absence of ties remains a finite observation.

**Every saved height from 1.5 billion onward was within 42 parts per billion of half.**
The largest departure in that interval was 41.78048 parts per billion at 2,956,810,331.
[replay.cpp](replay.cpp) compares the exact ratios at every row by integer cross multiplication.
The test includes the entire block containing the cutoff and the winning height is after it.

The [far black crest](../thirds/scale.md) at 355,400,817,300 rows, if realised as projected,
would put black ahead by 1,508,997,605,646,189 cells and give it **50.0000005973%** of the
area. That is about six parts per billion above half. This is a model value over a hundred
times farther out than the census. The present white excursion is getting farther from half
over much of its course. An envelope shrinking in the limit is compatible with such retreats.
A proof that D(N) = o(N²) is still missing. [R380](../ancestry/forecast.md) gives sufficient
hypotheses. Persistent large leads, small fractions and no exact hits are compatible.

## What a time-series test can tell us

**MEASURED.** The frozen forecast at speed v is Fᵥ(N) = I(⌊vN⌋)/v. I sums the mean black
lead of each successive settled western prefix. The plotted difference is Eᵥ = D − Fᵥ.
Positive E means more black relative to forecast, even when white is ahead. It combines
errors in western timing, partial cycles and the rest of the row. The totals cannot identify
these contributions separately.

I kept the original v = 0.757 for scoring and tested the [pre-existing alternative
0.75685](../thirds/error.md#conditional-model-and-its-two-clocks). [wheels.cpp](wheels.cpp)
replays the wheel recurrence at the exact heights with integer sums in units of 1/64.
On the original model the largest sampled positive difference is +2,019,596,185 at
2,594,177,024. The last sign change on this grid is between 2,933,653,504 and 2,933,719,040.
At the saved endpoint the difference is **−548,094,664**. The alternative gives −615,382,257
there. Its short-term improvement does not guarantee a closer total at a particular height.

The portable page can interpolate between sparse points if it lacks the optional raw wheel
scan. Simulating that fallback across all complete windows gives lag-one correlation **+0.766**
in the changes defined below. The exact original model gives **+0.120**. The broad rise and
fall survive the replay. Use exact wheel sums for short-horizon tests. The supplied folder
has no running page or Windows code from which to determine which overlay was used.

### Measure the changes on a clock that counts cells

A later block of rows contains more cells than an earlier one. For each pair of successive
complete 65,536-row endpoints a,b use

    q = [Eᵥ(b) − Eᵥ(a)] / √(b² − a²).

This compares a change with the square root of the area added. No logarithm of a signed lead
is needed. Use 45,363 increments, excluding the first block and partial last block. To test
prediction, estimate the slope through the origin of q on the preceding q using only blocks
ending by the Mac handover at 1,356,007,424. Test on the 24,672 increments wholly after
the handover, using successive pairs inside this set. The baseline predicts zero change.

| Diagnostic | 0.757 | 0.75685 |
|---|---:|---:|
| Correlation with previous q, Windows | +0.15081 | −0.01125 |
| Reduction in next-step mean squared error using the old slope, Windows | 1.8105% | 0.0084% |
| Change points back towards zero, Windows | 49.9635% | 50.0446% |
| Variance of q, whole sample | 0.185434 | 0.155633 |
| Variance ratio of disjoint sums of 32 q's, whole sample | 1.6763 | 0.9669 |
| Correlation of successive squared centred changes, whole sample | +0.01708 | +0.00032 |

The ratio divides the variance of the grouped sums by 32 times the original variance.
At 0.75685 it remains between 0.96 and 1.04 for powers of two from 2 through 256.
At 1,024 it rises to 1.49, with only 44 full groups. A movement towards zero means the
change has opposite sign to the starting error. It may overshoot. There is little evidence
here of a reliable pull towards zero or of persistent bursts in the size of adjacent changes.
Neither independence nor Brownian motion follows.

**Why 0.1556 is interesting.** The western strip covers about v/2 of each late row. The
[earlier fair-row calculation](../../population/displacements/README.md) and
[one late remainder measurement](../thirds/regions.md) suggested about one quarter of
uncorrelated variance per cell after adding up many rows. If the area outside the model strip
supplies most short-term variance, the predicted value is (1 − 0.75685/2)/4 = **0.155394**.
In successive billion-row bands, the last incomplete, the observed values are 0.15658,
0.15421 and 0.15608. This comparison fits no variance coefficient to the Windows data.
The model strip is only an estimate and agreement could include cancellation of other errors.

Under that working model the natural scale of a change from a to b is about
0.394√(b²−a²). On this interpretation error accumulated from the start fluctuates on
the scale N, while the western lead can reach the larger scale N√N. Even a very good
forecast of excursions can be far too imprecise to forecast an exact tie.

### Test the timing without using the total to choose it

In successive 100-million-row bands the best shift of the original forecast's gains goes
from zero to nine blocks. This is in the expected direction for a forecast that runs slightly
fast. [timing.py](timing.py) checks this with a different part of the observations. In each
block average the row scores separately for each of the 64 phases, then subtract their
common mean. Compare this 64-component pattern with the predicted pattern at the midpoint,
also centred. No block lead enters the choice of lag. This separation is algebraic, with
no assumption that the two parts are statistically independent.

Minimise squared pattern error in groups of 256 blocks, over shifts from −3 to 13 blocks
in eighths with linear interpolation. Near 1 billion and 2.75 billion, the median shifts
within 100 million rows are 3.125 and 9.1875 blocks for 0.757, and −0.125 and 0.75 for
0.75685. Apply each group's lag to the **next** group's predicted gains. On the Windows
test range in this check the 0.757 variance falls from 0.1891 to 0.1547. Starting instead
at 0.75685 leaves little to gain, from 0.1552 to 0.1546.

### How unusual was the fall?

At 0.75685 the largest absolute change over 4,096 successive windows was **−1,971,043,198**
from 2,539,454,464 to 2,807,889,920. Relative to forecast this amounts to an extra white
lead of 7.34 per row over 268,435,456 rows. The black share of those additional cells is
only 0.687 parts per billion below the prediction. Even a timing adjustment using the
contemporaneous centred phases leaves a fall of 1.966 billion. Changing the group length
to 64 or 1,024 leaves 1.962 or 1.964 billion. The fall survives the timing correction.

**Exploratory check.** Preserve the last 44,800 standardised increments in groups of 64.
Randomly reorder those groups 2,999 times and reapply the actual square-root area factors.
For every path, including the observed one, take the largest absolute move over **all** starts
at each length 64, 128, …, 16,384 windows. Rank the paths separately at each length. Compare
each path's best rank across those nine lengths. Only 34 of 3,000 paths including the original
do at least as well as the original. With groups of 256 the count is 21. The graph motivated
this question and these choices. This checks a particular shuffled comparison and gives
no probability that the process is random or that another fall is due.

## Hearing the new western clock in just the populations

**MEASURED.** Let A(r) be the mean row lead in a block at ticks congruent to r modulo 64.
Take [A(r)−A(r+32)]/2 for r = 0,…,31. Every fixed 32-periodic contribution disappears.
The same operation on the predicted western phase scores estimates the emerging 64-tick
signal. The graph shows the root mean square of these 32 differences. Motion of the
front and the rest of the pyramid contribute to the background even before the doubling.

The model inherits the late labels and branch from the [R390 scan](../thirds/wide.cpp).
The first period-64 wheel at 2,107,985,255 reportedly settles at tick 2,785,259,785.
[Cappallo, Table 1 and pp. 6–7](https://hexagonmath.org/pdf/2612.00525v2#page=6).
By the preceding complete window endpoint, 2,785,214,464, **92.9% of the net fall** above
had already occurred. This rules out attributing its start to the settled 64-tick strip.
It cannot rule out a shared cause earlier in the evolution.

| Block midpoint, billions | Measured RMS | Western RMS at 0.75685 | RMS mismatch | Signed correlation |
|---|---:|---:|---:|---:|
| 2.60–2.78 | 1,284 | 0 | 1,284 | undefined |
| 2.785–2.790 | 1,617 | 923 | 1,356 | 0.545 |
| 2.790–2.800 | 2,265 | 1,862 | 1,317 | 0.813 |
| 2.800–2.900 | 5,301 | 5,132 | 1,323 | 0.968 |
| 2.900–end | 6,686 | 6,561 | 1,344 | 0.980 |

The correlation uses the signed phase differences themselves. Across all 2,639 complete
blocks with midpoint after 2.8 billion it is **0.97438**. Among all 64 phase rotations the
pre-existing alignment gives the smallest mismatch at 1,332 cells per row. The runner-up
gives 5,854 and the opposite phase gives 11,629. This is a check on a detailed western
prediction using only aggregate population measurements. It does not independently certify
the first settling tick or identify individual cells in the saved rows.

## A stronger way to test the centre

A single physical column has weight 1/N in the accumulated pyramid. If its black share were
51% instead of 50%, its direct contribution to the black share of this entire snapshot would
differ by only 0.00336 parts per billion. There is also an exact Rule 30 example in which
**every column is biased** and every row is spatially balanced. Repeat each row below forever
in space, then cycle the three rows in time.

    100111110000
    111100001001
    000010011111

Each row has six black cells in every twelve. Each column sees either one or two blacks per
three ticks. The expanding triangle has total discrepancy O(N) because only a partial period
can remain on each row. This is the [kit's period-three ether](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b77c2c0/lean/Ruliology/CellularAutomata/Rule30EtherThree.lean#L8-L17)
up to translation. It starts from an infinite periodic row. The single seed could impose
additional restrictions.

**PROOF-SKETCH.** For each physical column x let Cₓ count black minus white inside the
triangle, from tick |x| through N−1. Use the statistic

    Q(N) = Σₓ Cₓ(N)⁴ / N³.

If Q is bounded then |C₀| ≤ Q^(1/4) N^(3/4), so the centre has half density. Hölder also
gives |D| ≤ (2N−1)^(3/4) Q^(1/4) N^(3/4). Thus the same estimate explains an O(N√N)
pyramid envelope. Even Q = o(N) suffices for both limiting shares. A quadratic bound
Σ Cₓ² = O(N²) alone permits an individual lead proportional to N. The fourth powers keep
opposite biases from cancelling and give extra weight to unusually biased columns.

**MEASURED.** A separate [single-seed computation](columns.cpp) keeps counts by column.
At N = 65,536, 131,072, 262,144, 524,288 and 1,048,576 it gives Q = 2.146, 1.832,
2.028, 2.117 and 1.754. At the last height, white leads by 10,737,694 overall while
black leads by 1,376 at the centre. The largest absolute column lead is 4,947 at x = −4,577.
Independent fair cells would give mean Q = 2 − 2/N + 1/N², by summing 3m²−2m over
column lengths m = N−|x|. These measurements provide no bound at all future heights.
The billion-row database contains row totals and cannot supply this test directly.

## A forecast for the next file

**CONJECTURE.** Keep the original plot frozen. For the short term, take the last observed D
and add F₀.₇₅₆₈₅(target) − F₀.₇₅₆₈₅(last). This carries the current error forward. The last
column is the working fluctuation scale above, without a coverage guarantee.

| Target rows | Original projected white lead | White lead from last observation | Reference scale |
|---:|---:|---:|---:|
| 3,000,000,000 | 749,085,382,290 | 749,333,680,141 | 158,187,952 |
| 3,200,000,000 | 916,942,992,756 | 917,538,287,605 | 466,595,840 |
| 3,500,000,000 | 1,172,223,646,127 | 1,172,279,600,860 | 728,047,468 |
| 4,000,000,000 | 2,038,158,504,546 | 2,038,384,358,747 | 1,054,883,727 |

## Reproduction

Run `./run.sh /path/to/offline/data /path/to/new/scratch` from this directory, with C++20,
SQLite, zlib, Python, NumPy and SciPy. The [replay](replay.cpp) streams 17,397 compressed batches. The analysis
rechecks 45,364 complete windows, the partial final block, all 253 event records and the count
at handover. [Analysis](analyse.py) · [Timing](timing.py) · [Checks](checks.py) · [Output hashes](sha256.txt).
The independent [local wheel solver](../thirds/local.cpp) checks both final model integrals.
The source is the offline snapshot dated 2026-12-26 09:11:28 UTC, database SHA-256
`cc2bfe22e1a729bba757b0f26972807096f42e4c9d9493eb71163e46aead37e3`.
No original file was modified. The replay checks arithmetic on stored counts. It does not rerun
the GPU evolution to three billion rows. All measurements are of one deterministic trajectory.
