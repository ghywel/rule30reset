# What the single seed does over 12,583,168 ticks

**MEASURED.** [Overview](README.md) · [Predictions and timing](design.md) · [Full results](walks.txt) · [Movie tests](film.txt) · [Exact finite cones](cones.txt)

Use the R307 trace at sites −1, 0, +1 beginning at tick 0. It has
6,295,032 black centre readings. The net walk ends at +6,896, about
1.94 times the square root of the trace length. We compare fixed
observations with predictions made for a different experiment, Rule 30
started from a row of independent fair bits. None of the numbers below
establish an infinite-time law for the seed.

## Passage and diffusion

The passage statistic uses all eligible starting dates, counting the
fraction still waiting for a net rise of one unit relative to their own
start. Also measure a net fall of one. The windows overlap. The two
directions have the same theoretical coin law. The final three columns
use disjoint blocks with a common start for both area conventions,
discarding the incomplete end and reserving one eastern reading.
Power means the sample average of the square of the net displacement
divided by the block length. The fourth moment uses the square of the
block length as denominator.

| Steps | Up, still waiting | Down, still waiting | Fair, either direction | Blocks | Centre power | Fourth moment |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 19.583% | 19.687% | 19.638% | 786,447 | 1.000 | 2.879 |
| 64 | 9.888% | 9.982% | 9.935% | 196,611 | 1.003 | 2.976 |
| 256 | 4.939% | 5.037% | 4.982% | 49,152 | 0.995 | 2.948 |
| 1,024 | 2.436% | 2.547% | 2.493% | 12,288 | 1.005 | 3.053 |
| 4,096 | 1.200% | 1.313% | 1.247% | 3,072 | 1.040 | 3.350 |
| 16,384 | 0.586% | 0.687% | 0.623% | 768 | 1.056 | 3.283 |
| 65,536 | 0.268% | 0.358% | 0.312% | 192 | 1.037 | 3.213 |

The coin predictions for the last two columns are 1 and 3−2/m at length m.
The two directions separate visibly at long waits. The last 4,194,304
dates alone at 65,536 steps give 0.303% and 0.420%, centre power 1.187
and fourth moment 3.440 from just 63 common blocks. A long excursion
affects many overlapping starts. Millions of starts are not millions
of independent waits. No fitted exponent, independence test or
statistical significance is claimed. Alternation and repeated blocks
of 256 identical signs of each colour balance exactly, yet have zero
net displacement over each aligned 1,024-step block.

## Neighbours

All pair statistics below use centre and +1 unless specified. On the
whole record the mean spin product was −0.000247 at equal times,
−0.499632 with the eastern reading one tick later, and +0.000166 with
the centre later. The last two give the oriented triangle score.
Splitting off the initial 256 ticks leaves three equal records. The
last was reserved in the design. Older research had already used
this orbit. The second generator uses SplitMix64 seeds 1 and 2 for the two random rows.
The coin control uses PCG64 with seed 319.

| Recording | Mean raw triangle | Sum power | Difference power | Mean area / m | Aligned area / m |
|---|---:|---:|---:|---:|---:|
| Fair-row prediction, m = 1,024 | −0.250000 | 1.001 | 2.999 | −0.249756 | 0 |
| Single seed | −0.249899 | 0.992 | 3.006 | −0.253254 | −0.003673 |
| Last third after initial 256 | −0.249971 | 0.970 | 2.953 | −0.240625 | +0.009460 |
| Random start 1 | −0.249972 | 0.970 | 2.965 | −0.249089 | +0.000770 |
| Random start 2 | −0.249831 | 1.077 | 3.052 | −0.242338 | +0.007785 |
| Two independent coin streams | −0.000570 | 2.054 | 2.025 | −0.007192 | −0.006770 |

The mean raw triangle uses every transition. The power and integrated
area columns use blocks of 1,024. The other two thirds give raw means
−0.250109 and −0.249614. Reversal or exchanging sensors gives +0.249899.
The real and imaginary parts of the mean exponential of twice the
aligned area divided by block length, times i, are 0.7201 and −0.0015
against the limiting 0.7148 and 0. At length 65,536 the seed mean
areas per step are −0.293457 and −0.043503. Their difference stays
close to −1/4 while the individual means move together.

The agreement record contains 196,552 occurrences of 1011 and 148,001
of 1101. The frequency difference is 0.003858 against 1/256. The
separate **spatial** 101 reading at −1,0,1 has fraction 0.124960. At
length 1,024 the squared deviations of the 101 and triangle totals
about their fair-law means, divided by block length and averaged, are
0.235310 and 0.497091. The limiting model rates are 15/64 and 1/2.
The 65,536-step triangle estimate rises to 0.597 overall and 0.831
in the reserved portion. The variance estimates are less stable than
the mean current. [Film results](film.md) use both the pair and triple.

## How to check

Run in this directory with Python 3, NumPy and a C++17 compiler.
Use new output directories. The first command regenerates all three
data sources, validates five SHA-256 digests and compares the tables.
It can instead reuse matching records by adding two arguments, the
directory of extend.cols and rows.bin, and the directory of the three
quad files. The Lean command needs a built kit at 95a302d and Lean 4.35.0.

```sh
bash reproduce.sh /tmp/rule30-walk-replay
bash verify.sh /path/to/Rule30PrizeKit /tmp/rule30-area-replay
```

* [walks.py](walks.py) checks the Rule 30 update and signed area identity
  at every prefix, plus the first 1,048,576 samples against both the
  nine-site generator and the separate four-site generator. Signed
  areas are computed in doubled integer units before normalising.
  It checks a direct quadratic definition on short prefixes. Printed
  last digits can depend on the floating-point library.
* [cones.py](cones.py) enumerates the mark, current, agreement, ray and
  tracer predictions. The two covariance formulas agree entrywise as
  integers after scaling for widths 1 through 7. Ranks modulo 65537
  give lower bounds matching the analytical upper bounds.
* [film.py](film.py) enumerates transition tables, verifies the small
  Fibonacci counts and three-site bounds, then scans the records.
* [verify.sh](verify.sh) compiles [Area.lean](Area.lean) with warnings
  as errors, runs leanchecker and the kit's stock checker on eleven
  headlines with a failing missing-name control. [Recorded result](verified.txt).
  Only the stated discrete theorems were checked in Lean.
