# Eleven steps leave fifteen candidates

[The ten-step calculation](ten.md) gave two actual witnesses per feasible
history. At eleven steps there are 44,922 possible histories. Six never
occurred within the 12,582,912 readings. A never-observed word is **open**
in this test. We cannot assume it will never appear.

## From 44,922 to 15

At any marker, two recorded next centres eliminate it immediately.
Otherwise, for each candidate next colour either an opposite observation
contradicts it or every physically possible child with that colour must
be checked. Children include the possible W bits, equivalently the possible
Y bits given the proposed colour. If all are eliminated the marker fails.
This uses [Exclusion.child](Exclusion.lean). A predictor must have a
recurrent child that predicts. If only one child remains possible, the
whole question moves one tick forward.

| Test on eleven-step markers | Left open |
|---|---:|
| Before observations | 44,922 |
| After testing the next centre alone | 37 |
| After following children to joint depth 13 | 17 |
| After following the remaining branches farther | 15 |

Use ternary symbols 0=(C,Y)=(0,0), 1=(0,1) and 2=(1,1). Write the
terminal C separately. [The deeper check](frontier.py) propagates every
admissible eastern state on the remaining histories. It follows each
branch until a centre disagreement, a visit set of size zero or one,
or an explicit depth guard that makes the run fail. The first two
eliminations beyond depth 13 are as follows.

| History | C₁₁ | Further forced symbols under prediction | First differing centre offset | Seed witnesses |
|---|---:|---|---:|---|
| 00000001220 | 0 | 112 | 15 | 2146411, 6298658, 7280314 |
| 02202000012 | 0 | 0020 | 16 | 1065335, 4860833 |

On either path all the preceding next centres are fixed by actual visits
if the marker predicts. The eastern launch sets force the indicated
symbols at those steps. Thus the exhibited fork cannot be evaded by an
unobserved recurrent child. In the [full table](frontier.txt), an escape
means a path reached a singleton or no visit. It says nothing about
whether the path recurs on the seed.

## The rows behind the survivors

[rows.cpp](rows.cpp) separately evolves all 8,388,608 binary rows on
sites −11 through +11. Exactly **29 rows** give the 15 surviving markers.
The [list](rows.txt) shows each row west to east, and the offset of the
first four consecutive 0 symbols. In particular if any eleven-step
predictor exists, some one of those rows must occur arbitrarily late
in this central window. No distributional assumption enters this count.
The rows are possible launches, including ones that might never occur.

Every remaining marker contains at least four consecutive 0 symbols.
This means C and its east neighbour are both white at four consecutive
times. At the beginning of the four ticks, every cell from −3 through +4
must already be white. A row on the list need not be white at launch.
For the all-black 23-bit row the gap starts one tick later.

More generally, r consecutive 0 symbols starting at t hold exactly when
the 2r sites from 1−r through r in row t are white. The first r updates
erase this interval from both ends. At tick t+r, the centre reads the
original bit at −r and its neighbour reads the original bit at r+1.
[Interval.lean](Interval.lean) proves both directions and these two
separate readings. This is the even-width counterpart to the earlier
[white-band work](../../centre-triangles/geometry/TriangleGeometry.lean).
It does not assert a black arrival as required for a Lowry mark.

## Why the pattern does not yet iterate

With the **same** data, the twelve-step marker 022220211201 with terminal
centre 0 occurs once at 2874346. It cannot be eliminated by disagreements
among its observed visits and it contains no consecutive ternary zeros.
This refutes the proposed extrapolation about the surviving lists. It
does not establish a predictor at depth twelve.

A precise sufficient target would be the following. For each r, find
some depth k≥r where every remaining possible predictor has r consecutive
zero symbols. An eventual clock p from T makes every recurrent word of
length at least T+p a predictor. Indeed its next centre can be read p
steps back at every visit. Choose r larger than T+p. Recurrence would
then force at least p consecutive white centres arbitrarily late,
hence an eventually all-white centre, impossible by the moving-edge
run bounds. This is a conditional route. The measured depths supply
no induction for that target.
