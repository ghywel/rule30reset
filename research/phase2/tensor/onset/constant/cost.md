# How much of the initial row does a constant centre force?

[Classification](README.md) · [Sharp.lean](Sharp.lean) · [WhiteBound.lean](WhiteBound.lean)

Hold the rightmost initial black at site 0. Nothing restricts how far the
row continues to its west. Suppose the centre stays at colour b from T
onward. Ask for the smallest D such that **every** such initial row has
the right checkerboard bit at every depth r ≥ D. The expected bit at
site −r is b for even r and its opposite for odd r.

**For black**, D is zero at T = 0, 1 and **4T** for every T ≥ 2.
Since the initial centre is black it cannot first settle to black at 1.
With an unrestricted east the bound 4T is sharp even at T = 1.

**For white**, T = 0 is impossible and D = 1 for T = 1.
For T ≥ 2 take g to be the largest even number at most T that is
not divisible by three. Then

    D = 4T + g + 1.

| T mod 6 | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| T−g | 2 | 3 | 0 | 1 | 0 | 1 |
| D−5T | −1 | −2 | 1 | 0 | 1 | 0 |

The first white cutoffs starting at T = 1 are
**1, 11, 15, 21, 25, 29, 33, 41, 45, 51, 55, 59**.
For instance, a centre white forever from tick 7 forces the matching
stripes at all depths from 33, yet the bit at depth 32 can be wrong.
The witnesses first settle at T. The bounds also apply if settling
started earlier. This sharpens the earlier [8T−5 estimate](../counterfeit.md#a-sharp-cost-once-the-tail-is-constant).

## Why the six residues appear

The rightmost black is at T on row T. Suppose the centre first stays
white at T. Its eastern neighbour must eventually become black, since
two permanently white neighbours would force that entire row white.
Write d for the distance from the centre to the first eastern black
on row T. The kit's white latch and profile give the following geometry.

* Sites −d and +d are black. The entire interval strictly between them
  is white. The row west of −d is already the desired checkerboard.
  The cell at +1 first becomes black d−1 ticks later.
* At T−1 the strip from −d to d−2 is solid black. Inverting a white
  interval offers only a white or a black predecessor strip. The last
  black centre rules out white.

Molina's rewind from row T now gives D ≤ 4T+d+1. In fact **any**
eastern black at distance b on row T gives 4T+b+1 without the
rightmost-black hypothesis. Thus only d > g needs attention.

If d is odd, the black at −d is already on the correct parity.
The backward scan anchored on the solid strip gives stripes at T−1
from depth d. Rewind the other T−1 steps, giving 4T+d−4.

If d is even and exceeds g then d is divisible by six and T is d
or d+1. On row T−2 the black strip forces period three on
[−d−1, d−2]. The right edge and the black at d on row T put a black
at d−2 on row T−2. Its distance from −d+1 is 2d−3, divisible by
three. Thus −d+1 is black and −d must be white. These two anchors
make the stripes valid from depth d+7 on row T−2. Rewinding gives
4T+d−1, precisely 4T+g+1. The short scans in both cases are checked
by the kernel. If the centre was already white at T−1, use the
simpler bound 5(T−1)+1.

## How to attain the bounds

The kit's right-edge code can be inverted one bit at a time. Hence
any target with rightmost black at u admits a u-step ancestor with
rightmost black at zero. Cappallo's lock has a known first mismatch
that moves four sites west at each inverse step.

For black, put the lock at −11 on row T−3. Three updates give the
needed black-ended checkerboard through site zero and the centre
was white one tick earlier. Moving backwards gives a mismatch at
depth 11+4(T−3) = 4T−1. The T = 2 witness starts one stage later.

For white take d = g. On row T−2 put the lock at −d−8, with
odd sites black to its west. Fill the strip from −d−1 to d−2
with one black per three positions. Use the phase in `before`
of [Sharp.lean](Sharp.lean), chosen by d mod 6 and T−d, with the
rightmost black at T−2. One step gives the solid strip. Two steps
give the white gap between ±d. The gap closes one site at a time,
leaving the centre white forever. The lock puts an initial mismatch
at depth d+8+4(T−2) = d+4T. This proves optimality for every T ≥ 2.
The one-step witness is the odd checkerboard strictly west of the
initial black at zero, with all sites to the east white.

## Exact worst-case time for one cell

Let the initial checkerboard extend through the black at site 0, the east
entirely free. The **first** tick when site 2k is black for every completion
is H(k) from S52. The first tick when site 2k−1 is white for every completion
is **the same H(k)**. Each assertion asks for only one bit at one time.
These are universal deadlines. A particular row can settle much earlier.

Proof in [Invasion.lean](Invasion.lean). The admissible class is invariant
under Rule 30 and under prepending any number of checkerboard pairs. Hence
the universal single reading implies all earlier sites of that parity are
also correct from the given tick on. Two consecutive black readings force
the white immediately to their west. Conversely two consecutive whites
with a black to their west force a black immediately to their east. Starting
at the fixed black at zero, this fills in the missing parity in both cases.
Truncating the drive at the given tick cannot affect the pairs on its east.
The full-pair guarantee is precisely `Rule30SharpPrefix.H_le_iff`.

The kit's `Rule30WallPotential.Refined.builds` therefore gives an upper bound
of ⌊(108k+61)/13⌋ ticks via `Rule30SharpPrefix.builds_iff`. Taking its minimum
with 9k gives the smaller bound at short distances. These statements about
H(k) presume a free east after a **black** endpoint. A specified additional
white at the boundary can reduce the worst wait.
