# When does each cell next change colour?

**PROOF-SKETCH.** A finite nonempty row in white space suffices. One
scan for alternating stretches, followed by one pass over the gaps,
gives the first future flip date of **every** site. No future rows need
to be built. The [independent checks](flips.py) compare these forecasts
with ordinary single steps. [Worked rows](flips.txt).

Use physical coordinates increasing to the right. Write A(j) for the
extra black ticks remaining at a black site, with zero meaning that
death comes on the next tick. A white site is absent from A. The
[lifetime theorem](../lifetimes.md) says A(j) counts consecutive
changes of colour as we walk west from j, stopping at the first equal
pair. Include the white background.

## An autonomous automaton for black lifetimes

The single seed has A(0) = 1. Decrement every positive entry and
erase every zero. For new entries, use the **old** map throughout.
A white site j is born precisely when exactly one neighbour is black.

If the black neighbour is west, assign

    W(j) = 0                when A(j−1) > 0
         = A(j−2) + 1       when A(j−1) = 0.

In the second case j−2 is necessarily black. If the black neighbour
is east, assign

    0                 if j−2 is black
    2 + W(j−2)        if j−2 is white and j−3 black
    1                 otherwise.

These are the black run and white gap cases of the
[one-row lifetime table](../lifetimes.md#classifying-all-births-from-the-parent-row).
A west neighbour who survives immediately cuts the newborn's stripe.
When that neighbour dies, the neighbour two west either dies too
or passes on its remaining lifetime. An eastern birth faces a gap of
two, three, or at least four whites. Only the middle case needs the
western newborn's value. Thus the rules preserve the exact countdowns,
including arbitrarily long ones, by induction. The alphabet is unbounded.
The neighbourhood is fixed.

The [implementation](countdown.py) reads at most four sites west
and one east. Both extents are necessary for this encoding. Compare
the parents below at site 5, numbering from zero.

| Parent | A at sites 1 through 6 | New A(5) |
|---|---|---:|
| `1110001` | 0, 0, ·, ·, ·, 1 | 3 |
| `0110001` | 1, 0, ·, ·, ·, 1 | 4 |

Everything from site 2 eastward agrees. For the eastern extent, adding
a lone black immediately east of a white site can cause a birth even
though that site and its whole west are unchanged.

## Both sides of a shrinking triangle

Let x and y be consecutive black sites enclosing w whites. Each step,
while the current gap has at least two whites, births appear at both
ends. For h = 1 through floor(w/2), denote the extra lifetimes of
the births at x+h and y−h by U(h) and V(h). Put U(0) = A(x).

**The western side repeats two numbers.** Put

    U(1) = 0 if A(x) > 0, otherwise A(x−1) + 1.
    U(h+2) = U(h) as long as the arrivals continue.

Indeed a black with positive countdown a makes the next W have zero.
On the following tick the site behind that W has a−1 remaining before
the update, so the following W has a. A zero always produces a positive
number. This proves the full alternation. If the positive number is
one, successive positive lives meet at a death date. If it is at least
two, they overlap and each next positive W transfers the previous
one's `101` two sites east, with the same lifetime.

**The eastern side is constant until the tip.** V(h) is one except
when w−2h is zero or one. At zero it is zero (adjacent births). At
one it is U(h)+2 (twins). This follows from the three eastern cases.
The same formulas on the unbounded slopes give the owner's two edge
laws. The new westernmost site always has one extra tick. A new
easternmost site has zero on odd birth dates and one on even birth
dates, starting from the founder's one.

## The white clock and the odd gap

A black site waits A(j)+1 ticks to change. For a white site in the
exterior, the wait is the distance to the nearer occupied edge.
Between consecutive black sites the wait is the distance to the nearer
black site **unless the distances tie**.

In a tie write w = 2m+1. At time m our white site is the middle of
`101`, with the western black still having U(m) extra ticks. So the
middle's wait, measured from the original row, is

    m + U(m) + 2.

The triple persists until the western black dies. Its middle stays
white that tick, then is born one tick later. This covers the
one-white gap itself by taking m = 0. For example `10001` alone has
white waits 1, 3, 1. With an extra black on the west (`110001`) the middle
can wait longer even though its two distances stay the same.

If the leftmost black is at zero, every site j ≥ 0 changes within
**j+2 ticks**. The black case follows from the alternating suffix,
which extends at most to −1. In the tied case U(m) ≤ x+1 by the
slope formulas. Substitution gives the bound since j = x+m+1.
Other whites arrive sooner. The whole alternating row `101…01`
attains equality at every site inside it simultaneously. This gives
a direct finite deadline consistent with the kit's
[no eventual constant column result](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L177-L211).

There is a useful asymmetry. If we store **both colours with only
their own next flip times**, there is no fixed-radius synchronous rule
to maintain those exact labels. Deep inside a very long black run
every label reads “black, one tick”. After one tick the white gap
there has different distances to its ends. Two sites arbitrarily far
from either end have identical input neighbourhoods and different
output labels. The black-only countdown above avoids this obstruction.
