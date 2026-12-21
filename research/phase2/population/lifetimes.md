# A birth's lifetime and its place in a chain

**PROOF-SKETCH.** A life at site j consists of its consecutive black ticks,
from birth b up to but excluding death d, the first white tick. Lifetime
is d−b. Residual life at an already black site counts **the present tick**
as well. A chain below is a relation among these fixed-site lives, defined
by their overlapping dates. It does not assume material cells move or
reproduce.

## How to read the whole future lifetime from one row

At a black site j, read west from j as long as the bits alternate. The
number of bits read is the residual life. This is [K138's criterion](../alternating-suffix/SuffixRuns.lean)
([credits](../../../archive/ledgers/CHAT-LEDGER.18.md#L161)).
Here the count includes both endpoints of the stripe.

Indeed, while the centre stays black, it needs white immediately
west to stay black the next tick. While that neighbour is white and
its eastern neighbour black, it needs black immediately west to stay
white. Continue backwards through the triangle. An alternating suffix
of m letters ending in black keeps its last m−1 letters fixed for one
step. Conversely m consecutive black ticks force the suffix by the
same update, since each known centre, east and child uniquely fixes
the west. In a finite row the stripe eventually meets equal neighbours.

Consequently a site with residual L has black companions 2i sites west
of residual L−2i whenever 2i < L. Their deaths are exactly 2i ticks
earlier. One observed stripe pins a succession of future death dates.

## Classifying all births from the parent row

A gap of g white cells bounded by black runs
produces no births for g = 1 and two for g ≥ 2. Only the gap endpoints
have unequal neighbours. Call the western newborn W and the eastern one
E. Write r for the length of the black run just west of W.

| Parent condition | Lifetime of W | Parent condition | Lifetime of E |
|---|---:|---|---:|
| r = 1 | 1 | g = 2 | 1 |
| r = 2 | R + 1 | g = 3 | lifetime of W + 2 |
| r ≥ 3 | 2 | g ≥ 4 | 2 |

The two sides of the table are independent lookups. R is the **parent**
residual life at the first black in the two-black run, two places west
of W. It is at least 2 since that black has a white neighbour to its
west. At an unbounded gap keep just the applicable endpoint. For a
finite nonempty row this gives 2 at the new left edge and the W rule
at the new right edge.

**Proof.** A black parent survives exactly when its west neighbour is
white. If r = 1 the new W therefore has a black neighbour to its west.
If r ≥ 3 the two neighbours to its west are white. If r = 2 the
first parent survives and the second dies. The surviving parent has R−1
ticks left in the child row. The alternating suffix extends by two letters
through W, giving R−1+2 = R+1. At the opposite end, a two-white gap gives
adjacent newborns. Three whites give two newborns separated by a white,
extending W's suffix by two. Four or more whites leave two whites
immediately west of E.

**Twins.** Two sites two places apart are born together with a white
between them exactly at a parent `10001`. Their lifetimes differ by
exactly two, even when W lives for just one tick. There cannot be
three such births in succession two sites apart. The 1 ending the
parent word would have to be the middle 0 of the next word.

## Chains with a conserved death coordinate

Each life of length L ≥ 3 has a predecessor exactly two places west.

* For W it is the older life in the r = 2 case. At tick b−1 it has
  L−1 ticks left and at b it has L−2.
* For E it is the western twin born at b with lifetime L−2.

In either case the predecessor is still alive at b and dies at d−2.
Thus every link moves the birth date weakly forward, the site two
places east and the death date two ticks later. The difference
**k = d−j** stays fixed. Two successors would have to die at the same
site on the same tick and would be the same life. There is no branching.
Starting with the single seed, following predecessors always ends at
a life of length 1 or 2 since death dates strictly decrease. This
includes the founder, black at ticks 0 and 1 only.

**Every chain of the single seed also ends going forward.** For k < 3
there is no long member, since b ≥ j. For k ≥ 3 there are at most
2^(k−2) lives in a chain, including its short root. This bound is coarse.

To see why, let Fᵢ(t) be the bit at site t−i at tick t, measured from
the right edge. F₋₁ is always white, F₀ always black and Fᵢ(0) is white
for i > 0. Each Fᵢ for i ≥ 1 repeats from tick zero with period dividing
2ⁱ, by the kit's [Rule30Diagonals.R_periodic](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean).
Indeed Fᵢ flips according to the OR of Fᵢ₋₁ and Fᵢ₋₂, so two periods
of that input restore its bit.

Every long member is black on the two ticks before its death. Therefore
Fₖ₋₁(d−1) and Fₖ₋₂(d−2) are both black. Choose the one observed on
an even tick. The same choice works throughout the chain, since d
advances by two. In 2^(k−2) consecutive long members those even times
would include a multiple of 2^(k−1). The chosen positive-depth diagonal
is white there by its initial colour and period. Hence there are at most
2^(k−2)−1 long members. The argument works with any known smaller even
period P of the chosen diagonal, giving at most P/2 lives in total.
It gives no bound independent of k.

## A fair-row comparison

Take independent fair bits on the parent row. The chance of a birth at
a given site is 1/4. Conditional on birth, its lifetime L satisfies

    P(L ≥ m) = 2^(1−m),    P(L = m) = 2^(−m),    m ≥ 1.

One proof uses the fair temporal trace under the kit's
[distinct-foot law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/equivalents/Rule30Equivalents/Mixing.lean#L168-L173).
There is also a spatial count. Birth at j requires a white parent with
opposite neighbours. Choose either the western black (W) or the eastern
black (E). Within each choice the m−1 additional child letters to the
west must alternate for L ≥ m. They specify m−1 fresh parent bits uniquely
by the left XOR. Thus exactly two of 2^(m+2) parent words from j−m to
j+1 work. At m = 4 they are `101100` and `110001`. For m > 4 extend
both by alternating bits farther west, putting a 1 at even distance
from j and a 0 at odd distance. Each type supplies half the births
even after conditioning on any exact lifetime.

Twin pairs have density 1/32 per site in this ensemble, the probability of
`10001`. Since a pair contains two distinct births and the pairs are
disjoint as sets of births, one quarter of newborns belong to a pair.
Among newborns lasting at least three ticks, exactly half are the eastern
twin. These fair-row frequencies are reference values. The lifetime
table and chain laws apply directly to the actual single seed.
