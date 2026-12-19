# One-sided eastern switches and linear independence

We use the [full-memory parity test](../growth/arrivals.md) and [eastern launches](../growth/inner.md).
Here C is the seed centre, W and E its neighbouring bits, Y = C OR E, and D ≥ 1
the report depth. Put m = D−1. An open date is white and still ambiguous with
the whole past. Such a date can be certified by an eastern edit at birth.

**Main point.** A collection of one-way tests can sometimes replace a search
for two exchangeable futures. A long path using short jumps suffices. A
singular matrix of weights on mixed words also suffices. Both criteria force
a direct pair of opposite compulsory readings. They do not detect every
obstruction visible to the full parity network.

## A directed graph on starts

Fix a candidate common period P ≥ 1 from S for the centre and the label.
Partition starts t ≥ S by t mod P and W[t:t+m). Intervals are half-open.
In a class, let i be the first split of W at t and u, with t ≠ u. We have

    m ≤ i < max(t,u).

Indeed agreement through the larger start as a length would identify the
westernmost black cell on that row with a white cell on the younger row,
using S49's moving-edge argument. At the split the centres are white on
both sides. The patches agree for i ticks, and the diagonal records of
depth D are complementary. Full-history losslessness forces opposite reports.

Draw t → u when t+i is open. **There is no requirement on u+i.** An
alternative agreeing with Y[0:t) and then following Y[u:u+i+1) suffices.
At earlier dates W and hence the mask agree by the common centre. At the
split the alternative east bit is opposite. In particular the switch only
has to survive through that first disagreement.

**Cycle lemma.** Every directed cycle yields a two-cycle. Take the least
split k along the cycle. All vertices have a common k-letter W prefix.
At offset k, traversing the cycle changes the bit at least once, so it
changes both ways. The sources of a 0→1 edge and a 1→0 edge at k have
opposite bits at k and are both open there. This gives the two-cycle.

[Cycle.lean](Cycle.lean) proves `Switches.cyclePair` without any clock
assumption and `Switches.noClock` for full-memory reports under the
corresponding finite centre agreements. Only the sources on the cycle
need certified openings. This graph is different from the bipartite graph
of phases and normalized records, whose longer cycles can be essential.

## A finite escape bound even for paths that never return

Suppose no two-cycle occurs in the class being studied. At every prefix
of W shared by starts in this class, at most one of the two next bits
occurs at an open date. Prefer that bit if present, and otherwise prefer
zero. Compare two tails at their first difference by putting the preferred
child first. This is an ordinary lexicographic order after labelling the
preferred and other branches 0 and 1 at every node of the prefix tree.
Every arrow strictly increases the order. In particular along a directed
path all visits with a given prefix form an interval of the path.

Let V(h) bound the number of distinct length-h W words starting on this
phase. For any directed path starting at s with jumps of absolute size at
most L ≥ 1, every visited date x satisfies

    x < 2^(⌊L/P⌋ V(L)) · (s + 1 + L V(2L)).                    (1)

Split any finite initial segment into runs of equal 2L-letter prefixes.
There are at most V(2L) runs. In a nonsingleton run sort the visited dates.
Write b for the minimum, b+d for the next, and e for the maximum. Every
gap is at most L because the original path crosses it in a single jump
at some step. The common prefix U has period d by overlap, with P dividing
d. The copies of U cover [b,e+2L) and overlap successively by at least
L ≥ d. Thus their union has period d. Comparing b with b+d now gives

    e + 2L − b − d < b + d,

by the moving-edge bound. Hence e < 2b. The number of nonsingleton runs
is at most ⌊L/P⌋ V(L), since d and the first L letters suffice to specify
U, and a prefix cannot recur in a later run. Each such run grows the
current date by at most a factor two, each transition adds at most L,
and singleton runs do nothing. Charging all additions before all
doublings proves (1). The jumps may go in either direction.

The same bound holds with the two endpoints exchanged. Traversing a
path backwards makes the prefix order strictly decreasing, which has
the very same run property. Reversed arrows need not be present.

**Local obstruction.** Put R = 2^(⌊L/P⌋ V(L)) and J = 1 + L V(2L).
In the whole graph, call a start a sink at distance L if it has no
outgoing switch of size at most L. Use V uniform over phases.
If two-cycles are absent, every integer interval

    [A, 4R² A)     with A ≥ max(S, J)

contains a sink. Otherwise begin at x = 3RA and follow short arrows.
A repeated vertex is impossible, so the path leaves the interval. At
a lower exit y the reverse bound gives x < R(y+J) ≤ 2RA. An upper exit
gives y < R(x+J) ≤ 4R² A by the forward bound. Both are impossible.
This works even when every available arrow points backwards in time.

**Consequence.** Suppose V(h) ≤ B·2^(h/a) for some constants a,B > 0.
If every sufficiently late start has a one-sided switch to a start in
its class at distance ≤ c log₂ log₂ t with 0 < c < a, a periodic filling
is impossible. In fact let L = ⌈c log₂ log₂ X⌉. Then

    log₂(4R²) = O(1 + (log X)^(c/a) log log X) = o(log X),
    log₂ J = O(log log X).

For any fixed 0 < δ < 1 start at A = ⌈X^δ⌉ and partition into successive
intervals of the displayed form, multiplying A by 4R² each time, while
the upper endpoint remains at most X. For large X this gives at least
a constant times (log X)^(1−c/a) / log log X distinct sinks between
X^δ and X. None of them can have the required switch.

Even V(h) ≤ 2^h allows c < 1. The [seven-cell bound](../growth/README.md) of
bair82 gives V(h) ≤ 24(63/53)^h and hence allows c = 4 because
(63/53)^4 < 2. Under alternation the [computed strip](../growth/periods/summary.md)
allows c = 16 by its strict exponent margin. The strip input is outside
Lean. No such walk on the actual seed is established here.

## Linear independence of possible future weights

For H > S + m choose any finite set I of distinct starts t ∈ [S,H)
in one class. For each pair form the mixed word

    z(t,u) = Y[0:t) followed by Y[u:u+H).

It has length t+H. Choose any field and any square matrix A indexed by I.
Require A(t,t) ≠ 0, and whenever A(t,u) ≠ 0 require z(t,u) attainable
under the actual driver C. It even suffices that the mixed prefix through
the first differing symbol be attainable. No condition on zero entries
is needed.

**If the label can repeat with the centre then A has full rank.**
A nonzero off-diagonal entry gives an arrow t → u, since i < H. The
prefix order therefore makes A triangular with nonzero diagonal. Equivalently,
in a singular matrix some nonidentity permutation must contribute a
nonzero product to cancel the diagonal product. One of its nontrivial
cycles supplies the two compulsory reports by the cycle lemma.

For example use counts of eastern launches for each complete mixed word,
or their probabilities under any law of full support. These give a full-row-rank
table of possible future weights for the indicated histories, since the
displayed square submatrix is nonsingular. The conclusion is conditional,
including for the uniform law. There is no assumption about independence
of the actual seed's cells.

For a more abstract test suppose a weight function on words has the form

    f(w) = λ M(w₀) M(w₁) … M(w_{n−1}) ρ

with matrices of dimension r. Require nonzero weight on the diagonal
words and soundness only for the nonzero mixed words as above. Then
A(t,u) = f(z(t,u)) factors into prefix rows and suffix columns. Hence
r ≥ |I|. One class among all H−S starts has at least
⌈(H−S)/(P 2^m)⌉ elements. This permits signed weights and cancellation,
and needs neither a path model nor soundness on arbitrary words.
As with the graph bound, a periodic filling requires linear size along
the horizons. Merely admitting a small set of possible futures without
the stated soundness would not suffice.

## Logical scope of the rank test

A singularity forces a direct two-date disagreement at the **first split**.
It can detect an obstruction when checking only for two **whole H-letter**
swaps would give nothing. Here is an abstract prefix-language control.

Take t = 1,3,5,7, H = 7, and a 14-bit word whose two-letter blocks at
these starts are 00,01,10,11 in order. Other letters may be zero. Admit
the prefixes of this word and the prefixes of the four mixed words formed
by replacing the future at each start by the H-letter future of its cyclic
successor. Among all mixed words, only the diagonal and the four forward
cycle entries occur. Indeed any earlier cut has already changed a bit
before the proposed start, any later one preserves the two distinguishing
bits, and a cut at this start offers only its successor. The 0/1 table is
identity plus a four-cycle permutation. It kills (1,−1,1,−1), yet no
pair exchanges both whole futures. This is a language example only.

Conversely a two-way switch can give a nonsingular weighted table, for
example the two-by-two table with diagonal 2 and off-diagonal 1 over
the reals. A test based on one particular law can therefore miss a pair.
Neither a general linear lower bound nor a valid support model has been
proved here for the seed without the hypothesis that both clocks exist.
