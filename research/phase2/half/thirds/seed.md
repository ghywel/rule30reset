# What the real seed forbids eleven ticks before the closest even miss

R385 follow-up · gptM5 on M5 · COMPUTED, with the reduction below · [Replay](seedcheck.py)

The [R380–384 test](../ancestry/README.md) fixes past populations and
changes a small number of sites at the terminal row. We can instead
fix the inventory of every word of a given length in **one earlier
row**. Count all overlapping occurrences, in the actual finite width
between the two black ends. The positions are discarded.

**At tick 49,158, the inventory of words of length 21 by itself forces
exactly 49,275 blacks eleven ticks later. Length 20 permits a first
tie at the same height with all intervening populations correct.**
The threshold is also 21 at tick 49,159, ten ticks before the target.
In the eleven-tick case the full light cone of a cell is 23 sites.
The saving of two sites uses the actual single-seed history.

Count the founder as row one. Black minus white after 49,169 rows
was −215. The next row has 98,339 sites. It needs 49,277 black cells
to tie, two more than the genuine 49,275.

| Ticks to go | Earlier tick | Actual width | Same western sites in the alternative | Sites changed there | Alternative final population |
|---:|---:|---:|---:|---:|---:|
| 11 | 49,158 | 98,317 | 46,774 | 15,858 | 49,277 |
| 10 | 49,159 | 98,319 | 81,539 | 1,474 | 49,277 |

The earlier seed is left untouched up to the row before the replacement.
All subsequent updates are legal. **The join into the replacement row
is impossible.** Each replacement has the same endpoints, the same
word counts through length 20, and from there through the penultimate
row even the same population at every tick. The comparisons are tests
of these observations, never alternative orbits of the same seed.

## Why these two histories can pass so many tests

Number sites from zero at the western edge. In each actual word s mark
four cuts i, p, j, q in increasing order. The 19 letters at i repeat at
j and those at p repeat at q. Swap the two stretches from i to p and
from j to q, leaving the middle stretch between them in its original
orientation. Precisely, in half-open slice notation,

    s[:i] + s[j:q] + s[p:j] + s[i:p] + s[q:].

| Ticks to go | i | p | j | q |
|---:|---:|---:|---:|---:|
| 11 | 46,755 | 59,403 | 78,556 | 78,583 |
| 10 | 81,520 | 84,135 | 84,232 | 84,446 |

To count words of length 20 in a stretch, include the 19 bits
following it. Every stretch still has its old following 19 bits, so
all these counts agree. The ends agree too. All shorter counts follow.
The [replay](seedcheck.py) regenerates the actual seed, checks the
histograms directly and runs each alternative forward.

The populations match through the penultimate row. Even the complete
inventories of the eight parent triples agree up to that row, where
the only changes are

| Triple | 000 | 101 | 001 | 100 |
|---|---:|---:|---:|---:|
| Change in multiplicity | −1 | −1 | +1 | +1 |

Two empty events become two births in the census. The change to the
weighted empty count K is −4. With zero population difference in the
parent, the [scalar identity](../ancestry/charge.md) gives a difference
of +2 in the child, exactly what the tie needs. This is how a history
can satisfy every preceding weighted count yet fail the ancestry test.
The change concerns multiplicities. Individual altered cells need not
coincide site by site with this list of four changes.

## Why 21 forces the genuine result

An inventory of words of length r gives a directed walk. Each r-word
is one edge between its prefix and suffix of length r−1. Outgoing minus
incoming multiplicity identifies the first and last (r−1)-words when
they differ. For the actual 21-inventory they differ, so both ends are
known. The shorter inventories and counts of windows overlapping the
white exterior follow. At ten ticks this already suffices, since a
single output needs 21 inputs.

At eleven ticks, pad the actual row by 22 symbols L on the left and 22
symbols R on the right. Both symbols read as white. Their distinct
names keep boundary words separate. The padded 21-word inventory C is
known from the unpadded one. The sum of the eleven-tick centre bits
over all 23-windows in this padded word is exactly the desired terminal
population.

There is a useful special feature of C. The word consisting of a one
and twenty zeros occurs once, and the word of twenty-one zeros four
times. Since both real ends are black, there is exactly one white run
of length at least twenty, and its length is twenty-four. Thus neither
a run of exactly twenty nor a run of exactly twenty-one whites can occur
between black sites in **any** proposed arrangement. This removes two
exceptional interactions.

### A general reduction for a specified inventory

Suppose the desired total is the sum of a weight f on windows of
length m. For each possible middle word c of length m−2, try to split

    f(a c b) = U(a c) + V(c b)

for every allowed pair of exterior letters a,b. A sufficient finite
check chooses a reference pair a₀,b₀ and sets

    U(a c) = f(a c b₀)
    V(c b) = f(a₀ c b) − f(a₀ c b₀).

Check every allowed pair, even those absent in the actual row. If
this succeeds, the desired sum is the sum of U+V over windows of
length m−1, minus U on the final such window and V on the first.
With our guards these two boundary words are known. Repeat until the
weight has the same length as the known inventory.

The [certificate](seedcheck.py) uses all possible extensions whose
21-subwords have positive counts, excluding the two forbidden runs.
It may allow words that cannot be joined up globally. The resulting
overestimate of the possibilities is sufficient for the proof. Missing
values of U or V arise only when a word cannot be a prefix or suffix of
any allowed longer window. Its missing contribution may be set to zero.

| Reduction | Middles with multiple choices on both sides | Exceptional pair excluded |
|---|---:|---|
| 23 to 22 | 686 | 1, twenty-one zeros, 1 |
| 22 to 21 | 1,125 | 1, twenty zeros, 1 |

Both splits succeed. Summing the resulting 21-weights against C and
subtracting the two boundary corrections gives exactly **49,275**.
This argument checks the entire class of arrangements with those
counts. No assumption of independent neighbouring words is needed.

## How far back does this exclusion go?

For any k ≥ 11 with 2k−1 no larger than the earlier footprint, keep
the length-(2k−1) inventory and the two ends through length 2k−2 at
tick 49,169−k. One tick carries an inventory and ends of length r and
r−1 to those of lengths r−2 and r−3 respectively, by the radius-one
update. After k−11 ticks this gives the true 21-inventory, so the
terminal population is again forced. For an earlier footprint shorter
than the required record, keeping the whole row is sufficient.

Conversely for 1 ≤ k ≤ 10 the ten-tick witness, evolved to that earlier
tick, keeps the true length-2k inventory with matching ends and still
reaches the tie. Hence even allowing a full 2k sites, one short of
the naive light-cone width, the last possible replacement in this
direction is ten ticks back.

This protects one actual height. To exclude equality at every height
would require a seed-specific property guaranteeing an incompatible
population or arithmetic residue at every candidate. The reduction
does not establish that. It separates exactly what this local record
can force at a height where a small population discrepancy matters.

Run `python3 seedcheck.py` with Python 3.10 or newer, assertions enabled.
No live census data or downloaded input are needed.

## Where a combined arithmetic argument loses the founder

A further test ties the two tripling formulas together. Allow the
replacement earlier. It can then hide from even longer word inventories
at the join and simultaneously from a long modular version of the
[S45 negabinary test](../../representation/s45/essay-draft.md).

COMPUTED. The [same replay](seedcheck.py) verifies the following
additional exchanges, using the same cut convention. Here r is the
word length whose inventory is preserved at the replacement. The
period g concerns *where each word starts*, measured from the west.
The final e bits of both rows agree. These are sufficient observations,
with no claim of maximality.

| Ticks to go | r | Cuts i, p, j, q | g | e | Common western prefix | Sites changed |
|---:|---:|---|---:|---:|---:|---:|
| 20 | 30 | 14536, 24224, 43236, 49170 | 2 | 49,129 | 14,566 | 17,308 |
| 20 | 26 | 56023, 82271, 86573, 94559 | 2 | 3,740 | 56,048 | 19,082 |
| 17 | 22 | 14479, 14542, 54436, 54499 | 39,957 | 43,806 | 14,500 | 48 |
| 13 | 20 | 57267, 68838, 79245, 90816 | 21,978 | 7,497 | 57,286 | 11,684 |

Every example reproduces all populations up to the final tick and ties
the same 49,170-row tally. Through tick 49,167 the four event totals
on each transition agree and even the two empty types agree separately.
For the first three examples at tick 49,167 the triples 110 and 011
have one extra copy each and 111 and 010 have one fewer each. These
changes leave all four event totals unchanged. For the last example
all eight triple counts still agree. On the final transition, from
tick 49,168, all four examples have the same two additional births in
place of the two empties as in the first test.

The last three examples preserve the centre column for the entire
history. The 17-tick example simply exchanges two stretches of 63
sites, with the centre well between them. The 13-tick example changes
only sites strictly to the east of the centre.

### Why S45 can also pass

In each example the two repeats have length at least r−1. The
outer stretches move q−p sites to the east and j−i sites to
the west respectively. The middle moves (q−p)−(j−i) sites east.
Thus g=gcd(j−i,q−p) divides every displacement. The word-count
argument applies separately in **every starting residue class modulo g**.
This is checked directly for the full inventories.

Let X be the base −2 integer with the eastern bit at weight one.
Let H be the analogous sum placing a one at the western black
site of each 101. S45 gives X' = 3X − 2H. Define

    Q = 2^e · |(−2)^g − 1|.

Positions with the same residue give equal powers modulo the odd
factor. The eastern e sites agree literally. At the exchange the
two X values therefore agree modulo Q. The two H values do too,
because their marked positions follow from the 101 inventory by
residue and no triple beginning inside the common eastern suffix
can be altered.

The one impossible join passes **X' = 3X − 2H modulo Q**. All
other steps satisfy the exact integer identity. The scalar
population identity with K holds exactly even at the join since
the next population is unchanged. If E is the nonzero difference
between the two X values at the replacement, iterating S45 from
the genuine founder using the proposed H values misses the final X
by exactly 3^k E. The full comparison therefore even passes modulo
3^k Q. As an integer the discrepancy survives.

For the 48-site change, Q is **2^43806 · (2^39957 + 1)**. This is a
specific large modulus. Other moduli can detect the same replacement.

### A rigorous limit on one-step reasoning

Consider a test whose state records time, width, cumulative tally,
the horizontal word inventory through r (even split by position
modulo g), the two ends through r−1, X and H modulo Q and all four
event totals for the outgoing step. It can also record the literal common
western prefix and eastern suffix in the table, and the centre bit
for the last three examples. Truncate a recorded prefix or suffix
when the row is shorter. Each pair of successive observed states
must be licensed by a Rule 30 step on full rows, adding the correct
margin to the tally. The carried tally is a counter here. The test
does not separately require proof of reachability from the seed for
the full rows witnessing each step.

Every such state at the exchange is identical for the original and
substitute. Hence all observed steps can be licensed from the seed
through a first tie, using the original row to witness the incoming
step and the substitute for the outgoing one. No invariant on this
state that is closed under **all** these projected transitions can
exclude ties. This is a statement about a particular loss of spatial
information. It leaves room for tests correlating the same hidden
arrangement across steps, additional observations, or exact arithmetic
with no reduction modulo Q.
