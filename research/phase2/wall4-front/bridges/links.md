# Linked unknowns in Rule 30

R179–R184 · 14 December 2026 · [Try nine examples](../../../../viz/walls/links.html) · [Pin the future](pins.md) · [Wall 4](README.md)

**[Could the links prohibit period two?](period-links.md)** Two columns
can detect a break even when the three cells between them stay hidden.

**[Review after N52](choice-review.md), 15 December.** The 60 patterns
below measure what is left after keeping only the triple tests. When
the same tests share their input readings, just **one** pattern remains.
If instead we hide only the centre at tick 101, ten cells vary at tick
109, including +8. Any one of those ten decides the other nine.

**Keep the relationship even when neither colour is known.** Here is a
single-seed example. Start at tick 101 and use the partial tests below
to look eight ticks ahead. All eleven sites from −3 through +7 are still
undecided. There are 60 ways to fill those eleven places under the tests.

```text
site        −3 −2 −1  0 +1 +2 +3 +4 +5 +6 +7    patterns left
before       ?  ?  ?  ?  ?  ?  ?  ?  ?  ?  ?        60
if +3 is 0   1  1  1  0  0  1  0  1  0  0  ?         2
if +3 is 1   ?  ?  ?  ?  ?  ?  1  ?  ?  ?  ?        58
```

**COMPUTED.** The real colour at +3 is white (0). Computing just that
colour settles nine more, including the centre. Only +7 remains. A black
reading would have settled no other site. This example was picked after
scoring. If we have to choose before seeing any answers, +2 gives a better
guarantee. Starting there, at most seven readings suffice for all eleven
sites. Starting at +3 can cost eight. The viewer lets you play either way.

There are two different reasons to see a `?`. We may leave holes in a
starting row and ask what follows for **every** way of filling them. Or
the starting row can be fully known, as on the single seed, and our
shortcut may have used only part of the information. Each deduction below
specifies what it assumes. A guess only tells us what follows *if it is true*.

## A pair, a chain, and a group that one reading always solves

**KERNEL CHECKED** in [Pins.lean](Pins.lean), [Links.lean](Links.lean)
and [Fanout.lean](Fanout.lean). Write 1 for black. The child is its left
parent XOR the OR of its middle and right parents. For two bits, XOR is 1
exactly when they differ. Combining several bits by XOR gives 1 for an
odd number of black cells.

Put $2h-1$ whites between $a$ and $b$. After $h$ ticks the midpoint is
$a\oplus b$. The two ends can first reach it at this tick. The western
bit flips the output whenever it flips. With that bit white, the eastern
bit travels alone through the white gap. For instance, take two gaps at
height two, with the centre bit free.

```text
site       0 1 2 3 4 5 6 7 8
start      0 0 0 0 b 0 0 0 1
tick 2         b       ¬b
```

The answers are always opposite. Changing the left endpoint to 1 makes
them match. Both colours are attainable either way. Enlarge both gaps and
the distance between the answers grows to $2h$, with the same proof.

**A chain.** With endpoints $a_0,\ldots,a_n$ and known midpoint colours
$p_i$, use $a_{i+1}=a_i\oplus p_i$ in either direction. Each white
midpoint says to keep the colour, each black one to flip. With only the
gap conditions and midpoint readings there are exactly two complementary
endpoint assignments. Supply **any one endpoint** and all the others
follow. Forget a midpoint and the two pieces are free to flip separately.
Heights can differ if each gap is read at its own meeting time.

There is also a relation that cannot be reduced to pairwise tests on
the observed cells. Observe just the outer two endpoints and all the
midpoints. Then

$$a_0\oplus p_0\oplus\cdots\oplus p_{n-1}\oplus a_n=0.$$

Every pattern satisfying this equation occurs on a physical row. Choose
the first endpoint and work along the chain. Consequently **every proper
subset admits every pattern**. If all heights equal $h$, add $2h$ whites
at either end. The two outward moving copies then put all $n+2$ readings
on one future row, at sites $-h,h,3h,\ldots,(2n+1)h$. This is the
[earlier chain argument](pin-scanner.md) with necessity and sufficiency
checked in Lean (`possible`, `missing`, `either_endpoint`, `one_row`).

**A group needing no midpoint readings.** Put 30 whites before one free
bit $b$ at −1, then an alternating stripe starting black from 0 to 14.
Everything else is free. Fifteen ticks later only two patterns can occur
on these five sites.

| Hidden bit | −16 | +11 | +12 | +13 | +14 |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 1 | 1 | 1 |
| 1 | 1 | 0 | 0 | 0 | 0 |

Read **any** of the five to settle all five. At $t=2^k-1$ ticks a stripe
of length $t$ after the free bit, with $2t$ initial whites before it,
gives $k+1$ linked sites. The [stripe proof](fanout.md) also gives a
second family with two free bits $b,u$ and arbitrarily many repetitions
of $u,bu,b$. A black product site forces both bits black. A white one
leaves three options. This is a way of joining groups conditionally.

**How far?** With only independent initial holes and fixed cells, two
variable outputs more than $2t$ apart at tick $t$ have disjoint input
intervals. Splice two fillings to obtain any pair of answers (`splice`).
The stripe reaches this bound exactly. A chain can carry an inference
much farther because we also know each intervening midpoint. Learning
one bit changes our information about the common history. Rule 30 still
moves information at most one site per tick.

## Four unknowns on the seed that pairwise matching misses

**COMPUTED.** At tick 259, using 13 bits per test from tick 251, call
sites +218 through +221 $A,B,C,D$ from west to east. The surviving
patterns are `1000`, `0100`, `1011` and `1110`. No pair has fixed XOR.
The two overlapping tests (masks 166 and 75) say

$$A=(\neg B)\lor C,\qquad D=(\neg B)\land C.$$

The two middle bits are free. Each individual triple has no constant
nontrivial parity. But XORing the OR and AND of two bits gives their XOR,
so **the four bits always have odd parity**.

$$A\oplus B\oplus C\oplus D=1.$$

Any three determine the fourth. In fact the middle two already determine
both outer bits. A proposed `0001` passes the parity test but violates
the gates. Keep those gates when adding new evidence.

There is a limit to the idea of solving everything from one reading.
If **both** colours of a single site always settle every target, at most
two target patterns can exist. All varying targets must match or oppose
that site. For more complicated dependencies the outcome matters.
[Two one-tick families](conditional.md) show how far this can go, even
when no pair has fixed XOR. One family has exactly one white among $N$
unknown children. Finding it settles everything. Yet as many as $N-1$
child readings may be needed to find it. Allow probes in the parent and
binary search takes just $\lceil\log_2 N\rceil$ in the worst case.

## How much information did this save on the single seed?

**COMPUTED by gptM5 on the M5.** Start once at each age $a=64,\ldots,319$.
Look eight ticks ahead on the interior $[8-a,a-8]$. These are 256 separate
problems with 94,208 output sites in total. Solve each row on its own.
Overlapping real seed histories are never used to answer another problem.

Each output has 17 possible ancestors. Three adjacent outputs have 19
between them. At each position keep just the western $w$ of these bits,
try every filling of the rest, and record the possible output triples.
Mask bit $a+2b+4c$ means triple $abc$ is allowed, west first. At the last
two positions use the single-site projections. Join the tests by requiring
that adjacent triples agree on the two sites they share. See [the first
experiment](pins.md) and [the code](compose_pins.py).

Every real answer survives. Different tests may have used incompatible
fillings of omitted inputs. The surviving words are therefore a **superset**
of the physical answers. Only the masks and supplied colours are available
to the deduction procedure. It cannot recombine the underlying input
windows or look up other facts about the seed. A reading supplies one
true output bit. A direct calculation of its 17-bit cone is one way to
obtain it.

| Bits per test | Unknown sites | Equal pairs | Opposite pairs | Groups | Independent bits for XOR | Extra parity laws |
|---:|---:|---:|---:|---:|---:|---:|
| 9  | 89,134 | 156 | 266 | 88,712 | 88,712 | 0 |
| 11 | 42,177 | 2,913 | 2,524 | 36,995 | 36,428 | 121 |
| 13 | 4,437 | 544 | 452 | 3,542 | 3,521 | 2 |
| 15 | 77 | 0 | 0 | 77 | 77 | 0 |

Pairs are unordered and involve only unknown sites. A group includes
every site with a fixed XOR to its representative, including singletons.
The XOR column gives the readings sufficient using all parity equations
alone. Extra laws are independent equations beyond those generated by
individual triples *after* removing every locally allowed pattern that
cannot extend to a whole word. The 121 and 2 are included in the savings.
Even at width 11 the largest group has only three sites and the greatest
fixed-XOR distance is three. The nine extra deductions at tick 109 really
do use more than pair links.

| Bits per test | Minimum fixed | Adaptive worst case | Used on seed | Verify given answer |
|---:|---:|---:|---:|---:|
| 9  | 87,759 | 83,387 | — | 63,896 |
| 11 | 35,110 | 31,257 | 28,730 | 22,532 |
| 13 | 3,455 | 3,353 | 3,295 | 3,016 |
| 15 | 69 | 67 | 66 | 57 |

* **Fixed** chooses all positions before receiving any colours.
* **Adaptive** minimizes the worst possible number over all allowed
  answers. **Used** follows such a policy on actual colours. Within
  each independent piece, prefer the most even split among optimal
  questions, then the westernmost. The width-nine run measured only
  the guarantee. Each choice precedes access to the selected answer.
* **Verify** counts the smallest set that would single out an answer if
  we already knew which word to certify. It can be useful to check a
  forecast. It is unavailable as a plan for discovering the answer.
  If a proposed word is allowed and all its certificate readings agree,
  every cell of it is certified. A mismatch rejects it immediately.

At width 13 the adaptive policy supplied 3,295 of 4,437 unknown colours.
The other **1,142 (25.7%)** followed logically. For comparison, solving one
cell per group saves 895, using all parity saves 916, and an optimal fixed
plan saves 982. These savings are successive totals. This experiment
charges one unit per reading and nothing for building the masks, choosing
questions or propagating the answers. A [direct lookup](jump.py) can
already be cheaper at this fixed depth. No running-time improvement for
the centre or asymptotic frequency of long links follows.

## How to calculate with the question marks

**PROOF-SKETCH.** All claims in this section refer to one nonempty set of
words described by overlapping triple tests. The algorithms work for any
such tests. They do not require a statistical model of Rule 30.

### Exact deductions after any combination of readings

Scan left to right, remembering just the last two bits. Each permitted
triple $abc$ gives an arrow $ab\to bc$ labelled $c$. Begin by emitting the
first two bits. Delete arrows that cannot be reached from the start or
cannot reach the end. A full path spells exactly one allowed word.

To add a reading or a guess, remove arrows at that site bearing the
wrong colour and trim again. No path means contradiction. A site with
one surviving colour is forced. With two colours, each has a complete
witness. Thus this simple pass extracts **everything determined** by the
masks and those readings. Several supplied bits can be handled in one
pass. Pairwise implications alone need not do this.

To answer *every* single-site question together, keep at each state the
union of all earlier site-colour pairs seen on paths reaching it. Scan
backwards for the corresponding later pairs. At each arrow combine
the two lists with its own label. Take the union over all arrows for
a given observation. This produces exactly the colours compatible with
it, because any prefix and suffix through that arrow can be joined.
[links.py](links.py) stores these lists as bit sets. It uses a constant
number of states per layer, though the complete answer table can take
quadratic space.

### Exact parity without listing the possible rows

Choose a reference word $r$ and form a basis for the span over the
two-element field of all differences $x\oplus r$ of accepted words.
One can do this with one representative prefix per reachable state.
Whenever two prefixes reach the same state, keep one and add their XOR
to the basis, padding by zeros on the right. Compare representatives
at the finish too. Every such difference is valid because the prefixes
can share a suffix. Conversely, replace the prefix of any path by the
chosen one at each successive layer. XORing the changes telescopes to
$x\oplus r$. Thus the basis spans exactly the required differences.

Write the basis vectors as rows of a matrix. The column at a site describes
how its colour can change.

* A zero column is already fixed.
* Identical nonzero columns mean the two sites always flip together.
  Their colours in $r$ give the sign of that link, equal or opposite.
* A set of columns XORs to zero exactly when the corresponding bits
  have constant parity. Read its value from $r$.

If the rank is $d$, reading $d$ independent columns fixes every colour.
The span can include differences that no actual pair realizes. That is
why keeping the original paths as well as the basis can save readings.

### Why one extra product per shared pair recovers all parity laws

Merely collecting linear equations on individual triples misses the
tick 259 example. There is a complete local repair. Give each overlapping
pair $s,t$ one extra variable representing $st$. Collect **all** local
linear equalities valid on each trimmed triple with its neighbouring
products evaluated. Eliminate the product variables. This recovers every
global parity equation on the original sites.

To see this, pick any sum of site bits with fixed final XOR. At a given
layer, its accumulated XOR on the prefix depends only on the two-bit
state. Otherwise two prefixes to the same state could be followed by
the same suffix and give different totals. Any function of the two
bits has the form

$$c\oplus \alpha s\oplus\beta t\oplus\gamma st.$$

Fill inaccessible states arbitrarily. Start with potential zero and
use the constant target parity as the last potential. For each triple
the XOR of incoming potential, outgoing potential and the selected
contribution of the emitted bit is zero. These are local linear
equalities in the enlarged variables. The first two letters are covered
by the first triple, or equivalently by padding with two fixed zeros.
Sum along the row. Every intermediate potential cancels, leaving
exactly the chosen parity equation. Conversely every equation obtained
this way holds on every path. In the four-cell example the shared
product is $BC$. It appears in both gates and cancels when they are
XORed. The program uses the path basis above, independently of this
argument.

## Choosing where to look

**PROOF-SKETCH.** A fixed set of readings must distinguish every two
different paths. For each proposed selection so far, store the unordered
pairs of different states reached by different prefixes that still
agree on every selected bit. Try reading and skipping the next bit.
Extend the pairs in every possible way, also allowing identical prefixes
to diverge. A read discards extensions with different new colours.
If distinct undistinguished prefixes ever reach the same state, reject
that selection. No later question can distinguish them on a shared
suffix. The final set of pairs must be empty. There are just six
unordered pairs of four states, hence at most 64 sets at each layer.
Keep a cheapest selection per set. The verifier uses the same idea with
one fixed reference path and a set of competing states.

For adaptive readings let $D(S)$ denote the smallest worst-case cost for
a set of surviving words $S$. A singleton costs zero. Otherwise, take the
minimum over positions still admitting both colours.

$$D(S)=1+\min_j\max_{b\in\{0,1\}}D(\{x\in S:x_j=b\}).$$

At seed tick 92 the three sites −15 through −13 admit `000`, `010`,
`001` and `101`. Every site is the only difference for some pair, so
a fixed list needs all three. Ask −13 first. If white ask −14, if black
ask −15. Two readings always suffice.

[probes.py](probes.py), [adversary.py](adversary.py) and [cuts.py](cuts.py)
speed up this exact recursion.

1. Split where each crossing triple permits every combination of its
   left and right projections. For a Cartesian product, optimal costs
   add. An adversary on the queried side can keep the remaining cost
   there from dropping by more than one. Solving the sides in succession
   attains the sum.
2. Bound the cost above by the fixed optimum, below by the bits needed
   to count the options and by disjoint edits. If one allowed word has
   $k$ alternatives whose sets of changed positions are pairwise disjoint,
   its path through any decision tree must read at least $k$ positions.
   To maximize this bound, track a base path and alternative states.
   At each position allow at most one alternative to differ from the
   base, possibly starting a new alternative. Retire an alternative when
   it rejoins the base, following the base from then on. This cannot hurt
   disjointness. Two live alternatives cannot have the same non-base state
   because that would share a changed bit in the last two positions.
3. At a harder cut remove the two crossing triples to get an upper bound.
   For lower bounds restrict the last western pair and first eastern
   pair to sets whose every combination satisfies both triples. Each
   resulting independent product sits inside the real possibilities.
   Use these bounds to avoid unnecessary branches and solve the remaining
   choices by the recurrence. If all else fails the recurrence is finite
   but can be expensive. One reading may still leave its neighbours coupled.

[Conditional deductions](conditional.md) gives an alternative with a
cubic time bound if one probe may reveal two adjacent sites. It bounds
the individual query cost within a factor of two.

## Replay and scope

Use Python 3.10+ with NumPy for the tables and Lean 4.35.0 for the proofs.
Run from this directory. An empty temporary directory keeps Lean's output
apart from the sources.

```sh
python3 -B link_controls.py
python3 -B links.py
python3 -B -c 'import adversary as a; a.validations()'
python3 -B cuts.py
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for name in Pins Links Fanout; do
  lean -o "$out/$name.olean" "$name.lean" && leanchecker "$name" || exit 1
done
```

The mask checks use all 65,536 pairs of masks and 1,728 triples from a
12-mask set. Compare against explicit completions, all candidate fixed
subsets and direct adaptive recursion. The cut solver adds 128 systems
of seven masks. The physical controls try all assignments for both
one-tick constructions through $m=8$ and both stripe clocks through
$k=9$, leaving the exterior free. Lean and `leanchecker` replayed the
physical chain and stripe statements with only standard axioms. The
shorter stripe clock and the general algorithms are hand arguments
pending another worker's read. [P131–132](../../../../PRIOR-ART.md)
record sources. No priority or prize claim.
