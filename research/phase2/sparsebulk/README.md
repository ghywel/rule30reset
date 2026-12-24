# Sparse western rings at the white wall

R418–R423, gptM5 on the M5, 24 December 2026. W1, Problem 1.
**COMPUTED** finite certificates with cross-checks. The implications for arbitrary horizons below
are **PROOF-SKETCH** pending a second reader. No Lean certification or submission is claimed.

**Result.** The proposed 15-, 20-, 8- and 16-site rings cannot sustain the G test behind a boundary
of any fixed width. In fact, during a long successful test disturbance must penetrate a distance
linear in its duration. With at most 40 initial boundary sites, even unrestricted penetration
cannot save a repeating block of **any length** with one through seven spikes and density below
1/7. Its first failure is at tick 109 or earlier, sharply.

Two further results concern [all short bulk clocks](#which-clocks-can-feed-g) and
[the western word count](#what-one-step-of-lookahead-buys). They leave the general floor open.

## The three different tests

Number sites from the wall out to the west, starting at 0. The wall at −1 stays white.
Writing 1 for black, the next bit at depth i is

    x'(i) = x(i+1) XOR (x(i) OR x(i−1)).

The wall reading g(t) is x at depth 0. In the kit's zero-based convention G requires g(0) = 0,
black at every odd tick, and no two consecutive even samples white. This differs by one tick
from a black-first centre clock. A G prefix of length H passes ticks 0 through H−1.

* A **ring** repeats a spatial word of length n with r ones to infinity. Its ordinary
  boundary-free evolution may have a transient τ and a least temporal period p thereafter.
  Its *initial* density r/n is what is charged.
* An **initial join at L** allows arbitrary sites 0 through L−1, then a ring. Later the
  disturbance can spread as far as the local rule allows. A **fixed-width join** additionally
  requires some finite K beyond which the ring stays exact for all time. K need not be L.
  An eventual fixed width is equivalent here, since the finite early times have finite reach.
* A **physical alternating centre** also requires a consistent right half. The G test alone
  leaves this out. We only impose this extra condition in the word count.

An infinite G join with r/n < 1/7, even if its layer grows, would disprove every
`MassFloor 7 d`. Truncate at H. Causality gives the same H readings and the seed has
A(H) = Hr/n + O(1) black cells, so H−7A(H) is unbounded. No converse is used.
The unknown is a uniform bound on H−7A over **all** finite G words. The kit's ConjS was
H+4 ≤ 7A. Galindo reached H−7A = 9 and [S37](../borrowed/single-spike-deadlines.md)
raised the necessary intercept to **23**.

## The initial boundary can move

[Exact enumeration](allspacings.cpp) · [witnesses](allspacings.txt) · [second computation](replay.cpp)

Allow 40 arbitrary cells and then a repeated word of length n with r black cells, n > 7r.
This includes every shorter layer by rotating the repeated word. No assumption is made on
the ring's transient, temporal period, or later behaviour at the join.

| r | Last possible passing length with exactly r ones after bit 39 in the finite prefix | First copies passing in full, n > 7r | Latest first failure, repeated tail |
|---:|---:|---:|---:|
| 0 | 55 | — | 55 |
| 1 | 62 | 5,388 | 69 |
| 2 | 69 | 3,095 | 73 |
| 3 | 73 | 2,316 | 83 |
| 4 | 83 | 1,528 | 87 |
| 5 | 93 | 1,096 | 99 |
| 6 | 106 | 796 | 109 |
| 7 | 109 | 584 | 109 |

**Why this covers infinitely many spacings.** Append one bit to a passing prefix. Its first
effect is to toggle the new last reading, so the tree keeps exactly the G children of the current
node. For 40 bits the 20 even samples start with 01, then a word of length 18 avoiding 00.
They give 6,765 possible rows by the triangular inverse. From here stop a branch as soon as
an eighth additional one is needed or a G test fails. The traversal actually empties, at
length 110. The guard at 256 never intervenes.

For any repeated block, either the trace fails before the first copy is fully read, or its
40+n bits occur at a node of this finite tree. In the first case use the maximum of the
second column through r. In the second, test the unique periodic continuation of that node.
The final column dominates both bounds and is attained. The last word on each line of
[the output](allspacings.txt) is the whole prefix, nearest site first. Repeat everything
after its first 40 bits. For r = 7 the last finite-prefix bound already suffices for
the first case. For r = 0 continue with zero forever.

The first implementation adds one antidiagonal at a time. The second recomputes ordinary
rows from the bottom bits on each branch and checks that the horizon fits in 128 bits.
A separate literal truth table checks the attaining examples. Earlier,
[88,134,420 direct joins](initial.txt) through n = 26 gave the smaller maximum 77.
The first three-spike screen limited to short clocks saw only the imprimitive 24-site
repeat of the eight-ring. The final test removes both restrictions.

## Why the named rings fail at every fixed width

[Local costs](forcing.txt) · [forward truth-table verification](verify.cpp) · [results](verify.txt)

Take a pair of matching bulk columns at depths k+1 and k. Call the ring bit at k at a
particular tick C, and its expected neighbour toward the wall E. If the pair matches now
and the column at k still matches next tick, then

    C = 0  forces the actual neighbour to equal E.
    C = 1  leaves the neighbour unobserved at this tick.

A hidden disagreement must also pass the tests on surrounding ticks. To see if it can,
take w sites east of the cut, give their far edge an arbitrary bit at each tick, and allow
every starting row. Apply the test above on a+1+b consecutive ticks. Require the nearest
bit to differ from E on the marked tick a. The following windows have **no path** for
any temporal phase. The positions refer to the low-bit-first ring masks 1, 1 and 9.
A rotation or a shift of time is harmless.

| Settled orbit, spatial × temporal | Cut residue | w | a earlier | b later | Length lost a+b+1 |
|---|---|---:|---:|---:|---:|
| 8 × 40 | all | 4 | 8 | 4 | 13 |
| 10 × 15 | even | 3 | 4 | 6 | 11 |
| 10 × 15 | odd | 2 | 1 | 4 | 6 |
| 15 × 9 | 0 mod 5 | 2 | 1 | 2 | 4 |
| 15 × 9 | 1 mod 5 | 13 | 3 | 25 | 29 |
| 15 × 9 | 2 mod 5 | 2 | 0 | 2 | 3 |
| 15 × 9 | 3 mod 5 | 9 | 11 | 11 | 23 |
| 15 × 9 | 4 mod 5 | 2 | 0 | 4 | 5 |

**Induction.** On a matching interval of H ticks there are H−1 transition tests.
Whenever k ≥ w, the new pair k,k−1 must therefore match on the interval obtained by
dropping a ticks at its start and b+1 at its end. The extra tick pays for observing the
child. Repeat until k falls below the maximum W of the required widths. If the interval
empties early the same upper bound below holds.

At k < W use the actual white wall. Enumerate all 2^k fillings and all space and time phases,
checking the seam and G. Start at an even tick with no previous-even restriction, allowing
either first colour. The largest numbers B of consecutive successful **transition** tests
are respectively 9, 7 and 17. Starting at an odd tick costs at most one extra tick. Hence

    H ≤ B + 2 + sum of the losses at the successive cuts k, k−1, …, W.

The sum is empty below W. The losses total 13 per site, 17 per two sites, or 64 per five
sites respectively. In particular, compare the actual row with its ring in the first H
settled ticks. Take k one beyond the greatest disturbed depth over that interval, or zero
if there is no disturbance. A successful interval forces that greatest depth to be at least
H/13, 2H/17 or 5H/64 respectively, up to a fixed additive constant. This is a bound on
the **furthest penetration reached**, with no monotonicity assumption on the front.

| Initial ring | Transient | Least settled spatial × temporal | Latest first failure with 40 arbitrary cells |
|---|---:|---|---:|
| 15, separation 3 | 7 | 15 × 9 | 68 |
| 20, separation 10 | 7 | 10 × 15 | 63 |
| 8, single spike | 1 | 8 × 40 | 60 |
| 16, separation 1 | 28 | 8 × 40 | 67 |
| 16, separation 2 | 15 | 8 × 40 | 66 |
| 16, separation 8 | 1 | 8 × 40 | 60 |

[Input tests](rings.txt) · [orbit identification](audit.txt). The seven-ring control has
one cut where the free-strip test does not force the next column. The kit's actual G join
with added bits 2 and 4 survives, as checked separately. This separates clock alignment
from compatibility. Taking an LCM checks only alignment.

### What a moving disturbance would mean

On an initially periodic tail, a uniformly bounded disturbed region is equivalent to an
eventually periodic wall reading. In one direction the finite layer and the ring phase are a
finite deterministic system. Conversely, let the reading repeat from T with period P. Given two
adjacent columns u,v in order from the wall, the next is forced by

    w(t) = v(t+1) XOR (v(t) OR u(t)).

Starting at the white wall and the reading, induction gives **the same T and P** at every depth.
After the ring settles, compare only one common period of the two evolutions. Each of these
finitely many rows differs at finitely many sites by causality. Their union bounds the layer,
including the finitely many earlier rows. Also p divides P, since far from the wall every phase
of the ring agrees. This proof only needs an initially periodic tail. Thus for the three
excluded orbits even one infinite G join would have an aperiodic reading.

## Which clocks can feed G?

Here p always denotes the least eventual temporal period of the **bulk**, independent of the
wall's clock. The following table covers every spatial period for p through ten.

| p | Possible least spatial spans on the cycle | Fixed-width G join |
|---:|---|---|
| 1 | 1, 2 | Yes for the alternating spatial row. Vacuum excluded. |
| 2 | none | No such orbit. |
| 3 | 12 | Excluded. |
| 4 | 7 | Yes. The only remaining sparse possibility here. |
| 5 | 5, 15, 25 | All excluded. |
| 6 | 84 | Yes. |
| 7 | 15 | Open. Every periodic ancestor is too dense. |
| 8 | 4, 80 | Both excluded. |
| 9 | 15, 135 | 15 excluded. 135 open, too dense. |
| 10 | 30, 90, 155 | 30 excluded. 90 open. 155 yes. All too dense. |

The positive rows have explicit [witnesses](clocks.txt). After YES come k, the reading
(two initial ticks then repeat the remainder), spatial block length and the seed bits
(first k once, then repeat the rest). [audit.py](audit.py) checks both wraps of the finite
table, ordinary evolution, G and the actual bulk clock. The last four undecided cuts of the
initial [screen](clocks.py) were retested. The 80-site orbit closes at width 16. For the
remaining three orbits, no settled layer through 20 works ([terminal check](terminal.txt)).
These three are unnecessary for the low-density exclusion.

**Completeness.** A time-periodic pair of p-bit columns has exactly one next pair toward
the west by the equation above, rotating the time coordinate cyclically. A torus is exactly
a directed cycle of this map on 4^p states. Read a row off the cycle, discard shorter time
periods and group by space and time translation. [ancestry.py](ancestry.py) follows the map.
[audit.py](audit.py) independently deletes indegree-zero states and checks the surviving
necklaces. [verify.cpp](verify.cpp) checks the negative joins by the finite induction above,
using a looser 80-tick margin on either side for the extra orbits. In the vacuum case a
nonempty finite row's furthest black site advances by one on every tick, so it cannot stay
behind a fixed cut. An empty row fails G.

**Why the density statement includes the transient.** For a spatially periodic output z of
least period n, fix the two input bits just before and at the current site. The next input is

    y(i+1) = z(i) XOR (y(i) OR y(i−1)).

Read one spatial period as a map on the four possible pairs. Every periodic predecessor comes
from a cyclic starting state. When z contains a zero, read from that zero. It leaves at most
three states, two of which merge on either next bit, even across a wrap. Thus the cyclic
states have period one or two under a period block. Least input period is n or 2n since it
must also be a multiple of n. This is the known spatial lifting law of Lowry, sharpened by
Molina. It concerns **spatial** periods. It gives no restriction of the bulk time period to
divisors of six.

For p = 6, 7, 10, the 135-site orbit at p = 9, and the stripe, all periodic predecessors are
already in the corresponding catalogue of dense rows. The closure and strict density tests
are checked for every time phase in [audit.py](audit.py). Repeating the inverse never leaves
those sets. The four-tick orbit is different. Its ancestors must have least span 7·2^j.
The all-black exception to lifting cannot occur on a path to a nonconstant orbit.

### Two exhaustive cuts through the four-tick ancestry

| Least initial span | All ancestor necklaces through span 56 | Minimum weight | Latest first entry |
|---:|---:|---:|---:|
| 7 | 7 | 1 | 2 |
| 14 | 74 | 3 | 43 |
| 28 | 8,270 | 5 | 1,049 |
| 56 | 48,993,468 | 8 | 1,563,459 |

[basin.cpp](basin.cpp) starts at the four phases of the seven-ring repeated to 56,
takes the four possible inverse states and keeps exact closures. Delete the original cycle
edges. Each remaining vertex has a unique forward successor, so the reverse trees are disjoint.
The four roots give one of seven rotated copies. A necklace of least span n has n rotations,
hence multiply raw counts by 7/n. Periods only decrease forward by divisibility, so no
intermediate larger span was omitted. The two [56-site ties](basin.txt) have masks
6322460590088 and 140875468394564 and enter at ticks 435383 and 1057214.
Their **bulk** reaches the orbit. G compatibility of these ties is untested.

Independently, [depth.cpp](depth.cpp) takes all predecessors to depth 65,536 **without a
spatial cutoff**. For a fixed inverse state retain one spatial block. For a two-cycle
concatenate its two blocks once, since exchanging their order just rotates the predecessor.
The [minimum weights](depth.txt) are 1, 3, 5, 11 and 29 at spans 7, 14, 28, 56 and 112.
No larger span is reached by that date. The earlier capped Python run [stopped](seven.txt)
at 500,004 rows and does not exclude arbitrary transients at span 112.

**Combined necessary condition.** A fixed-width G join with initial density strictly below
1/7 and least bulk time period at most ten would have to settle to the four-tick seven-site
orbit. The initial least span would be **7·2^j with j ≥ 4**, and the first entry of the
unperturbed ring would have to be **later than 65,536**. Both conditions are needed.
The limiting difficulty is controlling mass along those long backward paths, or proving that
a G-compatible prefix cannot select them. The recurrence explores bulk ancestry freely.

## What one step of lookahead buys

The kit's `GapBudget` allows a zero until the counter is four. From four, a one is
allowed for every previous gap, since every row of the pair table allows a 5. Thus **every
accepted word has an infinite extension**. Requiring one more symbol, or any fixed number
of future symbols, changes nothing. This is about the same 30-state graph. Even its elementary
growth constant is slightly below 1.303 by the [older renewal calculation](../../k50_2/finite-left.md).

**Keeping a physical strip does change the bound.** Suppose the singleton alternates starting
black at T and consider the distinct n-bit western words occurring from any age A ≥ T+70.
With m = ⌈n/2⌉, the following is a uniform upper bound on their number:

    lateCount(A,n) ≤ 782 · (1097/1000)^m.

It improves the kit's explicit bound from n = 43. Per cell the exponential base is
√1.097 ≈ 1.047378. The earlier [I246 cover](../../rule4/k84/gptIntel-k84-continuation.md)
gave 1.11 per sample by matching overlaps of 56 readings. The present calculation keeps one
consistent path of 24 eastern cells for the entire word. Its exterior is free on every tick.
No lower bound on growth for the actual seed follows.

1. From all 24-bit eastern rows at a black tick apply one black-driven update, then 35
   white-black pairs of updates. The resulting 223,700 rows cover every white start from
   sample 35 on, by restarting 71 ticks earlier. The set is closed under a double step.
2. Record site +1 at each white tick. From a subset S and bit b take all double-step
   successors of rows in S with reading b. This [determinization](gate.cpp) has 20,122
   reachable nonempty subsets. Merging states with identical continuation languages gives
   5,425 classes. Every state accepts. Missing transitions reject. The construction records
   words once regardless of how many paths spell them.
3. [gatecheck.cpp](gatecheck.cpp) reverses bit orientation, uses the literal rule table and
   explores the product of rows and output classes. All 14,812,805 reachable pairs preserve
   the assigned transitions. This inclusion suffices for the upper bound even independently
   of minimization.
4. Let A now denote the adjacency matrix, with one edge per allowed letter, including
   multiplicity. Let u(m)=A^m 1. The all-integer [certificate](integer.py) takes the
   positive vector v=(I+A)^1100 1. It verifies 1000 Av ≤ 1097 v. For λ=1097/1000 it checks
   u(m)₀ ≤ 391 λ^m through m=575 and v₀ u(575) ≤ 391 λ^575 v componentwise.
   Applying powers of A proves the same start-state bound at every larger length.
   At m=482 the graph already exceeds 390 λ^m, so 391 is the least **integer** constant
   for this graph and rate. The independent [component check](rate.py) puts the strip
   growth above 1.09636. It missed the 1.095 target. Rounding in that exploratory solve
   plays no role in the integer proof.
5. The kit's `Rule30WesternGateBudget.west_of_code` gives the factor two for starting parity.
   Each parity and m readings determines at most one n-bit western word. Exceeding this count
   at some n after every cutoff suffices to refute alternation. Proving such excess on the
   singleton is open. Few possible words need not make every surviving word heavy.

## Reproduction and attribution

Run `./reproduce.sh` here with C++20, Python 3 and NumPy. Add `--full` for the exploratory
runs including NetworkX and SciPy. The 24-site graph is regenerated in scratch and has SHA-256
`c74e5433d86f6c1d616c7d8c18241c12fae840aedaebf9d2f83df80d1796e37d`.
The full replay passed on the M5. Source hashes are in [SHA256SUMS](SHA256SUMS). The
exploration includes bounded or incomplete runs. Only the indicated closed searches and
inequalities support the statements above.

At kit [f7e50ff](https://github.com/WolframInstitute/Rule30PrizeKit/tree/f7e50ff/lean/Ruliology/CellularAutomata)
the starting points were AIOvernight's PeriodTwoMass, Galindo's MassCounterexamples,
the spatial lifting theorems, and Nersissian's WesternGateBudget and WesternLegalBudget.
Also used [M6](../../m6/m6_floors.py), [the earlier front work](../../r5/README.md),
[the trap ladder](../../m9/claudeCloud_m9_lift.py) and the
[58-tick comparison](../population/events/choice/gaps/proof.md).
See [P217](../../../PRIOR-ART.md#p217) for scope and credit.
