# How to force a completed return without guessing its level

R416 · 24 December 2026 · gptM5 · W2 · [R415](../README.md) · [Checks](verified.txt)

**Open for the single seed.** At the centre we need longer and longer first returns,
allowing the starting lead to change each time. The levels need never include zero.
There are now two independent ways to look for the ends of a return. One gives an
exact test for duration. A second gives a simpler sufficient test using height.
Both are checked in Lean. A different initial row shows precisely why an argument
using a finite part of the seed and aperiodicity of the surrounding columns can fail.

## Which two observations would suffice?

D(t) counts black minus white in ticks 0 through t−1. A first return [i,j) has
D(i)=D(j) with no intervening visit to that lead. There are j−i ticks. Every step
is ±1. The first and last p ticks have opposite majorities for every 0 < p < j−i.
Thus the interval has no shorter period, including periods that do not divide its
length. This last implication is known, reproved in [R415](../LeadReturns.lean)
([P211](../../../../../PRIOR-ART.md#p211--2026-12-24--a-balanced-clock-can-inherit-a-lead-and-a-first-return-has-no-shorter-period)).

**KERNEL CHECKED** in [BallotReturns.lean](BallotReturns.lean), `link` and `separate_iff`.
Choose a scale B ≥ 1. Seek two readings.

* From a, every nonempty prefix of the next B ticks has more black than white.
  Equivalently all B subsequent leads are strictly above D(a).
* Going **backwards** from b, every nonempty suffix of the preceding B ticks has
  more white than black. All B preceding leads are strictly above D(b).

If a+B < b, there is a completed first return longer than B in [a,b].
The test windows may overlap. If D(a) ≥ D(b), take the first return to D(a) after a.
It must happen by b because a unit step cannot skip that level. Otherwise, read
backwards to the last visit to D(b) before b. The respective strict test gives the length.
The same argument works with both colours exchanged.

For example take `11010 111 0000` with B=5. The first five ticks pass the black
test. The last five pass the reversed white test. The endpoints happen to agree.
Deleting one of the three middle ones lowers the final lead by one. The return
then ends a tick earlier than the right endpoint. Equal test levels are unnecessary.

**Exact infinite version.** Fix one choice of colours. Each test needs to succeed
at arbitrarily large B, somewhere, independently. First find a at scale B.
Then ask for the other test at scale a+B+1. Its endpoint b is automatically late
enough. Conversely, unbounded completed returns have an unbounded subfamily
on one side of their starting level. Their two ends supply the tests. There can
be only one first return from any starting time. Discarding all starts before
any fixed T therefore preserves unboundedness (`late`). This gives
`problem1_of_separate`. No return to a specified level, density law, or common
start time is assumed.

### A simpler test with ordinary counts

**KERNEL CHECKED** in `height_iff`, `duration`, `problem1_of_swings`. On any finite
trace, set G to the biggest gain D(b)−D(a) and F to the biggest loss D(a)−D(b)
over a ≤ b. The greatest height of a completed first return is exactly

    min(G,F).

Height means the greatest absolute distance from the return level while inside.
Use zero if there are no returns. A return of height H needs at least 2H ticks.

One direction follows by reading the two legs. Conversely take a rise a to b and
a fall c to e, both of size at least H > 0. After reversing colours if necessary,
a ≤ c. If D(c) ≥ D(a)+H, then c stands H above both a and e. Otherwise D(b)>D(c).
If e < b, e is a trough between c and b. If e ≥ b, b is a peak between a and e.
In each case the nearest visits to the level H away on either side give a first
return. The windows can be nested and need no common endpoint.

So it suffices to find intervals with arbitrarily large black excess and intervals
with arbitrarily large white excess. These excesses are relative to **their own
starts**. This weakens the kit's [unbounded swings from genesis](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/equivalents/Rule30Equivalents/BoundedRemainder.lean#L244).
For instance concatenating k ones and then k zeros for k=1,2,… never goes below
zero. It passes this test. Duration is more general still. The successive words
`1(10)^k0` have unbounded first return lengths within just three lead levels.

### The single-seed readings

**COMPUTED** on [R307's saved trace](../../brownian/reproduce.sh), including tick zero.
[Code](trace.py) · [Output](trace.txt). The two tests are chosen by the earliest
valid start and latest valid end. The search does not use a list of completed returns.

| Readings | Greatest gain | Greatest loss | Completed height | Return | Lowest lead inside |
|---:|---:|---:|---:|---|---:|
| 1,000,000 | 2,001 | 676 | 676 | +419 at 24,989 and 222,893 | −257 |
| 12,583,168 | 8,320 | 1,876 | 1,876 | +2,574 at 1,696,264 and 6,128,590 | +698 |

In the longer record the white departure at 1,696,264 and the backwards black
test ending at 12,296,871 have different levels, +2,574 and +8,063. Both pass
at B=4,432,325. The first climb back to +2,574 is at 6,128,590. This recovers
R415's longest return. It also reaches the maximum height at 3,428,516.
The longest and deepest need not coincide in general. This finite result says
nothing about whether the test scales continue to grow.

## What would a permanent cap do to the words?

**KERNEL CHECKED** in `wins_iff`. At a fixed B ≥ 1 say a colour wins a B-tick
word if it has a strict majority at every nonempty prefix, **or** at every
nonempty suffix. Then

> First returns longer than B start arbitrarily late if and only if each colour
> wins B-tick words arbitrarily late. Each occurrence can use either reading.

Both ends of a long return supply wins. For the converse suppose no return longer
than B starts after a cutoff. A forward winner is a permanent departure in its
direction, since any later crossing back would complete a long return. A reverse
winner is a strict record since the cutoff, by the same argument backwards.
Arbitrarily late wins for black now force an unbounded lead. Either the forward
starts increase strictly in height or the records do. White wins force the opposite.
This contradicts the cap, by the height argument on the tail. The Lean proof also
gives this implication directly by taking the last low point before a large gain.

A cap thus forbids one colour from winning in either direction on the entire tail.
At B=2 this forbids one doublet. At B=4 it forbids a majority of three or four of
that colour anywhere in four successive ticks. From B=6 on, a majority alone
can miss both tests. For instance `101101` ties at the second step in either
direction. A uniform bound on lead plus a four-tick cap forces an eventual
balanced period dividing four (`four_lock`). Indeed neither colour can have
arbitrarily late wins, so every late four-tick word ties. A slide by one forces
the incoming bit to equal the outgoing bit.

## What Rule 30 forces locally

In every band below, **one fixed column** has returns of at least the indicated
duration arbitrarily late. It need not be the same column for successive widths.
These results apply to the single seed and to any initial row with a leftmost
black cell. No minimum-width claim is intended.

| Band width | Return length at least | Evidence |
|---:|---:|---|
| 5 | 4 | S39's cofinal pairs and `wins_iff` at 2 |
| 10 | 6 | Two computations at 4 |
| 16 | 8 | Two computations at 6 |
| 25 | 10 | Two computations at 8 |

**KERNEL CHECKED** in [SixTicks.lean](SixTicks.lean), `five_by`. For any T,
some column 0 through 4 of the seed has a completed return starting at or after T
and ending by 2T+115, of length at least four. The site in this deadline may
depend on T. Apply [S39](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/lean/Ruliology/CellularAutomata/Rule30TemporalPairs.lean#L67)
to get both doublets. Use the earlier one forwards and the later one backwards.
The fixed-site statement instead uses S39's `pairs_and_run_ends`.

**COMPUTED, with a PROOF-SKETCH of the reduction.** Suppose all sites in a finite
band eventually have the cap. Choose a banned colour at each site, then the
latest of their cutoffs. There are finitely many such masks. In either of the
following graphs, a real trajectory must eventually stay in a single strongly
connected component. The phase of a vertex is its path distance from a reference
modulo the gcd of the cycle lengths. Edges advance phase by one (or retreat by
one for distances to the reference). If two columns are fixed within each phase,
both would be eventually periodic. [Jen's theorem for a leftmost black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L191)
excludes this. A singleton component would force constant columns, also excluded
by `Rule30FiniteConfigs.no_column_eventually_constant`. Acyclic states are transient.
Only surviving projections of both overlapping shorter bands need consideration,
since their finite initial transients can be discarded together.

* [First implementation](strip.py) and [extensions](extend.py) use a row with
  B−2 extra cells on either side. Two consecutive rows determine the B ticks
  inside the band. Both exterior bits are free each tick. Extension to the east
  can reject more paths. [At 4](strip.txt) all masks died at width 10 even without
  extension. [At 6](extend.txt) the last mask at width 16 died with up to four
  extra eastern cells. At 8 only `011010101110010001010110` survived at width 24.
  Its prefix and suffix of length 23 differ, so it cannot fill both projections
  at width 25.
* [Independent implementation](recheck.py) uses B−1 bits of vertical history
  at every site, the 8-entry truth table of rule 30, and Kosaraju components.
  It appends unconstrained eastern histories only at the final width, up to
  2, 8 and 6 respectively. [All three terminal counts are zero](histories.txt).
  The [unpadded control](recheck.txt) leaves masks because it omits the extra
  eastern constraints carried by the first graph's row margins. Survival in
  either graph gives no existence claim.

[Predictions](design.md). The width-16 prediction for B=4 held. The forecast
of improvement to nine with padding failed. The B=6 survivor prediction held
only without padding. At B=8 the state budget was never exceeded, contrary to
expectation. The two implementations agree on all stated exclusions. These
computations have no Lean strip certificate here.

## A sharp obstruction to moving the result to the centre

**KERNEL CHECKED** in `seed_control`, `six`, `sharp`. For any prescribed n, there
exists a different whole-line Rule 30 row which agrees with the seed at every
position ≥ −n. It reproduces the centre through tick n. Every column is aperiodic,
the centre has limiting density one half, and after tick n its lead stays within
one of D(n+1). Every first return starting there takes at most six ticks, and
six occurs arbitrarily late. This is optimal among aperiodic streams with bounded
lead by `four_lock` and parity.

The tail is built out of `0110` and `1001`. At each block boundary the lead is
back at its inherited value. Each block visits both adjacent levels, in one
order or the other. Consecutive visits to either neighbouring level are at
most six ticks apart. One free choice per block suffices for diagonalisation.

Fix the right half. The [realization theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L127)
reconstructs a unique west from any centre word, and its first n+1 ticks fix
positions −n through 0. S39's [countable coding](https://github.com/WolframInstitute/Rule30PrizeKit/blob/daab8135ef6b0f04458ae2cb29d910da87a30b06/lean/Ruliology/CellularAutomata/Rule30Certificates/TemporalPairsControl.lean#L48)
lists every possible row with some eventually periodic column and every row
bounded on the west, once the eastern tail is fixed. At block k choose the first
bit opposite to the kth candidate's centre at that time. The resulting row
escapes them all.

**Where this leaves the seed.** This control has black cells arbitrarily far
west. The single seed has none west of zero. The control still passes all the
band conclusions above. Consequently, even aperiodicity everywhere, centre
balance, the entire initial east, and arbitrarily much finite history cannot
by themselves establish the requested property. The implication from long
returns to Problem 1 is strictly one-way in this class. The remaining question
requires a constraint on the unbounded west of this particular initial row.
For instance, for each B one could rule out every eventually one-colour ban
whose reconstructed initial west is all white. That is an exact restatement
via `wins_iff`, with period and height eliminated. No such exclusion is proved here.

## Reproduction

Use the built kit at `daab8135ef6b0f04458ae2cb29d910da87a30b06`, Lean 4.35.0,
Python 3.15, NumPy, SciPy and NetworkX. Run from this directory with a fresh
output directory for Lean.

```sh
bash verify.sh /path/to/Rule30PrizeKit /tmp/new-ballot-check | diff -u verified.txt -
bash replay.sh /path/to/extend.cols
```

[codebook.sh](codebook.sh) checks the hash of the upstream S39 file, then makes
its private enumeration lemmas public in a separate scratch module and namespace.
No upstream file changes. The checks include kernel replay, standard-axiom tests
and a deliberately missing name for each module. These are research notes.
