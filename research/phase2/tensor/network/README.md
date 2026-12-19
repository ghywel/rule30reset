# The parity network across all periods

19 December 2026 · R281–R283 · gptM5 · [Checks and reproduction](checks.md) · [Earlier block](../growth/README.md)

**When can a lossless report look periodic?** If the same clock phase demands two
different bits, it fails. The interesting case is when no pair of readings by itself
settles the matter. Equal records on different phases can pass a constraint along
until it contradicts another one. This actually happens on the single seed.

At any fixed depth there is one finite graph that answers the question for **all**
periods and all starting dates. Its edges have a precise interpretation as sensitivity
to physical flips arbitrarily far east. We can prove that an edge to the opposite
record survives under a centre clock and logarithmic memory. For memory back to birth,
we have the criterion, new sources of witnesses and a barrier to transferring them.

## The smallest example here that needs three links

Write C, W and E for the centre and its western and eastern neighbours. At a
white centre the next centre is W XOR E. Knowing it can leave two possible pairs.
A depth D observer reports one bit F of this list, in order,

    E(t), W(t), x(t−1,−2), x(t−2,−3), …, x(t−D+1,−D).

It is one fixed function. Require [S49 lossless recovery](../growth/README.md) on
all full histories given the centre trace and the startup W readings. The output
word keeps one place per tick. Black dates can have arbitrary output. A white
date can be replaced when the past already determines W. More precisely, the
decoder knows the next centre and the triangle x(t−s,−d) for 0 ≤ d ≤ s ≤ M(t).
A white date still ambiguous with this information is **compulsory**. For such a
date with M(t) ≥ D−1, losslessness forces F to give opposite bits on the record
and its bitwise complement. This is [Full.dualAtOpen](../growth/Parity.lean).
A function obeying this rule on every record always suffices for recovery.

Take ticks **7 to 76** inclusive, with the whole available past M(t)=t. Try a
five-tick report. Compare these six **compulsory** readings in the following order.
A launch repeats the indicated word from site +1, then flips the given site at birth.
It keeps the seed centre through t and first changes it at t+1. This certifies that
the reading is needed by [the first-error test](../growth/arrivals.md).

| Tick | Phase mod 5 | Depth 6 | Next bit | Launch | Flip |
|---:|---:|---|---|---|---:|
| 7 | 2 | 0110100 | 0 | 0 | +4 |
| 17 | 2 | 0011010 | 1 | 0 | +6 |
| 43 | 3 | 0011010 | 1 | 0 | +10 |
| 68 | 3 | 0011001 | 1 | 010101001000110010110100 | +14 |
| 76 | 1 | 0011001 | 0 | 0 | +21 |
| 21 | 1 | 1001011 | 0 | 010100 | +9 |

Read down the table. The five links alternate between **same phase** and **same
record**. Therefore all six outputs must agree. But the first and last records are
opposites. Truncating them to any positive depth below six preserves every link
and the clash. Three same-phase links are genuinely necessary at depth six. Even
including every possibly compulsory reading from a shorter nine-tick check gives
no shorter path ([finite check](six.py)).

The seventh bit breaks the 68–76 link and removes the opposite relation at
the ends. A different obstruction survives if we insist on keeping all white dates.

| Depth | Can the report repeat every five ticks on this window? |
|---|---|
| 1 through 6 | Impossible even with every justified replacement. |
| 7 | Exactly one white replacement suffices. The only single choices are **25 or 36**. Either takes four ticks to justify. |
| 8 | All 32 white readings can be kept. |

At depth seven the two following chains would each equate opposite ends. Each
starts with a same-phase link, then alternates with identical records.

    10 — 25 — 36 — 31 — 43 — 68
    59 — 14 — 40 — 25 — 36 — 61

The inputs at 68 and 61 require opposite outputs on their complements by the
six-tick recovery test. This applies even to a settled date when more history
is available. All six dates of the first chain remain ambiguous at lookback three.
A single replacement must cut both chains. Their intersection is exactly {25,36}.
The common depth-seven record is 01001011. At depth eight the two records are
010010110 and 010010111. [Six.lean](Six.lean) checks the lower bounds and
constructs all three fits using **10001** indexed from tick zero. The two depth-seven
fits use different observers. For a one-replacement fit the clock is unique up to
inverting all bits. Indeed 17, 31 and 43 equate phases 2, 1 and 3. Dates 14 and
40 equate 4 and 0, and 10 and 68 force 0 opposite 3. This last observation is by hand.

These are statements about a **report** on seventy ticks. They exclude no eventual
period of the seed centre.

## One graph for arbitrarily late readings

Fix D and any set S of compulsory dates with sufficient lookback. Keep both
orientations of each record. Join r to s if, for **every** modulus p ≥ 1 and
cutoff N, two dates in S at or after N show r and s on the same phase modulo p.
Dates and phase may depend on p and N. Call this a persistent edge.

1. **Stabilization.** Every missing edge has a particular modulus and cutoff
   witnessing its absence. Multiply the finitely many moduli and take the largest
   cutoff, using 1 and 0 for empty lists. The ordinary same-phase graph there
   consists of exactly the persistent edges. All multiples and later cutoffs give
   the same graph. This works simultaneously for all observers. It gives no
   effective value of the modulus from a finite sample. [Universal.lean](Universal.lean)
2. **Fixed observer.** Copy each edge to the complements of both ends, then allow
   paths. The copy is a forced equality, even if the corresponding dates never
   occur. A periodic filling on some tail by some lossless F exists **if and only
   if no record is connected to its complement**. Necessity follows by propagating
   equalities. For sufficiency pair the components exchanged by complementation,
   colour one zero and the other one, then read each occupied phase. Empty phases
   are free. [Chain.lean](Chain.lean)
3. **Short witness.** A shortest path over all conflicting endpoint pairs has
   at most 2^D edges. Repeating a vertex permits deletion, while meeting an
   earlier opposite pair already gives a shorter contradiction. Only 2^D pairs
   are available. The length bound is by hand and independent of any period.
4. **Changing observer.** Allow F itself to depend on the clock phase. Now
   a **single literal persistent edge** from a record to its complement is the
   exact obstruction. Otherwise, at the stabilizing clock, orient the record
   pairs independently in each phase so all compulsory outputs there are zero.
   [Scheduled.lean](Scheduled.lean)

The six compulsory dates demonstrate why identifying records across phases matters.
For a physical claim at full memory we must show persistence in this graph.
An indefinitely increasing list of excluded periods at **one** cutoff would still
allow a later start.

## What can force an edge?

**Assume an eventually periodic centre.** For any fixed positive D and
D−1 ≤ M(t) ≤ 4⌊log₂ t⌋ + A, there is **one specific pair** r and its complement
joined persistently. As usual ignore initial dates with insufficient history. The
pair may depend on D and the memory rule. Take a common multiple of the proposed
clock and the centre period. The [seven-cell count and moving left edge](../s49/release/revision/FourLog.lean)
force two same-phase starts with the same long western prefix and a first
difference beyond the required lookbacks. Both dates see the same patch and opposite
records. Both are compulsory. Apply this argument at the stabilizing modulus
and cutoff. [Direct.lean](Direct.lean) proves this, and even rules out a schedule
choosing a different positive depth **and** a different lossless F on each phase.
A separate output period can be incorporated by a common multiple.

Two consequences by hand strengthen the quantifiers.

* **One infinite sequence of compatible prefixes.** At stage n ≥ 1 use depth n,
  lookback 4⌊log₂ t⌋+n, modulus n! and cutoff n. Choose a witnessing pair.
  Thin to a subsequence with each finite prefix of the first record eventually
  fixed, using the finite alphabet. The other prefixes are their complements.
  For any fixed depth, additive constant, modulus and cutoff, arbitrarily late
  stages meet all four requirements. Ambiguity survives every reduction of the
  lookback. Thus one infinite sequence and its complement work at every finite
  scale. This does not put an infinite record on any one date.
* **Spikes.** The same fixed-pair conclusion for a given D and M ≥ D−1 holds when
  the upper average of (M(t)−4⌊log₂ t⌋−A)₊ over all dates is below one. If some
  modulus and cutoff lack an opposite pair, take a common period P with the
  centre beyond both transients. Use [R277's counting argument](../growth/README.md).
  Of starts s in [A₀,B), call a start good if M(s+i) ≤ i for n ≤ i < B.
  At most PK are good, since two with common phase and n-bit startup give exactly
  the forbidden pair at their first split. Here K bounds the startup words per
  phase. Charge every other start to one violation, at most (M(t)−n)₊ per date.
  The same peak bound gives y ≤ A₀+PK+n+S(y) for some B ≤ y ≤ 2B, with S the sum
  of charges. Choose n just above the free allowance through 2B in multiples of
  1564, so K=o(B). This forces upper average at least one. Stabilize as before.

**Memory since birth.** Here there is an unconditional physical equivalence.
For each modulus, find one phase on which the two specified records can each
be the type of the first centre error from an eastern edit arbitrarily late.
Finite pigeonholing gives the shared phase. Equivalently, arbitrarily distant
individual eastern switches can toggle each of these first-error events on a
suitably prepared launch. For one event a single companion agreeing with the
seed centre forever suffices at all distances. Preparation can be confined to
finitely many sites strictly farther east than the switch. The two events may
use different companions. [Physical.lean](Physical.lean) and
[the switch proof](companions.md) make the quantifiers precise.

## Where the argument stops

* [Companions](companions.md) can be found by running the seed backwards.
  [Nineteen backgrounds](checks.md) substantially improve the finite bounds.
  Coalescence with the entire seed row is stronger than following its centre.
  Neither finite enumeration nor compactness proves infinitely many switches
  without preparation.
* [One-sided switches](switches.md) give a smaller sufficient test. In that
  graph, a directed cycle always contains a reciprocal pair. Avoiding one forces
  starts without short outgoing switches and a rank constraint. The needed supply
  of short switches on the seed remains unproved.
* [Forbidden words](cuts.md) isolate the difficulty in restarting an eastern
  alternative. Under both clocks, arbitrarily long alternatives can work on
  suffixes yet fail when one earlier tick is restored. The obstruction may begin
  in the transient or drift arbitrarily late. A two-sided limiting history loses
  precisely this requirement to reach back to the real launch.

The missing dynamical statement is now specific. For every modulus, force a shared
phase for the selected first-error types on each edge of one complementary path,
with unbounded arrival times. No uniform bound on their spacing is needed.
