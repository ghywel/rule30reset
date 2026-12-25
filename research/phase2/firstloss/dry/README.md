# Reset dates at both edges of Rule 30

R434–R436 · 25 December 2026 · Wall 3 · research for Problem 1

A **reset** is a run of 1, 4, 7, … black cells bounded by white cells.
An inverse scan that passes it and the next cell has lost its dependence on its
incoming pair of bits. The shortest examples are `010` and `011110`.

Call a date **wet** when at least one allowed reset occurs beyond every
spatial cutoff. Otherwise the date is **dry**. For an infinite family,
the length of the reset may depend on the cutoff.

There are two different questions here. Does a **whole infinite tail** eventually
lack both short words on a particular date? Can a **specified finite interval**
between two permanent whites lack every reset at a particular clock phase?
The first question admits a stronger density estimate. The second admits a
new spacing law. Neither estimate certifies an arbitrary prescribed tick.

| Result | Evidence |
|---|---|
| In any N dates of Cappallo's stream, the number D of dates eventually missing both short words satisfies **10D ≤ N+45**. For dates eventually missing every reset, **10D ≤ N+42**. | Two exact finite computations and the [counting argument](#counting-mixed-schedules). No Lean proof of the new constants. |
| Any finite short-word dry schedule on a recurrent strip with a black left edge occurs as a subset of a right-frame schedule. Hence the first bound also applies on the **west**, with no exceptional recurrent phases. | [Core Lean transfer](WestTransfer.lean). The unconditional kernel instance uses Cappallo's existing **7D ≤ 2N+16**. |
| Every finite-horizon right-stream bound transfers to a **single finite width** working for all odd periodic edge bands. Its cost for k successive layers of the actual greedy inverse scanner is at most k times the one-layer cost. | [Core Lean](WestTransfer.lean), `uniform_transfer`, `schedule_bound_of`, `capacity_bound_of`. |
| On sufficiently wide periodic odd bands, **at least one in every 45 starting phases supports eleven successive greedy inverse steps**. The width is not explicit. | [Core Lean implication](Restart.lean), assuming the [computed bound on dry chains](#eleven-layers-within-45-phases). |
| At a first loss, in any three consecutive pairs of opposite phases **at least two pairs** show an isolated black by wheel a+8, inside the first white interval. Any two consecutive pairs give one by a+7. | [Core Lean](PairedSpacing.lean), `paired_spacing`, `two_of_three`, `after_double_miss`. |

## Counting mixed schedules

In a right-moving frame the next row has
`y[i+2] = x[i+2] xor (x[i+1] or x[i])`. Its first two bits can be arbitrary.
Every row must lack an eventually periodic spatial tail. This is exactly
[Cappallo's hypothesis](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d73094/lean/Ruliology/CellularAutomata/Rule30ResetDensityCore.lean).
It excludes ordinary finite rows with an infinite white exterior.

1. Mark a date by 1 when it must be dry. A 0 leaves the date unrestricted.
   On the common late spatial tail, track the preceding run of ones. For the
   two short words use 0,1,2,3,4,≥5 and reject a zero from 1 or 4. For **all**
   resets count modulo three and reject a zero from 1. Zero length and a positive
   multiple of three have identical continuations. This needs three live states.
   With a rejecting sink that is four total. One can begin after the first
   late zero, which exists by nonperiodicity.
2. Each vertex carries a row language with at most one outgoing edge per
   letter. To append a date, remember the last two parent bits by whether
   the trailing zero count is 0, 1 or ≥2. Given the child bit, the parent bit
   is unique. Follow its edge, update the carry and, when required, the
   child's run counter. This is the spatial product of
   [Cappallo](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491).
3. Keep only edges internal to strongly connected components with a vertex
   having **two internal letters**. Any infinite walk in a finite graph
   eventually stays in one component. If that component has no such branch,
   its tail runs around a deterministic cycle. So a nonperiodic witness survives
   every trim. Empty output is a sound exclusion. A surviving finite prefix
   supplies no general infinite-time witness.
4. Start the score at zero. A dry date adds nine and an unrestricted one
   subtracts one. As soon as the score returns to zero, cut the block and
   restart. A leading unrestricted date can be dropped on its own. Completed
   blocks therefore contribute at most zero to **10D − N**. An unfinished block
   has *all* prefix scores strictly positive. It suffices to branch on both
   letters while the score stays positive and the spatial graph is nonempty.
   This is why testing two repeating patterns alone cannot prove a density bound.
5. Both searches exhausted this tree. No positive prefix reached length 60.
   At most six dry marks fit before a restart. The largest scores were 45
   and 42. These bound the single unfinished block, proving the displayed
   inequalities subject to the finite checks. Another consequence is that
   **each starting date** has some initial block of length at most 60 with
   dry fraction at most 1/10. There is no claim that every 60 dates have at
   most six dry marks.

| Required absence | Positive-tree extensions | Largest trimmed graph | Last surviving length | Maximum score |
|---|---:|---:|---:|---:|
| 010 and 011110 | 83,070 | 428,881 | 59 | 45 |
| All lengths 1 mod 3 | 54,613 | 261,190 | 59 | 42 |

[Raw counts](census.txt). [First implementation](density.cpp) branches one date
at a time, with [Tarjan components](spatial.cpp). The reported run uses no
minimization. [Independent replay](audit.cpp) branches by the distance to the
next required dry date, uses parent letters, counts trailing zeros, generates
only states reachable after a child zero, and uses two stacks for components.
Both agree on **all 59 level counts** for both languages. The two programs
stop with an explicit failure if a search cap is encountered.

### The offsets 45 and 42 are sharp at this slope

**COMPUTED witnesses with a proof sketch.** Encode any non-eventually-periodic
binary sequence using equal-length tiles A = XY and B = YX. For instance,
use B at square indices and A elsewhere. In each line below the first
letters of A and B differ, so reading the first letter of each tile
recovers the nonperiodic selector. Start a right-moving stream from this
row and choose zeros for the two free child bits at each step.

| Test | X | Y | Dry dates from zero |
|---|---|---|---|
| Short | `0000000001110001111111` | `10110001111111` | 0, 4, 6, 8, 12, 14 |
| All | `011000000` | `11000000011000000` | 0, 2, 5, 7, 13, 17 |

[Direct verification](tight.py) uses the rule on every concatenation
of three tiles in the first case, four in the second. It discards the
first two cells per step. This leaves at least two whole tiles because
the input lengths are 108 and 104, and the horizons are 14 and 17.
At each marked date every intact tile contains a zero. Therefore any
closed run located sufficiently far down the row is contained in one
tile or two neighbours, and all such pairs are covered. No forbidden
run occurs. A periodic child would imply a periodic parent by the
two-bit carry argument, so the entire stream is admissible. The six
dates give scores 60−15 = 45 and 60−18 = 42. This proves sharpness
of the additive terms **at slope 1/10 only**. Neither construction
guarantees a seventh visit.

[Restart.lean](Restart.lean) isolates the remaining formal task as
`PrefixTest 10 60 45`. For each right stream and starting date,
a score-positive prefix through length at most 60 must have length
below 60 and score at most 45. The restart induction, western
application and nine-layer conclusion are kernel checked **assuming**
that finite-horizon test. The graph search supplies it externally.

### The proposed periodic examples

Here time zero is the first required date. The number in parentheses counts
dates including that one. All figures below refer to the disappearance of
branching components, irrespective of how many deterministic cycles remain.

| Repeated schedule | Short words | All resets |
|---|---:|---:|
| 100 | 15 (16) | 12 (13) |
| 1100000 | 8 (9) | 8 (9) |
| 1001000 | 14 (15) | 14 (15) |
| 1000 | 20 (21) | 20 (21) |
| 10000 | 20 (21) | 20 (21) |

Every `11 0^g 11` for **0 ≤ g ≤ 28** collapses in both tests.
The intermediate word `10010001001` retains branching. Trimming away
deterministic components before minimization leaves 63 and 56 states
respectively, or 69 and 62 without minimization. The state counts depend
on what the graph is asked to retain. [Schedule results](schedules.txt)

## Why this reaches the western wheels

A western row runs in the other direction. Simply reflecting it would reverse
the direction of an infinite path. Taking a limit of longer and longer
reversed strings can even give a periodic tail when the original has rare,
widely spaced changes. [WestTransfer.lean](WestTransfer.lean) avoids that loss.

1. By the kit's [recurrent_edge_no_periodic_tail](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d73094/lean/Ruliology/CellularAutomata/Rule30DrivenEdgeRepetition.lean#L520-L538)
   every row of a pointed recurrent strip is spatially nonperiodic, even after
   deleting any finite prefix. Its prefix clocks give the required returns.
2. Fix a horizon H and a window width. Arbitrarily far down a nonperiodic
   row, one long context occurs three times, with different letters immediately
   before the latter two copies. Otherwise every sufficiently late context
   determines its preceding letter. Two equal contexts among a bounded number
   of consecutive positions then agree back to a fixed threshold. Choose them
   beyond a failure of every possible short period to obtain a contradiction.
3. From the shared context, there are two return paths reading backwards,
   of lengths m and n. Repeat one n times or the other m times. Both blocks
   have length mn and their first bits differ. Choose successive blocks by
   the bits of the original nonperiodic row. Every short window remains legal
   even over joins. Reading the first bit of each block recovers the choice
   sequence up to complement, so the new row cannot become periodic.
4. The right-frame evolution preserves nonperiodicity. A periodic child
   tail would force a periodic parent by a repeated two-bit carry at equal
   child phases. The identity for the two frames at date t is
   `z[t,i−k] = d[j+k+2t,s+t]` on each copied window. The **2t** shift
   accounts for the two moving origins. Both short words are palindromes.
   Taking the initial context long enough for H updates transfers every
   requested short-word dry date simultaneously. The witness stream can
   depend on H. The infinite family is treated separately below.
5. By finite-prefix compactness, a fixed H and any fixed omission lo have a
   common band end B for all periodic odd bands, independent of their clock.
   Otherwise take a limit of ever wider counterexamples. Each finite prefix
   returns, so step 4 applies. Every date wet in its witness has a finite
   complete reset past lo in the limit. Finitely many such witnesses fit
   together in a sufficiently close counterexample, a contradiction.
6. For k inverse layers choose a deeper band for each extra layer. At a
   successful first cut the greedy scanner leaves at least the entire band
   needed by the remaining layers. Phase rotation preserves the cycle.
   A union bound now costs at most k copies of the one-layer failure count.
   No independence assumption enters.

### Carrying whole runs through the inverse scanner

Counting failed layers separately loses the order of the dates. We can keep it.
In the compactness argument, after obtaining the right stream, first find a
finite interval containing a complete short reset on **every** wet date of
the witness. Repeat beyond this interval, k times in all. There are only N
dates. Thus one sufficiently close finite band has the same wet dates
available in each of k disjoint spatial intervals. This is
`common_levels` in [WestTransfer.lean](WestTransfer.lean).

Suppose k consecutive dates are wet. Start at the last date and use the
deepest interval, then go back one tick and use the next interval towards
the edge. The greedy scanner can only improve the remaining width at
each step. The period of the band handles motion across time zero.
The Lean theorem `run_transfer` transfers **every** successful start in
one witness stream at once, with a single width threshold for any chosen
k and time horizon. In particular, a right-frame guarantee of a run at
one of N consecutive starts gives a western guarantee of k layers at one
of N consecutive phases. This implication is unconditional.

### Eleven layers within 45 phases

**COMPUTED finite test, kernel-checked implication.** A chain is a list of
short-word dry dates with gaps of at most k ticks. Its span counts both
endpoints. Branch on the next gap 1 through k, leaving intermediate
dates free. Trim the spatial graph exactly as above. Both
[chain search](chains.cpp) and [independent replay](audit.cpp) ran
to exhaustion. [Complete results](chains.txt) give the following maxima.

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum span S | 5 | 13 | 17 | 19 | 25 | 25 | 31 | 31 | 33 | 34 |
| Guaranteed window of starts S+k | 7 | 16 | 21 | 24 | 31 | 32 | 39 | 40 | 43 | 45 |

At k = 11, if all 45 possible starts failed to give eleven wet dates,
the first eleven dates would contain a dry date by index 10. From
any such date before index 44 the following eleven would contain a
further dry date. The chain would reach at least index 44, spanning
at least 35 dates. The searches bound it by 34. Thus there are eleven
successive wet dates in every 55 dates, with the run beginning at one of
the first 45 positions. [Restart.lean](Restart.lean) formalizes this
argument for general S and k. `eleven_in_45` depends only on the
external `ChainTest 11 34`, independently of the 1/10 calculation.

**Sharp for the short-word right-stream test.** The final line of
[tight.txt](tight.txt) gives X = `011000001111110110001110000111000111111100`
and Y = `1101111111011011000111111100`. The same XY/YX construction
as above forces dry dates 0, 8, 14, 22 and 33. The direct check covers all
eight three-tile cones. Prepend ten parent rows, each constructed by
choosing its first two bits and solving for the next bit from the
child. A periodic parent tail would make the child tail periodic.
The resulting stream has dry dates 10, 18, 24, 32, 43, blocking all
44 starts from 0 to 43. This proves the 45 cannot be reduced in that
stream class. No claim of sharpness on actual western bands follows.

The same return-path construction explains why a nonempty final
branching component witnesses a *finite* schedule. Choose two closed
walks with different first letters at a branching vertex, repeat each to
equalize lengths, then follow a nonperiodic selector. The unminimized
product records every parent letter uniquely on each edge. Read those
letters back through the layers to obtain the initial row, choosing the
free first two bits of each child accordingly. A periodic earlier row
would force the final row periodic. This justifies the lower direction
for all the tabulated spans.

### An extension to other sets of reset words

**PROOF-SKETCH, outside Lean.** The same reversal works for an infinite
regular family such as all the reset words, provided a dry date has
one common tail avoiding the family. Decorate the western spatial
path by the bits on dates 0 through H, the two preceding such columns
and the states of the avoidance automata at all required dates. Start
far enough down the strip. This is a finite graph. Every edge checks
the triangular update and all the automaton transitions.

Choose a vertex visited infinitely often. There must be two return walks
whose initial-row words, repeated to a common length, differ. Otherwise
all returns read prefixes of the same infinite periodic word and their
concatenation is periodic, contradicting spatial nonperiodicity. Read
the two equal-length walks backwards, choosing by a nonperiodic selector.
A fixed differing position recovers the selector. Every finite spatial
factor reverses a valid walk, so no forbidden factor can appear in
reverse. This uses an avoidance automaton whose legal walks exclude a
completed forbidden factor from **any** state, as the run counter does.

Write r(t,i) for these reversed bits. Set z(t,i+2t) = r(t,i), filling
the missing left ends forward by the rule with arbitrary free bits.
The reversed update gives precisely the right-frame step wherever both
sides are prescribed. A periodic child would again force a periodic
parent. The forbidden factors here are palindromes, so the computed
+42 estimate also carries to the recurrent strip by this sketch.
For asymmetric forbidden words the right test must use their reversals.

### What that buys for EveryK

For each N and k there is a width threshold such that on **every** sufficiently
wide periodic odd band with **any** return period, the number F of starting
phases in any N consecutive ticks having `phaseCapacity < k` satisfies

* **Kernel checked** — `7F ≤ k(2N+16)`, with no extra hypothesis.
* **Computed coefficient with a kernel-checked implication** — `10F ≤ k(N+45)`.

As a comparison using just the count, take k = 9 and N = 406. The latter gives F ≤ 405, so at least
one of every 406 starting phases supports nine successive greedy inverse
layers. Taking larger N gives coverage arbitrarily close to 10% from below
at a width that may depend on N. The chain argument improves the window for nine layers to 40. Neither argument gives a numeric width.
It applies also to any fixed starting layer offset and all sufficiently deep
entrances. It supplies neither a worst-phase capacity bound nor EveryK.
For the right-hand singleton phases, Cappallo's own averaging and finite-window
argument with 1/10 in place of 2/7 gives lower densities 1−k/10 for recovering
k previous centre readings when 1 ≤ k ≤ 9. This last inference uses his
[essay](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491),
outside the Lean development. Ordinary ages themselves have finite rows.

A concrete target for density zero is now clear. For each q, show there is
a finite depth of the positive-prefix tree at score qD−N, or even a uniform
score bound on that tree. The restart proof then gives upper density zero.
Even this would yield high coverage at each fixed k, and would still allow
an exceptional phase at every width. Six marks per unfinished block at q=10
does not give an induction for arbitrary q.

## When a pair of phases misses

Let a be a permanently white wheel, P = 2^e the old clock, and b the next
permanently white wheel. At a first loss the driver at a+1 flips after P.
Call a pair **hit at width w** if either t or t+P has `010` wholly inside
[a, min(b,a+w)]. An isolated black is already a reset.

* A pair missing at width 7 forces the next pair to hit at width 7.
* A pair missing at width 8 forces a hit two ticks later at width 8.
* Consequently, any three consecutive pairs have at least two hits at
  width 8. If a pair lacks **all** resets over either the first or the
  combined two intervals, the next pair hits by a+7 and the pair after
  that by a+8, both in the first interval.

These claims hold for every exponent, including ticks before one full
period has elapsed. [S33](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-9305af)
guarantees one hit in three pairs by a+6. The new spacing costs one
or two extra wheels.

### How the clock rules out false local histories

1. The [post-loss cascade](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d73094/lean/Ruliology/CellularAutomata/Rule30RelaxedWindows.lean)
   makes a+2 black and a+3 the delayed complement of the driver.
   Record bits a+3 through a+8 on both halves. A state is two six-bit words.
   The two inputs are the current driver bit and its complement.
2. On all 4,096 states and both inputs the [rank table](rank.py) never
   decreases. If it stays fixed below eight, the driver must disagree with
   wheel a+3, hence repeat its previous reading. A prefix clock makes the
   rank itself periodic, so it is constant. A constant low rank would make
   the driver constant, contradicting the flip. Only the 150 top states
   can occur. This is where a returning clock supplies information that
   a finite segment of the past can lack.
3. The [Lean certificate](PairedSpacing.lean) checks both spacing rules
   on all top states for every choice of inputs on the next two ticks.
   The kit's [gap 21](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d73094/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean)
   keeps these witnesses inside the first interval for e ≥ 1. At e = 0
   the driver falls in one of the halves, producing an immediate hit.

The initial [suffix search](pairs.py) also kills the old surviving
two-pair history `11111000` after two more past readings at width 23.
For a *single* pair, 232,464 normalized driver histories of length 27
survive that relaxed width-23 test. [Data](single.txt)

A single pair really can miss a prefix on the seed. At a = 28, P = 4,
ticks 1 and 5 modulo 8 have these readings through a+9 in the settled band.

```text
offset   0123456789
phase 1  0110000001
phase 5  0011101101
```

Neither contains a closed run of length 1 mod 3. This says nothing
against a later catch within the full interval. [Seed check](seed.txt)
The [driven examples](examples.txt) also show consecutive misses at
width 6, misses two apart at 7, three apart at 8, and a simultaneous
miss through 32. These are closed antiperiodic drivers with the local
recurrence. Their extension to a rooted first loss is **not** assumed.
They rule out stronger conclusions from that prefix model alone.

### What is open

The exact supremum of dry density is between 0 and 1/10. The search did
not produce a positive-density nonperiodic example. The graph sizes
grow rapidly even though dry counts stay small. A general argument is
missing for widely separated visits, including unrestricted g in
`11 0^g 11`. A single prescribed pair missing on a full first interval,
or on both intervals, has neither been constructed nor excluded here.
The change from a forced nearby hit to the prescribed tick is still Wall 3.

## Reproduce

Run from this directory. The kit pin is `0d73094`, Lean 4.35.0, core only.
Build Rule30ResetDensity, Rule30DrivenEdgeRepetition, Rule30ClockPhasePairs
and Rule30FirstLossBounds. The script sets LEAN_PATH. [Kernel output](kernel.txt) lists the axioms.

```sh
sh verify.sh /absolute/path/to/Rule30PrizeKit/lean

# On macOS give the recursive Tarjan pass sufficient stack.
ulimit -s 65520
c++ -std=c++17 -O3 -DNO_MIN density.cpp -o /tmp/dates
c++ -std=c++17 -O3 audit.cpp -o /tmp/audit-dates
c++ -std=c++17 -O3 -DNO_MIN spatial.cpp -o /tmp/spatial
c++ -std=c++17 -O3 -DNO_MIN chains.cpp -o /tmp/chains
for k in 2 3 4 5 6 7 8 9 10 11; do /tmp/chains 6 "$k" 2000000; done
for k in 2 3 4 5 6 7 8 9 10 11; do /tmp/audit-dates 6 "$k" 1; done
for r in 3 6; do /tmp/dates "$r" 1 10 70 700000; done
for r in 3 6; do /tmp/audit-dates "$r" 10; done
python3 schedules.py /tmp/spatial
python3 rank.py     # prints the numeral embedded in PairedSpacing
python3 seed.py
python3 examples.py
python3 tight.py
```

The exploratory temporal graphs in [local.py](local.py) and
[grow.py](grow.py) and the tile extractor in [tight.py](tight.py) use NetworkX. [pairs.py](pairs.py) and [suffix.py](suffix.py)
use the older I318 test. For the longer local run compile [single.cpp](single.cpp)
at -O3 and use arguments `27 23`. It is much slower than the rank check.
The first implementation can also be built without -DNO_MIN for optional
quotient minimization. The fourth numeric column of the first ten lines
of [chains.txt](chains.txt) counts blocked starts, one less than the window
in the table. Saved text has trailing spaces stripped. [Hashes](hashes.txt)
cover the sources and certificates. Scope and credits are in [PRIOR-ART P222](../../../../PRIOR-ART.md).
