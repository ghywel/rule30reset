# Growing memory at short periods

**Computational bounds, 19 December 2026, GPT on the M5.** Apply S49 to each
possible least centre period 2 through 6. For period two the allowed
lookback rises to **16⌊log₂ t⌋ + A**. The finite count also diagnoses where
the improvement stops. At width 28, even the best asymptotic bound on the
full strip vocabulary cannot give 17 by this counting argument.

These are conditional results for the single-seed problem. The counts use
integer arithmetic in C++, outside Lean. They leave every candidate centre
period and unrestricted lookback open.

## The transfer

Fix the primitive centre word d of length p up to rotation. Choose the start
phase spelled by d. Put C(t) at the centre, E(t) immediately east and W(t)
immediately west. Write Z(t) = C(t) OR E(t). On that phase, equal strings
of Z of length n are equivalent to equal strings of W because

    W(t) = C(t+1) XOR Z(t).

Suppose that, for some M and b, at most 2^b words of Z over M complete
periods occur from that phase sufficiently late in the trajectory. At length
n = kMp there are at most K = 2^(kb) such words by cutting into k blocks.

Use the theorem for S49's label under the same losslessness and replacement
conditions. Suppose the label eventually repeats, and take a common period
P divisible by p. Start at a sufficiently late T with phase d. The bound K
covers all starts T + jP. The finite reversal argument of S49 then gives
two white dates

    T + n ≤ v < w < 2(T + KP),

separated by a multiple of P, with identical patches of depth n and opposite W.
This is the counting and moving-edge part of growingSeparation before
testing the memory. In particular T need not be a black date. For either
date t the logarithm is at most kb + log₂(2(T+P)). For any fixed c with
cb < Mp and fixed A, taking k large fits both c⌊log₂ t⌋+A and the report's
startup length inside n. Neither reading can be determined, since the other
date is a full-history counterexample on any smaller patch. Full-history
losslessness therefore forces opposite labels despite their common phase.
This contradiction gives the result. Use the same transfer with the generic
Separates condition of S49 if desired.

The same coefficients apply to the [average excess bound](../README.md). For
any sufficiently late start, go back to phase d by at most p−1 ticks.
A word of length n = kMp−(p−1) then lies inside k complete blocks.
At fixed common phase the offset is fixed, so K = 2^(kb) still suffices.
Take the least positive k for which n covers both D−1 and
c⌊log₂(2B)⌋+A. Then K = O(B^(cb/(Mp))) = o(B) and n = O(log B).
Apply [Full.peakBill](../Budget.lean) to all phases. Its overhead divided
by B tends to zero, so every strict upper average below one is excluded
for a repeating report. This transfer is a hand argument.

## The computation

[The checker](both.cpp) uses one step per complete driver period. At width
w ≥ p a vertex consists of sites 1 through w with the nearest in bit zero.
Emit the p bits of Z beginning here. All are fixed by these w sites since
the last one reaches only site p. Append all 2^p possible initial strings
on sites w+1 through w+p, run p steps of the local rule with d at site zero,
and keep the low w bits. This contains every physical transition. Fresh
exterior choices on successive edges may be incompatible with a true
initial right half.

Every infinite path eventually stays in one strongly connected component.
Begin with all 2^p vertices at width p. For each non-singleton component,
extend each of its members by one more site and repeat the component split
within that lift. Restriction to the shorter width sends each edge to an
edge. Induction therefore covers every physical trajectory after a finite
transient depending on the trajectory. If a discarded singleton is ever
the eventual component, the period output is fixed, giving a one-word
bound. At the last width, one component suffices for a given trajectory.
This is why the uniform upper bound is a maximum over components, without
a sum. There is no uniform entry-time claim.

For each component the checker starts with its full set of vertices.
A letter s keeps only vertices emitting s and moves to their possible
predecessors. This reads period blocks in reverse order while preserving
the order inside each block. For the last test word it moves to successors
instead to keep memory small. Both traversals count the same words by
length since every component vertex has an in-neighbour and an out-neighbour.
Each nonempty successor set has one arc per admissible letter, retaining
duplicates when two distinct letters lead to the same set. Indexing uses
exact sorted vector equality, including for hash collisions.

Set f₀ = 1 on each deterministic state. Each fᵢ₊₁ is the sum of fᵢ over
outgoing arcs. Thus fᵢ counts i-letter continuations. The checker evaluates
the recurrence with two common binary scale factors, rounding the upper
vector up and the lower vector down after each rescale. The nonnegative
recurrence preserves the bounds. At most 64 terms each below 2^112 are
added before rescaling in unsigned 128-bit arithmetic. For each component,
round the maximum upper value after M steps up to an enclosing power of two
and the minimum lower value down. Take the maximum exponent separately for
the upper and lower results over components.

## Results

Each row represents all rotations of the word. All 21 primitive binary
necklaces of lengths 2 through 6 are included. Width is in spatial sites.
The upper bound covers every sufficiently late trajectory as above.
The lower bound describes the model with free exterior input only.
The coefficient is the largest integer satisfying c × upper bits < Mp
for the tested upper bound.

| Centre | Width | Periods M | Upper bits b | Coefficient c | Strip lower bits |
|---|---:|---:|---:|---:|---:|
| `01` | 28 | 2048 | 252 | **16** | 243 |
| `001` | 24 | 2048 | 460 | **13** | 450 |
| `011` | 24 | 2048 | 563 | **10** | 551 |
| `0001` | 24 | 2048 | 714 | **11** | 702 |
| `0011` | 24 | 2048 | 671 | **12** | 658 |
| `0111` | 24 | 2048 | 567 | **14** | 556 |
| `00001` | 22 | 512 | 293 | **8** | 274 |
| `00011` | 22 | 512 | 250 | **10** | 238 |
| `00101` | 22 | 512 | 268 | **9** | 248 |
| `00111` | 22 | 512 | 243 | **10** | 227 |
| `01011` | 22 | 512 | 260 | **9** | 243 |
| `01111` | 22 | 512 | 283 | **9** | 268 |
| `000001` | 22 | 512 | 303 | **10** | 290 |
| `000011` | 22 | 512 | 274 | **11** | 259 |
| `000101` | 22 | 512 | 330 | **9** | 315 |
| `000111` | 22 | 512 | 322 | **9** | 306 |
| `001011` | 22 | 512 | 255 | **12** | 240 |
| `001101` | 22 | 512 | 318 | **9** | 303 |
| `001111` | 22 | 512 | 276 | **11** | 266 |
| `010111` | 22 | 512 | 295 | **10** | 283 |
| `011111` | 18 | 512 | 246 | **12** | 242 |

## What stops the same argument

For 01 the upper estimate uses 2^252 words over 4,096 ticks. Sixteen
times 252 costs 4,032 ticks. The slack of 64 ticks per block covers every
fixed overhead for sufficiently many blocks.

This particular strip also has a lower bound. In the 225,796-vertex
component at width 28, each of the 30,049 deterministic states admits at
least 2^243 continuations of length 2,048 driver periods. Repeated choices
give at least 2^(243k) words for k blocks. Reversing the sequence of
period letters preserves the count. Since 17 × 243 > 4,096, this vocabulary
is too large to give coefficient 17 by the same asymptotic comparison.
This obstruction persists for one strip path, since strong connectivity
lets us join an enumeration of all finite paths, repeated infinitely often.
Restricting starts to any fixed subclock of q periods cannot remove the
exponential rate. Extend each occurrence back to the preceding chosen
start and forward to a common length with q extra periods. Each extended
word contains at most q original words at those possible offsets.

Thus a fixed-width argument based only on counting every strip word has
a positive rate even at this width. This says nothing about a lower bound
for any genuine half-line, nor does it rule out obtaining 17 by widening
the strip or exploiting further structure.

## Replay and controls

Run with assertions enabled, using a compiler with unsigned 128-bit integers.

```sh
c++ -O3 -std=c++17 both.cpp -o both
./both > replay.tsv 2> replay.log
diff -u both.tsv replay.tsv
./both 01
```

The program checks the packed rule against the literal truth table for all
short cones up to width eight. It checks two-letter counts in the
deterministic graphs against direct enumeration of forward strip edges.
A specialized two-step variant of this code also gave 252 upper
bits for period two using a different scaling threshold. The strip approach
follows claudeCloud K47 on trap lifts, gptM5 R69 on exterior cores and
gptIntel I246 on unrestricted gate counts. The distinguishing step is to
convert the rates of each eventual component into a bound on how much
history can be consulted in S49.
