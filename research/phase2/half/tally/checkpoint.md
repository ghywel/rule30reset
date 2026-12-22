# Exactly how long does the western strip protect the lead?

R372 · COMPUTED for the seed, with a PROOF-SKETCH of sharpness for a relaxed question

Stop after **16,777,216** rows, so the last counted tick is 16,777,215. Call the number
of rows n. The accumulated lead D is −3,274,722,294. At that tick the first **12,695,131**
sites from the west are on an exact cycle of 32 ticks, in coordinates counted from each
row's own western edge. Call that width c. Hold three things fixed.

* Keep the tally of all rows so far.
* Keep that western strip, cell for cell, in the last row.
* Keep the width, both black endpoints and the **exact black population** of that row.

Allow the remaining cells in the last row to be rearranged. From then on every update
must obey Rule 30. The true history is one allowed choice.

**The first possible future tie under these conditions is exactly 786 ticks away.**
Every positive offset through 785 misses for every choice. At 786 there are choices
giving cumulative margins −2, 0 and +2. The three choices are *interventions* in the
last row. Their earlier ancestry is unconstrained. The lower bound applies to the genuine
seed. The attainability assertion concerns the relaxed problem only.

## Why fixed western sites give a permanent constraint

With j counted from the western edge, the new bit is

    y[j] = x[j−2] XOR (x[j−1] OR x[j]).

A prefix therefore updates without any input from its right. Equal prefixes 32 ticks
apart remain equal at every later pair of ticks that distance apart. The census found
this exact equality for the first c sites at ticks n−256 and n−288. All phases are in
[the readback](tally.txt). The strip contributes **−10,188** to the accumulated black
lead every 32 rows, forever. In 786 more rows its contribution is −253,248. A tie
at that point requires a contribution of **+3,274,975,542** from the rest.

A different fixed cut is useful for long times. At t = 15,030,528 the first 11,372,882
sites were already repeating with margin −13,322 per cycle, the most negative among the
sampled cuts. This is the same phase at n. The largest positive partial-cycle deviation
from that mean is 171,944/32. For **every** later tie, if h is the number of further
rows and R is their signed total outside this particular fixed cut, we must have

    R ≥ 3,274,722,294 + (13,322 h − 171,944)/32.

In particular the rest has to supply over 416.3125 excess black cells per additional
row on average, plus almost the entire initial deficit. The required excess as a
fraction of the growing area can still approach zero. An asymptotic density of half
would not settle the question. This fixed cut and the moving strip used in the census
are distinct.

## Excluding every earlier offset

In each new row count only the suffix following the chosen c sites. The first suffix
has width w = 20,859,302 and ends in black. For an arbitrary such suffix of length u
write Fₖ(u) for the largest possible combined black minus white score of that suffix and
the next k−1 expanding suffixes. Even the western input may be chosen favourably.
The exact maxima needed here, for u ≥ 10, are

| k | Fₖ(u) |
|---|---|
| 1 | u |
| 2 | 4 + 2 floor((u−1)/3) |
| 3 | 3 floor((u−3)/3) plus entry (u−3) mod 3 of [9,8,11] |
| 4 | 6 floor((u−6)/7) plus entry (u−6) mod 7 of [12,14,14,16,16,16,18] |
| 5 | u + 12 |

Index the lists from zero. In particular, five consecutive rows have a sharp upper
bound even if we throw away the entire western prefix before counting. The bound gives
a limiting maximum black share of 3/5 across five very wide rows.

**Finite certificate.** Scan the initial suffix from left to right. Remember the last
2(k−1) bits. Appending one bit fixes all k readings at this depth. Score black as +1
and white as −1. End with the compulsory black bit and 2(k−1) exterior zeros. This
rectangle includes k(k−1) exterior whites on the shorter rows, so restore that many
points. For each possible state store the optimal remaining score given i free bits
before the final black. To add one free bit take the maximum, over 0 and 1, of its
score plus the entry for the resulting state. The initial state is unrestricted.

Adding a constant to every entry adds that constant to the next vector. Thus two
vectors that agree after subtracting their maxima certify the same shift forever.
[The script](future.py) checks all states, at most 256 of them, and finds the shifts
in [this table](future.txt). For example at k = 5, widths 10 and 16 give the same vector
up to +6, and the six consecutive maxima beginning at 10 are 22 through 27. Direct
Rule 30 evolution independently checks the first seven widths for all five heights.

For h = 5p+r additional rows use p full groups and the remaining r rows. Their joint
suffix lead is at most

    p(w+12) + 5p(p−1) + Fᵣ(w+10p),     F₀ = 0.

Add the known western phases and D(n). Over the 392 positive even offsets h ≤ 784
the largest resulting upper bound is **−2,917,606**. Odd heights cannot tie.
Taking the best partition into groups of at most five strengthens this to −2,917,694.
With the same partition calculation but no fixed west, the first unexcluded even offset
would have been 488. No row beyond the checkpoint is needed for either exclusion.

## Why the next even offset really is possible under the relaxation

[The first construction](reach.py) frees the next row's suffix. It achieves all
three target leads. But read that suffix back towards the west by

    x[j−2] = y[j] XOR (x[j−1] OR x[j]).

Start with the two white sites beyond the old eastern edge. The required black
counts of the previous suffix are [wrong in all three cases](reach.txt). This is a
real constraint on the history, and motivates moving the intervention back one row.

[The stronger construction](parent.py) instead rearranges the last **counted** row.
Its eastern suffix has width 20,859,300 and exactly 10,430,468 black sites. Its own
margin is +1,636. Use four adjacent blocks of repeated periods in this order.

| Period | Signed count per copy now | Sum over the following 786 ticks on its ring |
|---|---:|---:|
| 00111 | +1 | +786 |
| 00001 | −3 | +786 |
| 00101 | −1 | +784 |
| 01 | 0 | 0 |

The first rotates. The second reaches that same cycle after one tick. The third
has future margins +3, −3 and then +1 throughout. The alternating period is fixed.
Start with 315, 315, 315 and 786 copies respectively. These lengths are all at
least 1,572, twice the forecast depth. **Extra copies contribute their exact ring
scores, with no further interface cost.** At depth t only the first 2t sites after
a join can feel what was to their west. Those sites, and the sites east of the
last block, have the same neighbourhoods after insertion. The added sites fill
whole periods in the unaffected part.

The base has length 6,297 and margin −945. Compute its future suffix total e once
including the joins and eastern expansion. For target z in {−2,0,2}, put
K = 3,274,975,542 + z − e. Let J be the smallest integer at least K/786 with
J ≡ K−2,581 modulo 4. Add the following numbers of copies.

    r = (786J − K)/2                         copies of 00101
    q = (J − 2r − 2,581)/4                   copies of 00001
    p = J − q − r                            copies of 00111
    a = (20,859,300 − 6,297 − 5J)/2          copies of 01.

K is even since the future consists of 786 odd-width base suffixes. J is odd.
The congruence makes q integral. The signed increment now is p−3q−r = 2,581.
The future increment is 786J−2r = K. The program checks nonnegativity, width, number
of black sites and final score by **directly evolving each entire replacement**.

The 1,570 western bits needed for the first construction are [saved here](context.bits).
To recover the 1,572 bits one tick earlier, advance this context by 31 steps in western
coordinates. Its last two bits are correct because they depend only on the last 64
input bits, and the strip repeats every 32 steps. Use those two bits and invert the
1,570 outputs towards the west. No possible exterior completion can affect the scores.
[Exact copy counts and direct replay](parent.txt).

The base gave e = 497,988. Here are the verified choices, with their forced prior
suffix populations obtained by one more backward step.

| Final D | Copies of 00111 | 00001 | 00101 | 01 | Blacks required in preceding suffix |
|---:|---:|---:|---:|---:|---:|
| −2 | 3,125,261 | 1,040,969 | 718 | 12,280 | 13,554,092 |
| 0 | 3,124,870 | 1,040,577 | 1,503 | 12,275 | 13,553,701 |
| +2 | 3,125,262 | 1,040,970 | 716 | 12,280 | 13,554,093 |

The actual suffix one tick earlier had **10,428,864** black cells. We can thus reject
all three proposed rows using a single observation about their ancestry. This does not
reject every possible arrangement that produces any of those outcomes.

This demonstrates precisely what the summary loses. To improve this guarantee one
must use information that distinguishes the actual last row from permitted
rearrangements, for example constraints inherited from its predecessors.
