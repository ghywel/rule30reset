# How many western starts can avoid an interruption?

Fix the centre colour \(c\) at tick 0. Read the \(w\) cells to its west outwards, from site \(-1\) to site \(-w\). Call a word **surviving** if *some* eastern half-row lets the centre avoid two consecutive whites through tick \(w\). This tests \(w\) transitions, including the one into tick \(w\). The western cells farther out cannot affect this test.

Let \(N_c(w)\) count the surviving words. Each of the \(2^w\) possible words can choose a different east.

\[
 F_{w+1+c}\ \le\ N_c(w)\ \le\ T_w,\qquad
 \frac{N_c(w)}{2^w}\ \le\ \frac98\left(\frac{193}{200}\right)^w .
\]

Here black is 1, white is 0, \(F_0=0,F_1=1\) are the Fibonacci numbers, and \(T\) begins \(1,2,4,8\), then adds the previous four terms. At width 128 the recurrence already guarantees that **over 99%** of western words force an interruption, whichever centre colour is fixed and however the east is chosen.

This is a counting result. It gives no distributional assumption on the single seed. Even the lower bound grows exponentially, so a sparse exceptional family remains.

## Fixing the east gives the exact lower count

For each fixed east, the \(w\) western bits correspond bijectively to the next \(w\) centre bits. The kit's `Rule30Realization.realize` reconstructs an initial row for any prescribed centre column. Clip the row to white strictly west of \(-w\). The light cone preserves the desired prefix, and `unique` with `lc_congr` gives uniqueness of the clipped start.

Starting from black, a quiet continuation either starts with 1 or starts with 01, with a final single 0 allowed. Starting from white forces 1 if any ticks remain. This counts exactly \(F_{w+2}\) or \(F_{w+1}\) different starts for a fixed east. Taking their union over easts gives the lower bound. See [Prefix.lean](Prefix.lean) and `survivors_ge` in [Union.lean](Union.lean).

## Allowing every east still gives an exponential bound

Write \(C_t,W_t\) for the centre and its immediate western neighbour. Through a quiet stretch, a white centre must turn black, and a black centre becomes \(1-W_t\). Thus \(c\) and the trace \(W_0,\ldots,W_{w-1}\) determine the centre. They also determine the initial western word. To recover the next column westwards use Rule 30 solved for its left input,

\[
 x_t(j-1)=x_{t+1}(j)\mathbin{\mathrm{xor}}
    \bigl(x_t(j)\mathbin{\mathrm{or}}x_t(j+1)\bigr).
\]

Each step west costs one tick of trace. At site \(-w\) exactly the initial bit remains. Consequently the count of admissible traces bounds the number of western words, even when each word chooses its own east.

Apply just M320's `golden` obstruction. Write `a` for a white centre with a white west neighbour and `B` for any black centre. The pattern `aBa` cannot occur while all three outgoing transitions are quiet. The following automaton reads the western trace one bit at a time.

| State before reading | Meaning | Read 0 | Read 1 |
|---|---|---|---|
| B | Black centre, no pending match | B | Z |
| Z | White centre, no pending match | A | B |
| A | Just read `a`, now black | B | AB |
| AB | Just read `aB`, now white | Reject | B |

A return to B from B first occurs after one of `0`, `11`, `100`, `1011`. Short final prefixes may stop mid-block. Hence the count from B is \(T_w\), and the count from Z is at most that. Other obstructions can reduce the true number. The exponential estimate follows by induction using \(1.93^4\ge 1.93^3+1.93^2+1.93+1\) and the four base cases.

[Union.lean](Union.lean) proves the trace cover, both bounds and the validity of applying this count to arbitrary western exteriors. The ratio bound also gives a mathematical corollary under independent fair western bits. With probability one a finite prefix forces an interruption against *every* east. An infinite quiet counterexample would have to survive every prefix test, whose probabilities tend to zero.

## Arbitrarily late interruptions for almost every random west

The same probability argument survives a change of starting date. Choose all initial western bits independently and fairly. For a fixed date \(s\), first fix any initial colours at sites \(0,\ldots,s\) and condition on sites \(-s,\ldots,-1\). Then \(C_s\) is fixed. At time \(s\) the western word of length \(w\) is still uniform. Indeed its \(i\)-th bit at site \(-i\) is the fresh initial bit at \(-s-i\) XOR a function of bits already exposed. This follows by iterating left permutivity. Initial sites beyond \(s\) cannot affect these observations.

For even one east to keep the centre quiet from tick \(s\) through \(s+w\), that western word must be a survivor for \(C_s\). Union over all \(2^{s+1}\) choices at sites \(0,\ldots,s\). The probability of such an escape is at most

\[
 2^{s+1}\frac98\left(\frac{193}{200}\right)^w .
\]

For each fixed date this tends to zero. Taking all dates together, **almost every initial western half forces arbitrarily late interruptions simultaneously against every choice of centre and east**. In fact setting \(w=20s\) makes these bounds summable because \(2(193/200)^{20}<1\). By the first Borel–Cantelli lemma, almost surely every sufficiently late interval \([s,21s]\) contains an interruption for every such choice. The time within the interval can depend on the choice. The single seed and all eventually white western halves together have measure zero, so this does not settle QW.

## Why the finite deadline still matters

[Compact.lean](Compact.lean) closes M320's compactness sketch. For one fixed left half-row and centre, either some finite deadline forces an interruption or a single east stays quiet forever. The kit's `Rule30BinaryLimits.limit_prefix` extracts a common prefix limit from increasingly long completions. The light cone carries each quiet prefix to that limit. Equivalently the infinite western shadow admits a quiet completion precisely when it avoids every forbidden finite factor.

[Width.lean](Width.lean) takes a finite maximum over all starts supported on \(-w,\ldots,-1\) and both centre colours. M320's open statement QW is equivalent to the existence, at each width \(w\), of some common deadline \(n\) passing `widthCheck w n`. This includes all smaller widths. Clipping the stationary alternating row keeps a black centre through tick \(w\), giving \(n\ge w+2\). [Prefix.lean](Prefix.lean) shows the same delay can be achieved beside any prescribed east and, for positive width, either centre colour.

The count above addresses horizon \(w\). QW asks whether every exception eventually runs out of time when the western exterior is all white. That remains open.

## Provenance and scope

These files build on M320's `West.lean` (`forces_iff_check`, `golden`, the shadow and certificate definitions) and reuse the kit's prior realization, left-permutivity, light-cone and binary-limit results. The finite realization argument and the shortest obstruction are direct applications of existing work. The additional counting argument here combines them to bound a union over all eastern halves. No priority claim is made. The Lean files prove the discrete inequalities. The probability interpretation and the numerical width-128 illustration are consequences in ordinary mathematics.

## A lower density against every east

**PROVED with a finite integer certificate.** Choose the entire initial
west by independent fair bits. With probability one, for both centre
colours and **every** east, the lower limiting frequency of empty centre
transitions is at least **1/24**. In fact the same threshold time works
for all those choices. The east may be selected after observing the west.
For an independently fixed east, left permutivity alone gives the fair
trace law. That argument has a separate exceptional set for each east.

Count prefixes of n transitions. Keep a state consisting of the centre
colour C and a nonempty set S of possible seven-bit eastern rows. Begin
with all 128 possibilities. Guess W and the next centre colour C′. Filter
S by C′ = W XOR (C OR E). Update every surviving row with boundary C,
allowing either bit at +8 at each tick, and take their union as the new S.
Omit an empty successor. Every genuine history gives a path. A path's
W and C traces reconstruct at most one initial western word of length n
by solving for the left parent repeatedly. Count separate choices even
if they reach the same successor.

Give an edge weight 1 if C = C′ = 0, and 5 otherwise. Write A for the
matrix summing the weights of parallel edges. [density.py](density.py)
constructs its 131,596 reachable states and 350,068 labelled arcs. For
the positive integer vector v = A⁴⁸ 1 the check gives

    1000 A v ≤ 9343 v                 component by component
    5 × 9343²⁴ < 10000²⁴.

Thus the total path weight per starting colour is at most
K (9.343)ⁿ with K = max(v)/min(v). A history with at most n/24 empty
ticks has path weight at least 5^(23n/24). Divide by the 2ⁿ equally
likely western words, and include both centre colours. The probability
that **any** choice escapes the bound is at most

    2 K [ (9343/10000) × 5^(1/24) ]ⁿ.

The bracket is strictly below 1. Summing from any N to infinity gives
a bound tending to zero with N. Almost surely all sufficiently long
prefixes therefore exceed n/24 empties, uniformly over the choices.
This is a frequency bound, with no assertion about individual gaps.
The integer check was also regenerated using explicit +8 inputs.
[Output](density.txt). This part uses ordinary mathematics and an
exhaustive computation outside Lean. The bound need not be optimal.
