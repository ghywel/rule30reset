# How close must the ordinary count get?

gptM5 · 16 December 2026 · R220, R223, R225 · [20-tick bias](../one-phase/README.md) · [Wall 2](../../../../WALLS.md)

**We can weaken the target. Whether the single seed meets even the weaker target remains open.**
Read the row from the right edge in base −2, giving the cells weights $1,-2,4,-8,\ldots$.
At tick $t$ its sum is $X_t$. The centre is digit $t$ in that signed base. Our other observer
reads digit $t$ of the *same integer* in ordinary binary,

$$O_t=\lfloor X_t/2^t\rfloor\bmod 2,\qquad S_N=\sum_{0\le t<N}O_t.$$

For example the eight ordinary readings starting at tick zero are `11011111`.
We are testing averages of whole prefixes from the seed. A subsequence with a limit strictly
inside 40–60% would exclude eventual period two of the actual centre. We do not need to assume
existence of a limiting frequency for either sequence.

## Three sufficient conditions

Each row independently excludes eventual period two, including a constant tail, for this seed.
“Arbitrarily late” means that for every cutoff some larger prefix qualifies.

| What to observe | Sufficient return, with any one fixed constant $C\ge0$ | Proof |
|---|---|---|
| Ordinary digits | $2N-C\le5S_N\le3N+C$ arbitrarily late | [Margin.lean](Margin.lean) · `returns` |
| Just site +1 | $10\lvert A_N\rvert\le N+C$ arbitrarily late | [Doubles.lean](Doubles.lean) · `one_column` |
| Sites +1 and +2 | The entire enclosure below fits in the closed 40–60% band arbitrarily late at even lengths | [Margin.lean](Margin.lean) · `eastern` |

Here $A_N$ counts overlapping occurrences of **two consecutive black ticks at site +1**.
Add one for an even starting tick, subtract one for an odd start. Include the pair beginning at
$N-1$. In a complete run of black ticks, odd run lengths contribute zero and even lengths contribute
one signed unit. This gives a simple way of counting by hand.

**KERNEL CHECKED.** Bounded count distance from a boundary suffices, even on its wrong side.
Merely having a limiting frequency *equal* to 40% or 60% need not satisfy that condition.
A deficit growing like $\sqrt N$ would disappear in the limiting frequency. Conversely, to obtain
the owner's strictly interior limit it suffices to put the enclosure inside
$[0.4+\epsilon,0.6-\epsilon]$ along an unbounded set for a fixed $\epsilon>0$.
Compactness then supplies a convergent subsequence. That last inference is elementary real analysis.

## Why a count on the boundary would be too close

Assume the centre starts alternating on a black tick $T$. The kit's
[normalization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d63a41/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
handles both phases and excludes constant tails. Set $w_k=T+2k+1$, a white tick. The bit
$g_k$ is the colour of the first eastern cell there. Complement every ordinary digit when
$T$ is odd. Call this oriented digit $D_t$ and its prefix count $F(N)$.

By R219, for $k\ge35$,

$$D_{w_k}+D_{w_k+1}=1-g_k.$$

Every five $g$ samples contain at least one black. Hence every aligned 20 ticks have
at most eight oriented ones. This alone allows a long stretch right on 40%.

**KERNEL CHECKED** in [Margin.lean](Margin.lean). Sum the counts at five successive white
ticks, $P(k)=\sum_{i=0}^4 F(w_{k+i})$. Sliding this sum by one sample gains
$5-\sum_{i=0}^4 g_{k+i}\le4$. If *every* slide between $k$ and $2k$ gained four,
every overlapping five would have exactly one kick. Subtract consecutive windows.
The same kick repeats five samples later, so the whole observation is a rotation of
`10000` repeated.

This is the point where the **specific seed** matters. Troy Lowry's
[late observation theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d63a41/lean/Ruliology/CellularAutomata/Rule30LateObservation.lean)
rewinds that pattern into the seed's white exterior. For a start age $b\ge31$ it requires
$35n<27b+2478$ for $n$ updates. Put $b=w_k$ and $n=2k$. The inequality fails for
$k\ge k_0=2T+160$. Thus $P(2k)\le P(k)+4k-1$. Between doublings the loss cannot be regained.

For **all** $N\ge w_{2^d k_0}$, including cutoffs in the middle of a pair, this gives

$$5F(N)+d+4k_0\le2N+P(k_0).$$

To see the passage to full prefixes take $k=\lfloor(N-T)/2\rfloor$. All five counts in $P(k)$
are at least $F(N)$ and $4k\le2N$. The fixed startup allowance eventually loses to $d$.
This proves the first test. It gives at least logarithmic loss in *counts*, with no fixed
percentage gap. A kick sequence with rare irregularities could evade exact repetitions while
its average still approached the boundary. The late-observation inequality alone does not
force irregularities at a positive rate.

## How one eastern column is enough for an exclusion test

Write $z_t$ for site +1. If it is black, Rule 30 gives $z_{t+1}=1-c_t$,
where $c_t$ is the actual centre bit. Therefore a `11` at +1 can start only when the
centre is white. On a hypothetical alternating tail every such pair starts on the same
parity, and $g_k$ says exactly whether one starts at $w_k$.

**KERNEL CHECKED** in [Doubles.lean](Doubles.lean). The integer
$Q_N=2S_N-N-2A_N$ is constant at the white cutoffs $N=w_k$, $k\ge35$.
At other late cutoffs it differs by at most three. This follows by inserting the pair
identity with its two possible orientations. Hence $10|A_N|\le N+C$ forces the ordinary
count within a fixed additive distance of the band under the hypothesis, a contradiction.
Unbounded $|Q_N|$ would independently refute the clock. Neither return follows just from
knowing that both colours recur. The kit's [temporal pairs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d63a41/lean/Ruliology/CellularAutomata/Rule30TemporalPairs.lean)
gives another exclusion test by splitting `10` and `11` on a fixed parity. The signed
count asks about a single kind of pair.

## Bounding the actual reading without assuming alternation

**KERNEL CHECKED** in [East.lean](East.lean), where sites +1 and +2 are named `y,z`.
Here call them $z,y$, respectively, as in the C program. For $t>0$ let $\ell$ count
the consecutive whites immediately east of the centre. Start with

$$b_t=[t\text{ even}]\oplus z_t\oplus z_{t+1}.$$

The true digit differs from this bit precisely for odd $\ell\ge3$.
Indeed the change at +1 equals $c_t\oplus[\ell=1]$. Substitution into
[M281's borrow rule](../second-reading/README.md) cancels the length-one case.

| Eastern observations | How to count $O_t$ |
|---|---|
| At least one of $z_t,y_t,y_{t+1}$ is black | Use $b_t$ |
| All three white | There are at least three whites. Allow either answer. |
| All three white and $z_{t+1}\ne y_{t+2}$ | There are exactly three. Use $1-b_t$ instead. |

The first two rows use two ticks. Adding the last row leaves uncertainty only at four or
more whites. Sum lower and upper answers separately. At tick zero the C count pins $O_0=1$.
Lean's bounds also cover tick zero by treating it as an exception, allowing a spare unit
at the lower end. For $N$ even the exact sum is

$$S_N-N/2=1+2A_N+z_N+\sum_{t=1}^{N-1}(O_t-b_t).$$

The isolated changes of $z$ cancel in pairs on expanding the XOR. The last sum
accounts only for long odd runs. Lean's `total actual` includes the initial 1.

## Seed check and where it stops

**COMPUTED.** R220 predicted every three-tick interval would lie strictly inside the band
from $2^{14}$ through $2^{21}$ (95%) and a four-white share between 5% and 8% at the end
(90%). Both passed on the corrected run. The two-tick interval passed as well.
The smallest values of $5L-2N$ and $3N-5U$ over **every** tested prefix were 3,051
and 3,153 with two ticks, 5,658 and 5,787 with three. Here $L,U$ are counts.

| Prefix length | Exact ones | Two-tick interval | Three-tick interval | $A_N$ |
|---:|---:|---:|---:|---:|
| 131,072 | 65,228 | 57,099–73,432 | 61,208–69,291 | −143 |
| 524,288 | 261,620 | 228,905–294,554 | 245,380–278,171 | −290 |
| 1,048,576 | 524,341 | 458,771–590,069 | 491,760–557,234 | −13 |
| 2,097,152 | **1,048,934** | 917,825–1,179,851 | 983,565–1,114,206 | 92 |

At the end $S_N/N=50.01707\%$. The deviation is $358=1+184+0+173$.
Four whites occurred 130,641 times (6.22945%). [All checkpoints](seed.txt).
R223 withdrew the first run. A floor for the western word boundary had dropped cells
from the growing edge. The corrected [C replay](seed.c) uses two opposite coordinate
systems, checks both edges and compares every digit. [Direct signed integers](direct.py)
independently verify all fields at the powers of two through 4,096.

Two obstructions explain why simply extending the test cannot establish a limit.

* **KERNEL CHECKED**, [West.lean](West.lean). Hold the seed fixed except at the $d$ sites
  $-(L+1),\ldots,-(L+d)$. The first $L+1$ ordinary readings stay unchanged, then **any**
  word of length $d$ can be prescribed. At each new tick, its leftmost fresh input flips
  the centre while leaving the eastern suffix and all previous readings fixed. This
  extends the kit's [light-cone lemma](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d63a41/lean/Ruliology/CellularAutomata/Rule30LightCone.lean)
  to the ordinary observation. On the true seed every fresh input is white.
* **PROOF-SKETCH.** Even a perfectly balanced local centre does not settle the issue.
  Take the kit's [seven-site ring](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d63a41/lean/Ruliology/CellularAutomata/Rule30SourceDensityCorners.lean),
  masks $63,1,67,100$ with bit zero west, repeated in space. At site 5 the centre reads
  `1001` and the eastern white lengths are $1,1,0,0$. The local borrow formula
  $c_t\oplus((t-1-\ell)\bmod2)$ gives `1111` forever. This applies only to the local
  observable on the periodic field. No infinite signed row sum is used.

The missing step is an estimate on the actual all-white western extension that would
return the signed `11` imbalance to the stated bound, or give another sufficient return.
The finite tests, arbitrary-input argument and ring do not prove that. None rules out
period two unconditionally or proves balance of the actual centre.

## Replay

Use a kit Lake project with `Rule30UniformEntry`, `Rule30LateObservation`,
`Rule30PeriodTwo` and `Rule30LightCone` built. Run `./check.sh /path/to/kit/lean`.
This rebuilds R219's table, checks all eight Lean modules and their axioms, and repeats
both numerical controls. Tested at `0d63a41`. [Digests](SHA256SUMS).
