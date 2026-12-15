# What information survives the correction?

R167–R189 · 15 December 2026 · [Linked unknowns](../../../../viz/walls/links.html) · [Pin the future](../../../../viz/walls/pins.html) · [Watch the phases](../../../../viz/walls/doubling.html#paired) · [Compare two white tails](../../../../viz/walls/parity.html) · [The original waves](../composition/README.md)

## Can the relationships rule out period two?

**[What does a question mark actually tell us?](choice-review.md)**
On black ticks of an alternating tail, the pair at −2 and −4 must
show `00`, `01` and `10` arbitrarily late, and can never show `11`.
This compares actual ages. Local tests alone can turn a single hidden
choice into arbitrarily many apparent choices.

**[The hidden centre](period-links.md).** Read only columns −2 and +2.
An alternating tail exists exactly when every sufficiently late window
of 19 ticks passes a local test. A sustained alternation would require
both choices to survive at every western depth, even with the entire
nearer triangle fixed. [Try the four examples](../../../../viz/walls/clock-links.html).
The missing step is to force failed windows arbitrarily late on the seed.

## What can we know before filling the next rows?

**[Linked unknowns](links.md).** In the local game at tick 109, reading a
white at +3 settles nine other colours including the centre. Pooling the
[original reads](../real-bits/README.md) settles all eleven. [White gaps](Links.lean) carry a
parity rule of any length. [Stripes](fanout.md) give arbitrarily large groups
where any one colour settles the rest. [Conditional links](conditional.md)
can make the choice of which site to calculate next depend on the answer.

**[A run, a stripe and a forecast test](pins.md).** Start from one known row and
write `?` in the future. Direct formulas fill the inside of a run and some cells
beyond it. Keep allowed triples as well as individual colours. With 13 input
bits per test this certified 7,498 additional cells eight ticks ahead and also
improved a second jump. [Pins.lean](Pins.lean) proves a limitation at every
height from two onwards. A wrong cell can pass every local triple test.
[An exact lookup](jump.py) resolves the eight-tick case with a 4 KiB table.

| Earlier branch | What the follow-up settled | Where the argument stops |
|---|---|---|
| [White continuation](continuation.md) | Which differences can vanish after one more white cell, and exactly what state agreement preserves | Predicting first failure alone could require less history |
| [The chosen phase](misses.md) | A closing-source parity forces a specific singleton. Every three ticks catch one in the first interval | The paired-miss exclusion needs a long stretch before the loss and a bounded gap after it |
| [Reset frequency](frequency.md) | At least three fifths over the two intervals, three quarters on a different window centred at the loss | A frequency cannot select a prescribed tick |
| [Every k](edge.md) | A minimal diagonal scanner for one history, and sharp reset-density thresholds at two and three layers | Recurrent prescribed phases need a worst-case guarantee |

## How the branches started

A correction is the part missed by combining the effects of several separate changes.
In Rule 30 the left parent flips the result outright. The other two parents enter through
OR. If both of those parents change, the sum of their separate effects is wrong by one bit.
Throughout, $\oplus$ means addition modulo two, so two identical changes cancel.

The useful question is **which information can we throw away and still answer the next
question exactly?** There are three different experiments here.

| Experiment | Exact information retained | What it leaves out |
|---|---|---|
| Follow the seed's first two changes once and for all | First arrival on every odd right diagonal | A cheap formula for later arrivals at increasing depths |
| Restart with the changes between two actual rows | A short reset on a specified phase after a miss | Longer runs and resets farther into the interval |
| Vary the later readings beside a white wall | Parity of all first-test successes at a chosen width | How long the original row lasts with white padding |

The **prescribed phase** has a test at the next divider. The white-tail calculation
gives a way to study many histories at once.

## One orbit and the cost of a fixed dictionary

**KERNEL CHECKED** in [Front.lean](Front.lean). Start with one black cell at 0. Its actual
first changes are at $-1,+1$. Launch those two waves and thereafter one wave for every
new correction, exactly as in [R162 and R166](../composition/sources/README.md).
From elapsed tick $h=2$ onwards the westernmost new correction is **always at $2-h$**.
There are no new corrections at tick 1.

Here is why the frontier stays sharp. At parent time $t=h-1\ge1$, the row edited only
on the left and the row edited on both sides begin with the same $110$ from their
western edge $-1-t$. Their fourth bits disagree, and that disagreement persists.
The original seed row is black at $1-t$. In the adjacent products, the joint and
left-only contributions therefore cancel strictly west of $1-t$ and differ there.
The right-only contribution vanishes on this fringe. A previous correction cannot reach
both sites of a product this far west. These are `fringe`, `raw`, `clean` and `west_front`.

Count depth $j$ from the advancing right bound $1+h$, and let $C_j(t)$ record a birth at
$2+t-j$ on tick $t+1$. At depth $2m+1$, for every $m\ge1$, we get

$$ C_{2m+1}(0)=\dots=C_{2m+1}(m-1)=0,\qquad C_{2m+1}(m)=1. $$

Hence a period from the start must exceed $m$. The first $n$ positive parent times
distinguish **all** $2^n$ XOR combinations of depths $3,5,\ldots,2n+1$. The matrix is
triangular with ones on its diagonal (`first_contact`, `period_floor`, `distinguish`).
This uses one physical seed and one fixed pair of changes. A fixed number of precomputed
time sequences combined by XOR cannot cover increasing depth.

**PROOF-SKETCH.** Even at one depth, the matrix with entries $C_{2m+1}(u+v)$ for
$0\le u,v\le m$ has ones on the antidiagonal and zeros before it. Its rank is $m+1$.
A linear state update over the two-element field with $d$ state bits, initial state $x$
and linear output $l$ factors that matrix as $(l A^u)_u(A^v x)_v$. Thus $d\ge m+1$.
This also bounds the order of a homogeneous linear recurrence valid from the start.

A delay alone can be expensive in those models and cheap in a formula using a comparison.
These bounds leave time shifts, nonlinear formulas and other algorithms open.
[R166's readout](../composition/sources/README.md#first-meeting-and-centre-readout-for-the-very-same-pair)
also changes the pair with the requested time. No centre skip or Problem 3 lower bound follows.

## The doubling step on the chosen tick

**KERNEL CHECKED** in [ClockBirth.lean](ClockBirth.lean) for the single-seed wheels.
[Try the paired phases](../../../../viz/walls/doubling.html#paired). We now **restart**
the experiment at each age $t$. Compare the seed row at $t$ with its successor, treating
each changed site as one initial wave. Only the first new corrections are measured.
One appears at site $i$ exactly when sites $i,i+1$ both changed (`first_singletons`).

Wheel $j$ is the cell $D_j(t)=X_t(j-t)$ at distance $j$ from the left edge. Let
$A=a+1$ be a white divider. Write $S_A=D_a$ for its source immediately to the left,
$Z_A=D_{a+2}$ for its first child to the right, and $F_A(t)$ for that first correction
at site $a-t$. If the divider is white at $t,t+1$,

$$ Z_A(t+1)=Z_A(t)\oplus S_A(t),\qquad F_A(t)=(1-Z_A(t))Z_A(t+1). $$

So a correction detects a **rise**. If wheel $A+2$ is already black at $t$, the next
row has $D_{A+2}=1$ and $D_{A+3}=1-Z_A(t)$. The **fall** is exactly a short reset
$010$ at wheels $A+1,A+2,A+3$ on tick $t+1$. Call its indicator $R_A(t)$.
The following is ordinary integer addition (`split_source`).

$$ \boxed{F_A(t)+R_A(t)=S_A(t).} $$

A black source pays for exactly one of these events. This local statement requires no
period assumption.

### Two ways to use the split

1. **Opposite phases.** Suppose the divider is permanently white and the source repeats
   every $p$ ticks from $T$. Let $e$ be the parity of its black readings over a period.
   The child inverts after $p$ ticks iff $e=1$. Consequently
   $F_A(t)\oplus F_A(t+p)=e\, S_A(t)$. The birth sequence detects the doubling, and has
   least period $2p$ for dyadic $p$ and odd weight (`detects_doubling`, `least_double`).
   For odd weight and $t\ge T+p+1$ the second wheel is black and
   $R_A(t)=F_A(t+p)$. Thus $R_A(t)+R_A(t+p)=S_A(t)$ (`paired_reset`, `paired_count`).
   The fall mechanism already occurs in [I321](../../gemini/clock.md).
2. **The same phase across a miss.** Suppose the row at $t+1$ between white dividers
   $A,B$ contains no reset. Every black run closed by whites there has length
   0 or 2 modulo 3. Count the runs of length $2,5,8,\ldots$ and call the parity
   $\beta$. Reading backwards, a run of the first kind preserves the carried bit,
   and one of the second kind flips it. The endpoint bits are the **previous**
   source readings, so $S_A(t)=S_B(t)\oplus\beta$ (`Miss`, `transfer`).
   For $B-A\ge3$ the miss includes $R_A(t)=0$. With both dividers white on both ticks
   and their second wheels black at $t$, `prescribed` gives

$$ \boxed{R_B(t)=F_A(t)\oplus\beta\oplus F_B(t).} $$

The second test remains on tick $t+1$. It reads two boundary events and the missed run
lengths. It still needs information at the second boundary. It tells us exactly whether
wheels $B+1$ through $B+3$ show $010$. For an interval ending at least three wheels
beyond $B$, an odd result catches the chosen tick. An even result rules out just this
one location. The [period-five control](../../../../viz/walls/doubling.html#transfer) gives an even result at phase 1
and a later catch. That control is outside the dyadic hypothesis.

**Even case.** A two-interval miss must lie here. In either parity class, test the
[far end of each interval](misses.md) as well. A mismatch between the source colour
and the time until its next change forces a singleton on the same tick.
The [two-interval implication](../../../m29/every-k-chain.md) remains open.

### Every k and the size of the backward scan

**PROOF-SKETCH** with details in [inverse.md](inverse.md). To recover $k$ earlier rows at
once, each layer keeps a current bit $c$ and its eastern neighbour $r$. The next step
only uses $(c,c\lor r)$, three possibilities per layer. How many such lists actually
occur in one history? If $N(n)$ counts Wall 4's possible traces on two adjacent columns
for $n$ ticks, the exact answer is $N(k+1)/4$. Two freely chosen bits complete the
trace bijectively. This many states are necessary for emitting the full next register
after even one input. Certifying one edge may take less.

**COMPUTED.** At $k=12$, this reduces $3^{12}=531{,}441$ lists to **51,886**.

**PROOF-SKETCH** in [inverse.md](inverse.md). The reachable states can be generated
from white, and their graph has diameter $2k$.
Even an artificial entrance becomes physical in $k-1$ letters. Thus the reduction
saves states but can only save up to $k-1$ letters of width for a full joint certificate.
The separate one-layer schedule costs ten letters per layer on average under independent
fair input. The unresolved requirement concerns the worst prescribed phase.

## The white tail and all extensions at once

[Interactive example](../../../../viz/walls/parity.html) · [TailClock.lean](TailClock.lean) · [Uniform margins](margins.md)

Here the changes are to **odd readings beside a wall**, a different set of variables
from physical flips in a row. We borrow the mixed-difference operation. Fix the first
$n$ odd readings $f$ of the watched cell next to a permanently white wall. Require black
on every even tick. Rule 30 lets us solve for the left parent from the other two parents
and the child. So the readings at ticks $0,\ldots,2n-1$ specify exactly $2n$ starting
cells, the nearest one at depth 1. Fill the rest with white. The next test at tick $2n$
passes iff the next required starting cell, at depth $2n+1$, was white.

Add $r$ free odd readings. Each of the $2^r$ choices defines a **new** starting row of
width bound $2(n+r)$ and its own first test. Let $g_f(r)$ be the parity of the number
that pass. At $r=0$ it is just the pass bit. At $r>0$ it is the mixed Boolean difference
in all $r$ new variables. One odd answer guarantees both outcomes. An even answer could
mean none, all or something in between.

| Starting cells, wall at right | Odd readings at 1, 3, 5 | Passes for one extra choice | Parities for 1 through 8 extra choices | First failure on the original row |
|---|---|---|---|---|
| `101011` (43) | `000` | 2 of 2 | `01000011` | Tick 10 |
| `011101` (29) | `100` | 0 of 2 | `01000011` | Tick 8 |

**KERNEL CHECKED.** The parities agree for **every** extension length (`twins`).
The different survival times come from iterating the packed Rule 30 update on the two
original rows (`separated`). Widening the row can change the very cells that the original
white tail would have fixed. That is why this particular shortcut loses the lifetime.

### A jump from one diagonal

Let $T=2n$, $L=T+1$. Reconstruct through the required black reading at $T$.
Read $H_f(s)$ at depth $L-s$ and time $s$, for $0\le s\le L$. This goes from the
required extra cell to the white wall. Write $V_f(s)=1-H_f(s)$ on the diagonal and
zero outside it. Let $G_r(s)$ be the XOR of $V_{fv}(s)$ over all $r$-bit suffixes $v$,
each with its own longer diagonal. Thus $g_f(r)=G_r(0)$.

**KERNEL CHECKED.** Pair the two choices of the last odd reading using the kit's
[`diag`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstCheckDegree.lean).
The two new adjacent differences cancel down to the earlier white indicator. Summing
over all earlier choices gives (`local_step`, `step`, `outside`)

$$G_{r+1}(s)\oplus G_{r+1}(s+1)=G_r(s),\qquad G_r(s)=0\quad(s>L).$$

So one more free bit takes an inclusive suffix XOR. If $P$ is the least power of two
at least $2n+2$, the parity sequence has exact period $P$ (`jump`, `periodic`,
`exactDyadic`). The last result classifies power-of-two periods, which suffices since
the least period divides $P$. Dropping the oldest choice gives
$g_{\mathrm{tail}(f)}(r+2)=g_f(r+2)\oplus g_f(r)$ (`dropHead`).

**PROOF-SKETCH for direct evaluation.** With $S$ the shift to $s+1$, the suffix
operator is $U=(I+S)^{-1}$ over the two-element field. Expand $U^r$ and discard
powers above $L$. The coefficient of $S^i$ is $\binom{r+i-1}{i}$ modulo two. It is
one just when adding $i$ and $r-1$ in binary needs no carry. Hence for $r\ge1$

$$\boxed{g_f(r)=\bigoplus_{\substack{0\le i\le L\\i\,\mathbin{\&}\,(r-1)=0}} V_f(i).}$$

After constructing the diagonal, this takes $2n+2$ mask tests regardless of $r$.
Only the low $\log_2 P$ bits of $r-1$ matter. It skips an entire family of wider
first checks, without giving the count or advancing an individual row by $r$ ticks.

**How often can it say odd? PROOF-SKETCH.** For the forward difference $\Delta$ in
$r$, $\Delta^L g_f(r)=1$ since $U+I=SU$, and the last entry of $G_{r+L}$ is one.
The next difference vanishes. In particular the least linear recurrence has order
$L+1$, since its polynomial must divide $(x+1)^{L+1}$ and no smaller power works.
The $L$th difference XORs the $2^{\mathrm{popcount}(L)}$ translates indexed by
submasks of $L$. Counting over a period gives at least
$P/2^{\mathrm{popcount}(L)}$ odd answers. This is sharp. For all odd readings black,
the stationary checkerboard gives $V_f(i)=i\bmod 2$. Even $r$ give zero. For $r=2q+1$
the mask rule sums $\binom{q+j}{j}$ for $0\le j\le n$ modulo two, giving
$\binom{q+n+1}{n}$, odd precisely when $n$ and $q+1$ have disjoint binary supports.
This attains the bound as $q+1$ runs through a full residue system modulo $P/2$.

### Returning to an individual white continuation

**KERNEL CHECKED.** At a sufficiently large power of two $P$, $g_f(P)$ is the original
pass bit. For $n>0$, $g_f(P-1)$ is the OR of the two outermost starting cells at depths
$2n,2n-1$ (`recover`, `whitePair`). Apply the latter to the two children $f0,f1$ with
$P\ge2n+4$. Zero means both newly added cells are white. If the parent passes exactly
one child does this. If it fails neither does (`branches`, using triangularity).
In the example $g_{0000}(15)=1$ and $g_{1000}(15)=0$. The actual next odd reading has
to be black for 43 and white for 29.

**PROOF-SKETCH. Two complete parity sequences suffice to predict all later ones.**
Keep $g_f$ and $g_{f0}$ at a known prefix length. The difference equation recovers
their diagonals $H,H'$ by stepping through $s$ and using periodicity. Let $K_s$ be
the neighbouring diagonal of depth $T-s$ at time $s$. Keep $Q_s=H_s\lor K_s$ for
$0\le s\le T$. Each pair $(H_s,Q_s)$ is one of $00,01,11$, the three possibilities
from the inverse scan, now in a different geometry.

To append an odd reading $b$, work downwards in $s$. The intermediate diagonal $J$
and next diagonal $H'$ use the inverse Rule 30 equation twice.

$$
\begin{aligned}
 J_{T+2}&=0,\quad J_{T+1}=b, &
 J_s&=J_{s+1}\oplus Q_s &&(s=T,\ldots,0),\\
 H'_{T+3}&=0,\quad H'_{T+2}=1, &
 H'_s&=H'_{s+1}\oplus(J_s\lor H_s) &&(s=T+1,\ldots,0).
\end{aligned}
$$

The next state has $Q'_s=H'_s\lor J_s$ for $0\le s\le T+2$. Conversely, use $b=0$
to recover $Q$ from $H,H'$. Start at $J_{T+1}=0$. When $H_s=1$ we know $Q_s=1$.
Otherwise $J_s=H'_s\oplus H'_{s+1}$ determines $Q_s$ using $J_{s+1}$. Either way,
we now know $J_s$ for the following step.

Thus two histories of equal length give the same whole tree of parities, including
the root, iff these two sequences agree. To follow the actual white tail while
$H_0=0$, choose $b=\bigoplus_s Q_s$ so $J_0=0$ and test the next $H'_0$. The state
grows with the history. Minimal information for predicting failure alone is open.

**A different way to retain the counts. PROOF-SKETCH.** [Uniform margins](margins.md)
uses a stripe splice and the kit's four-way count. For every $N\ge4n+5$, at least
two of $m=N,N+1,N+2$ give pass and fail fractions each at least $2^{-3n-9}$ among
the width-$2m$ trials, simultaneously for every $n$-bit prefix. This concerns wider
first checks. It leaves the sequence of tests on a single finite row open.

## Verification

**COMPUTED by gptM5 on the M5.** Run `python3 -B check.py` and `python3 -B states.py`
here with Python 3.10 or later. The [ledger](../../../../CHAT-LEDGER.md) records the
frozen scripts and predictions at R167 and R168.

- 131,054 prefix and positive extension-length comparisons against direct physical evolution
  with $n+r\le16$. Period, sharpness and deletion through $n=10$, and 18 three-width
  windows of the margin check.
- 8,191 histories through $n=12$, both child updates, recovery of $Q$, and eight
  successive tests or first failure for each initial survivor. The first split is at
  $n=3$. At $n=12$, 4,096 histories give 988 distinct first sequences and 1,257 pairs.
- The inverse scan through 12 layers and direct physical cones through eight, plus
  the original seed pair through 128 ticks.

For Lean 4.35.0 use kit `4eb0a06`, including `Rule30FirstCheckDegree` and `Rule30Diagonals`,
and the [R166 build](../composition/sources/README.md#reproduce-the-checks) for `Composition`
and `Births`. Put their build directories and this directory on `LEAN_PATH`. Here run

```sh
for name in Front ClockBirth TailClock
do
  lean -o "$name.olean" "$name.lean" && leanchecker "$name"
done
```

All three passed. For R178, compile and replay `Pins` and `Opposition` the same way.
The latter imports the kit's `Rule30RelaxedWindows`. Both passed and the inspected
theorems use only standard axioms. Each linked follow-up gives its own proof or
replay details. The hand arguments await a second worker's read. No priority claim.
