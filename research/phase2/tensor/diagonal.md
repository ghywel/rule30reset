# If the centre repeats, how far can it hide the age?

**R254–R257.** The finite diagonal identity and simultaneous flip are Lean checked.
The counting and arithmetic tensor arguments below are proof sketches. They depend on the
quoted kit theorems and the two geometry preprints. We assume neither a distribution of cell
colours nor independence between columns.

## One tick, many places to look

Use $Y_t$ for the centre, $B_t$ for the cell one step west, $Z_t$ for the cell one step east.
Write $X_d(s)$ for the cell $d$ steps west at date $s$. White is 0. Read a date $t$ along

$$
V_D(t)=(Z_t,\ B_t,\ X_2(t-1),\ X_3(t-2),\ldots,\ X_D(t-D+1)).
$$

A movement one step west also costs one tick backwards. The last $D$ entries form a diagonal
in a spacetime picture. They need not agree with one another.

Take two recordings with the same centre history. At the first offset where their $B$ bits
differ, **every available entry of this vector reverses colour at once**. At offset $i$ this
includes all depths $d\le i+1$, provided we saw the
next centre tick too. The centre at that offset is white. For a concrete example, compare a blank row to one with two black seeds at
$-4,+4$. At ticks 0 through 4 both centres stay white. At tick 3 the two inner
fronts reach $-1,+1$, so the two black inputs cancel at the next centre tick.
The readings $(+1,3),(-1,3),(-2,2),(-3,1),(-4,0)$ are $00000$ against $11111$.
That example uses different rows. The argument below gives a compulsory comparison
within the single-seed orbit under the clock hypothesis.

Here is the mechanism. The rule and the first two inverse steps give

$$
Y_{t+1}=B_t\oplus(Y_t\lor Z_t),\qquad
X_2(t-1)=B_t\oplus(B_{t-1}\lor Y_{t-1}),
$$
$$
X_3(t-2)=X_2(t-1)\oplus(X_2(t-2)\lor B_{t-2}).
$$

Every further inverse step introduces only older information into the correction. At depth $d$
the new $B_t$ enters exactly once by XOR. All other inputs are determined by the preceding
$d-1$ values of $B$ and the centre history on those dates. At a black centre $B_t$ was already
forced. At a white centre it equals $Y_{t+1}\oplus Z_t$. This is the first-difference principle
of [WesternReferences, Visibility](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean#L1262-L1289)
applied at each shifted time origin. See [Delayed.lean](Delayed.lean), especially
`delayedXor`, `delayedCover` and `delayedWitness`.

Thus **one reading per white tick** suffices once the short initial history is supplied. Switch
depths at will, provided the schedule is common or determined from what was already decoded.
A black tick costs no reading. With no initial history, start at $d=1$ and never take $d$ larger
than the number of dates seen, including the present date. Each tick permits one more depth.

The observer can even replace the vector by a single Boolean report $f$ satisfying
$f(\neg v)=\neg f(v)$, with the negation on the left flipping every input. This is the usual
self-duality condition. The two possible vectors on a white tick are complements, so their
reports differ. An odd majority, a single coordinate or a parity of an odd selection works.
The parity of $B_t,Z_t$ is a sharp warning. On the white dates it just says $Y_{t+1}$.

## A forced common change on the actual orbit

Suppose the centre has period $p>0$ from $T$. Choose $S\ge T$, $D\ge1$. In the first $D-1$
dates from $S$ let $w$ be the number of whites. There are at most

$$
K=\min\left(2^w,\ \left\lfloor 24(63/53)^{D-1}\right\rfloor\right)
$$

different initial $B$ histories of that length among starts $S+jp$. The first bound just uses the
forced black dates. For the second, the word $Y_t\lor Z_t$ is in bijection with $B_t$ given the
centre and its successor. Apply [SevenCellChannel.genuine_channel_bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean#L1221-L1231)
to the common centre word. No seven-site independence is assumed.

Consider **any** $K+1$ distinct nonnegative indices $j$. Two starts $a<b$ have the same
initial history. Their $B$ sequences must disagree before offset $b$. If they did not,
the two matching centre and mask records would reconstruct the same colour at depth $b$
from each start. The later seed row has a black left edge there and the earlier row has
white exterior. This is [MaskedJen.window_jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean#L168-L179).
At the first difference $i$ we have $D-1\le i<b$. At the two dates $a+i,b+i$ the vectors
$V_D$ are complements by the preceding argument.

Take $j=0,\ldots,K$. This gives a multiple $kp$ with $1\le k\le K$ and a white endpoint

$$ S+D-1\le v<2(S+Kp),\qquad V_D(v+kp)=\neg V_D(v). $$

The $2^w$ version is `simultaneousLag` in Lean. This is a statement about two dates of
the **same seed orbit**. There is no intervention or externally flipped input.

**Many possible lags.** Fix the phase of $S$ and send $S$ to infinity in steps of $p$.
Call a positive multiplier good if this simultaneous change occurs arbitrarily late on a
white date. The differences of every $K+1$ distinct indices include a good multiplier,
by the finite pigeonhole principle. In particular the good multipliers have lower density
at least $1/K$. Take a maximal set $A$ of nonnegative integers with no good pairwise
difference. It has at most $K$ members. Every integer greater than $\max A$ lies in
$a+G$ for some $a\in A$, where $G$ is the set of good multipliers. Thus the gaps in $G$ are eventually bounded, and counting up to $m$ gives the density bound. There is no assertion that multiplier one must work.

In particular no fixed self-dual report, masked to a constant on black dates, can be
eventually periodic. Otherwise use a common multiple of its period and the centre period
as $p$ in this argument. [Aligned.lean](Aligned.lean) proves this for the whole class. This includes arbitrarily distant fixed western columns sampled
only on the dates shifted by the future white mask.

## All recording sizes at once

Fix $D\ge2$ and $N\ge1$. Take $N$ starts $a_j=S+jp$, $0\le j<N$. Use
$L=S+(N-1)p$. All see the same centre word at offsets $0,\ldots,L$.
Collect these records independently at the indicated locations.

* At $+1$, record $Z$ on white offsets $0\le i<L$.
* At each $-d$, $1\le d\le D$, record $X_d(a_j+i-d+1)$ at the white offsets
  $D-1\le i<L$. Every observer has the same list of offsets at its site.
  No absolute clock or starting index is included in any output.

The eastern record distinguishes all $N$ starts by the edge argument. Partition the
starts by the $D-1$ initial $B$ bits solely for the proof. There are at most $K$ classes.
**Within each class, every single western observer distinguishes every start.** The
first differing offset $i$ above is in the recording window. All $D$ reports differ at
that very index. This works for every $N$, including when a class has only one member.

An observer without that initial history has at most $K$ possible ages per record among these starts.
If the first $D-1$ dates from each start are black there is just one class. More generally
the chance of an arbitrary uniform start belonging to a class smaller than
$\epsilon N/K$ is at most $\epsilon$. The argument does not promise to infer an
initial history for free.

## Arithmetic tensor geometry with a growing number of sites

The placement is one explicit cost model. Put the eastern reader at $(1,0)$ and the
western readers at $(-d,1-d)$. These are the actual offsets of the corresponding
observations in $V_D$. The sites lie along two sides of a triangle. Half its perimeter is

$$
W_D=\frac{2+\sqrt2(D-1)+\sqrt{2D^2+2}}2.
$$

Form $Y_N$ by summing, over the $N$ starts, the tensor product of the basis vectors
for their observed words. The norm is $\sqrt N$ since the eastern words distinguish
all starts. A wire of dimension $m$ between two sites costs their distance times
$\log_2 m$. Local complex linear maps are free. Charge the largest sum of wire costs in one
summand. Use at most $N^{o(1)}$ summands. Allow

$$
Y_N=Z_N+G_N+E_N,\quad Z_N\in 2^{-b_N}\mathbb Z,\quad
G_N\in2^{q_N}\mathbb Z,\quad b_N/q_N\to0,\quad
\|E_N\|_F/\sqrt N\to0
$$

entrywise for the two lattice conditions, with integer $b_N\ge0,q_N\ge1$.
Here $Z_N$ is represented by the wires. This is the model of
[Arithmetic tensor geometry, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
The parameter going to infinity is the number of possible starts. We do not take
independent tensor powers of a small fraction of the records.

**Price.** For $D=o(\log N)$, including any fixed $D\ge2$, the optimal cost to leading
order is
$$ (1+o(1))W_D\log_2 N. $$
More generally the lower bound is $W_D(\log_2 N-\log_2 K-o(\log N))$.
This can still give a positive fraction at depths proportional to $\log N$.

**Why the bound survives errors.** Project on the eastern coordinate onto each class of
starts separately. The squared errors add across the disjoint blocks. Classes of size
$m\ge N/(2K)$ carry at least half the total squared norm. Some such class has squared
error $o(m)$. Keep just the words occurring in that class at each other site. All
dictionaries are now injective. Local permutation gives a full $m$-label diagonal.
The dyadic lattice conditions survive both steps.

There is a dimension issue when $D$ grows. The count of coordinates in the inequality
from the paper would contain $m^{D+1}$. Instead, at each site other than the three
corners, contract with a vector of independent uniform signs, independently across sites.
Every label in the target diagonal acquires just a sign. Repair those signs at one
corner. For the error, any two terms with different contracted tuples have expected
cross term zero. The expected squared norm after contraction is its previous squared
norm. Some choices therefore leave relative error $o(1)$. All maps use integers and
the wire cost cannot increase. Contracted sites have trivial output factors.

The three-corner diagonal now has $m^3$ coordinates. In inequality (1.1) both error
coefficients tend to zero, the diameter is at most $W_D$, and the constant term is
$W_D\log_2 3$. The price of a shared label is $W_D\log_2 m$ by
[Euclidean geometry in the asymptotic spectrum of tensors, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf).
The price of a sum is bounded by the largest term price plus $W_D$ times the logarithm
of the number of terms, by direct sum and local restriction. Keeping the original
placement with the trivial factors leaves the same hull. These estimates give the
claimed lower bound. Explicitly, with $R$ terms and $\delta=\alpha+\beta$ in (1.1),
the largest cost is at least $W_D((1-4\delta)\log_2 m-\log_2(3R))$. The cost of projecting onto an exponentially rare subset would
not follow from the same argument.

**Matching exact construction.** One can make the $N$-label diagonal around the perimeter
and then change each local label to its record, even when that map merges labels.
Here are details allowing $D$ to grow. Order the $D+1$ sites cyclically, including
all intermediate sites on the western side. Place a wire on each consecutive edge.
Choose $A\subset[0,M)$ with the property that $D$ elements of $A$ average to another
member of $A$ only when all are equal, allowing repetitions. Give the wires labels
$x_0,\ldots,x_D$ in $[0,(D+1)M)$. At the first $D$ vertices keep only consecutive
differences $x_i-x_{i-1}\in A$, and at the closing vertex require $x_D-x_0\in D\cdot A$
where $D\cdot A=\{Da:a\in A\}$. All steps use a single slope. Each adjacent pair
determines the slope and intercept and thus the whole tuple. Restrict $x_0<M$.
There are $M|A|$ labels and any surplus can be dropped consistently at every vertex.

For completeness choose $h$ digits in base $Du$, each digit between $0$ and $u-1$,
and keep a most frequent squared Euclidean length of the digit vectors. With
$M=(Du)^h$ this gives $|A|\ge u^h/(1+h(u-1)^2)$. There is no carry in a $D$-term sum,
and equality in the convexity bound for squared length forces equal vectors.
Set $h=\lfloor\sqrt{\log_2 N/\log_2(D+1)}\rfloor$ and
$u=\lceil(N(1+h))^{1/(2h-2)}\rceil$ for large $N$. Then $M|A|\ge D^h u^{2h-2}/(h+1)\ge N$ and
$\log_2((D+1)M)=\tfrac12\log_2 N+o(\log N)$ when $\log D=o(\log N)$.
The total wire length is the perimeter $2W_D$. This proves the upper bound with
one exact summand. It is the sphere construction from the [three-reader argument](price.md)
with a longer cycle.

## Where the argument stops

Collinear readers contribute no new perimeter once the extreme observers are fixed.
Most of the asymptotic cost here is already accounted for by the remote pair. The
extra cost from the third corner is meaningful at fixed depth. At growing depth our
error estimates can exceed that extra amount.

The counting result is specific about the single seed and the common schedule.
The wire bound alone cannot disprove a clock. An unrestricted history with enough
preloaded information can pay the same price. Even for the seed, free local maps can
contain the whole lookup table. A contradiction would require an independent upper
bound under the **same** observations and costs. The termwise equality of prices
is no lower bound on the time for one centre digit.
