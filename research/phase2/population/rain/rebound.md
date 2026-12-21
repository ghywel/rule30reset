# After a population shock

**PROOF-SKETCH. Hand proofs for any finite nonempty Rule 30 row in white space.**
The single seed goes from 39 black cells at tick 31 to 26 at tick 32
and straight back to 39 at tick 33. Even after scrambling the order of
the black runs and white gaps of row 31, the second change must be a
gain of at least six. Recovering **exactly** thirteen depends on their
arrangement.

Write $P,Q,U,V$ for four successive populations and $a=Q-P$, $b=U-Q$.
Count births $B$, survivors $S$, deaths $D$ and empty pairs $E$ on the
first transition, including one white site beyond each end of the
parent's occupied interval. Primes refer to the next transition.

## The age of the newborns predicts the next change

Split the $B$ newborns into $J_0,J_1,J_{2+}$ according to their remaining
lifetimes. These are **zero, one, and at least two extra ticks** after
birth. Let $H$ count the parent's horizontal `101` patterns. Let $C$
count those that disappear on the first step, and put $K=B/2$.
Then

$$
D'=K+J_0,\qquad B'=2(C+J_1),\qquad H'=H-C+J_{2+}.
$$

In particular the rebound is $b=2(C+J_1)-K-J_0$. Knowing the
newborns' life classes only requires the parent row.

**Proof.** Read the parent as blocks of $r$ black cells followed by
$g$ white cells. Set the final $g=\infty$. There are $R$ black runs,
$H$ one-white gaps, and $K=R-H$ gaps of length at least two, counting
the exterior once. Each long gap supplies a birth at each end. For
the exterior these are the two new edge cells. Each black run keeps
its first cell. These are the [one-step census laws](../Census.lean).

* Of those $R$ original survivors, exactly $K$ now have a newborn
  just west of them and will die. Add the $J_0$ newborns dying with
  them. This gives $D'$.
* For $g=1$ the child has a white gap of length $r$ between the two
  surviving run starts. The old `101` disappears exactly when $r\ge2$,
  in which case the gap supplies a pair of births on the next step.
* For $g\ge2$ there are $r-1$ whites between the survivor and the
  western newborn, then $g-2$ whites between the newborns. The
  eastern newborn is adjacent to the next survivor. Each gap of
  length at least two supplies a pair of births next time. The first
  qualifies exactly for $r\ge3$, the second for $g\ge4$. These are
  precisely the two ways a newborn lives for two ticks according to
  the [lifetime table](../lifetimes.md). The exterior contributes
  one pair in place of the unbounded gap, and the new left edge
  lives for two ticks. This proves $B'$.
* Gaps of length one in the child are the old `101` patterns that
  persist and the new ones from $r=2,g\ge2$ or $g=3$. Each of the
  latter has one newborn living for at least three ticks at its
  eastern end, as in [Rain.lean](Rain.lean). This gives $H'$.

## Add one entry per parent block

The contribution to $a$ is $1-r$ for $g=1$ and $3-r$ otherwise.
For $b$ use the table below, including the last run in the last column.
It follows by subtracting the two event formulas above.

| Black length $r$ | $g=1$ | $g=2$ | $g=3$ | $g\ge4$ |
|---|---:|---:|---:|---:|
| 1 | 0 | −3 | −2 | 0 |
| 2 | +2 | −2 | −1 | +1 |
| ≥3 | +2 | 0 | +1 | +3 |

Every block contributing a loss to $a$ contributes a nonnegative
amount to $b$. But **the rebound contribution stops growing at three
black cells**, even if the loss is arbitrarily large. The second row
change can still be negative overall. For example `111100100100111111111`
has blocks $(4,2),(1,2),(1,2),(9,\infty)$ and falls
$15\to12\to9$.

### Sharp bounds when the run lengths are known but their order is lost

Let $A$ count runs with $r\ge2$, $G_2$ count gaps of length two and
$G_4$ count gaps of length at least four including the exterior.
Give black runs costs $c(1)=1$, $c(2)=2$, $c(r)=0$ for $r\ge3$.
The table rearranges to

$$
b=2A-K-G_2+2G_4-\sum_{g\ge2} c(r).
$$

Only the final sum depends on the pairing. Subtract the $K$ largest
costs for the minimum and the $K$ smallest for the maximum. Both are
attained. Place the chosen runs before the long gaps, including one at
the end, and the other runs before the one-white gaps. The first
change $a$ stays fixed under all these arrangements.

### Tick 32 worked through

Here is the full grouping of the blocks at tick 31. The change columns
include multiplicity.

| $(r,g)$ | Count | Into 32 | Into 33 |
|---|---:|---:|---:|
| $(1,1)$ | 3 | 0 | 0 |
| $(1,2)$ | 2 | +4 | −6 |
| $(2,1)$ | 3 | −3 | +6 |
| $(3,1)$ | 1 | −2 | +2 |
| $(4,1)$ | 1 | −3 | +2 |
| $(4,2)$ | 1 | −1 | 0 |
| $(4,5)$ | 2 | −2 | +6 |
| $(9,\infty)$ | 1 | −6 | +3 |
| **Total** | **14** | **−13** | **+13** |

The nine-black run accounts for six of the thirteen lost and only three
of the thirteen regained. The three two-black runs before one-white
gaps contribute six to recovery. So do the two four-black runs before
five-white gaps.

Here $A=9,K=6,G_2=3,G_4=3$, giving a base of 15. There are six
costs of zero, five of one and three of two. The six largest sum to
nine and the six smallest sum to zero. Hence the bounds **+6 to +15**.
Two singletons and no doubles precede long gaps in the actual row,
giving $15-2=13$.

Equivalently, the twelve newborns split as $(J_0,J_1,J_{2+})=(5,7,0)$.
Five old `101` patterns disappear. The next tick has $2(5+7)=24$
births and $6+5=11$ deaths. Thus the exact recovery occurs even though
**none of the tick 32 newborns starts a new horizontal 101**.

## What the four event totals alone can force

The first census gives $R=S$, $K=B/2$, $H=R-K$, $D=P-R$ and $X=E-H$.
Here $X$ counts the white cells in excess of two in the $K-1$ long
internal gaps. Think of $D$ as the excess black cells after putting
one in every run.

Start $b$ at $-3(K-1)$, the table for singleton runs and minimal gaps.
Each extra allocation of $n$ cells in one run or gap adds a bonus.

| Where the extra cells go | Number of choices | Bonus for $n=0,1,2,3,\ldots$ |
|---|---:|---|
| Black run before one white | $H$ | $0,2,2,2,\ldots$ |
| Black run before a longer gap | $K$ | $0,1,3,3,\ldots$ |
| Long internal white gap | $K-1$ | $0,1,3,3,\ldots$ |

For $m$ choices of the second bonus type and $n$ cells define

$$
L_m(n)=\begin{cases}n& n\le\min(m,2),\\3&\text{otherwise},\end{cases}
\qquad
M_m(n)=\left\lfloor\frac{3\min(n,2m)}2\right\rfloor .
$$

These are the exact minimum and maximum. For the minimum compare all
singles with putting everything in one place. For the maximum put down
pairs first, then at most one single, discarding any further surplus
into a saturated choice. When $m=0$ only $n=0$ is needed.

Add the following bonuses to $-3(K-1)$ to get the sharp endpoints.

| Endpoint | Black bonus | White bonus |
|---|---|---|
| Minimum | $\min(D,2)$ if $H>0$, otherwise $L_K(D)$ | $L_{K-1}(X)$ |
| Maximum | $2\min(D,H)+M_K(\max(D-H,0))$ | $M_{K-1}(X)$ |

For the minimum when $H>0$, a single extra black can cost one before a
long gap, while two or more can all go before one white for two. For
the maximum fill the first $H$ available black slots with one each as
far as possible. No removed marginal bonus elsewhere could exceed two.
The black and white allocations are independent, so these extrema are
attainable by finite rows. The claim concerns the endpoints. Intermediate
integers need not all occur.

Into tick 32 the census is $(B,S,D,E)=(12,14,25,14)$, giving $H=8$
and $X=6$. The minimum is $-15+2+3=-10$ and the maximum is
$-15+34+9=28$. The census alone leaves both signs possible. The run
lengths resolve the sign.

## Sharp limits on sustained growth

### Two consecutive changes

Block by block the table gives

$$
b\le\min\{P,(3P-Q)/2,2D\}.
$$

Each bound is attained exactly when every block is in its list.

| Bound attained | Allowed blocks |
|---|---|
| $b=P$ | $(2,1)$ or $(3,g\ge4)$ |
| $2b=3P-Q$ | $r=1$ or $3$, always $g\ge4$ |
| $b=2D$ | $(1,1)$, $(1,g\ge4)$ or $(2,1)$ |

In particular, a row of isolated black cells can grow but cannot grow
again on the following tick. And $2U\le3P+Q$ implies that at least
one of $Q/P,U/Q$ is at most **3/2**. If both ratios are at least $c$,
then $2c\le1+3/c$. The row `10000111` attains $4\to6\to9$.

### Three consecutive changes

The sharp supremum of $\min(Q/P,U/Q,V/U)$ is **1.399014443…**,
the positive root $\rho$ of $12\rho^3+21\rho^2-40\rho-18=0$.
The key inequality is

$$
12V+21U\le18P+40Q.
$$

If all three ratios are at least $c>0$, divide by $Q$ to obtain
$(12c+21)c\le18/c+40$. The two sides increase and decrease
respectively, proving the bound.

**A short certificate from the block table.** Apply the table one row
later. A child block of black length $s$ followed by a positive gap $h$
contributes $33(1+2[h\ge2])+12b(s,h)$ to $12V+21U$,
where brackets are indicators and $b(s,h)$ is the table entry. This
gives these scores.

| Child run $s$ | $h=1$ | $h=2$ | $h=3$ | $h\ge4$ |
|---|---:|---:|---:|---:|
| 1 | 33 | 63 | 75 | 99 |
| 2 | 57 | 75 | 87 | 111 |
| ≥3 | 57 | 99 | 111 | 135 |

Read the child from one original survivor to the next. The white
spacings after successive black cells are $[r]$ for $g=1$ and
$[r-1,g-2,0]$ otherwise. The final infinite spacing leads back to
the leftmost newborn for counting only. It separates runs completely.
At each zero spacing increase the running black length by one, capping
at three. At each positive spacing take the score above and reset the
length to one. At the first survivor the length is two because the new
left edge stands immediately before it.

For each parent block subtract its budget $18r+40(1+2[g\ge2])$ from
the scores collected during its spacings. The largest possible excess
for each entering length is as follows.

| Entering length | $g=1$ | $g=2$ | $g\ge3$ |
|---|---:|---:|---:|
| 1 | −13 | −111 | −12 |
| 2 | −1 | −99 | 0 |
| ≥3 | +23 | −75 | +24 |

To verify the maxima it suffices to try $r=1,\ldots,5$ and use
$g=6$ for the last column. Larger $r$ costs more with the same score
and larger $g$ has no effect. For example, entering at two with
$(r,g)=(3,6)$ gives spacings $[2,4,0]$ and excess
$75+99-54-120=0$.

An entering length of at least three occurs only after $g=2$, whose
slack of at least 75 covers any excess of at most 24 on its one
successor. All other excesses are nonpositive. This proves the
inequality. Equality excludes $g=2$, then excludes $g=1$. Checking
the zero in the middle row leaves precisely $r\in\{2,3,5\}$ and
$g\ge6$ throughout.

**Sharpness.** A single run of length 2, 3 or 5 gives $(P,Q,U,V)$
equal to $(2,3,4,6)$, $(3,3,6,4)$ or $(5,3,6,7)$ respectively.
Gaps of at least six allow the counts to add for all three ticks.
Take proportions $x=3-3\rho/2$ of length two, $z=3(2-\rho^2)/(4\rho)$
of length five and $1-x-z$ of length three. All are positive.
Their weighted average gives $Q/P=U/Q=\rho$, and equality in the
inequality gives $V/U=\rho$ too. Approximating those proportions by
rational numbers produces finite rows approaching the bound.
By the rational root test a rational root would have denominator
dividing twelve. There is no such fraction strictly between 1.39
and 1.40, so finite rows cannot attain the bound. The examples establish sharpness over
arbitrary finite parents. They need not occur in the single seed.
