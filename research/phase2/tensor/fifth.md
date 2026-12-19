# Five columns carry one aperiodic signal if the centre repeats

**Conditional result.** Suppose the centre of single-seed Rule 30 eventually
has period $p>0$. There is a stride $P$ divisible by $p$ and a white centre
phase $t=T+Pk$ for which the bit at $(-1,t)$ is not eventually periodic
in $k$. At four other distinct sites, each at a fixed time offset, it
recurs exactly or complemented. The five sites all lie between $-5$ and
$+2$. The earliest copy is at most four ticks before $t$. The sites and
signs stay fixed across the progression.

[Entry.lean](Entry.lean) and [FifthLocal.lean](FifthLocal.lean) prove the
local identities below. [Phases.lean](Phases.lean) and [Five.lean](Five.lean)
prove the full implication. The argument uses the aperiodic phase and linear
complexity methods of
[Rule30WhitePhaseComplexity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30WhitePhaseComplexity.lean).

## Picking a phase

From west to east write $u,v,x,a,b,y,z,w$ for sites $-5$ through $+2$.
Subscript $j$ means time $t-j$. Thus $b_0$ is our candidate and $b_{-1}$
is the next bit at its site. A white centre has $y_0=0$.

The neighbour $b$ cannot be eventually periodic together with $y$ by
the left-edge argument of Jen. At least one of the $p$ phase streams
of $b$ is therefore aperiodic, since finitely many eventually periodic
streams interleave to an eventually periodic stream. Call its phase
**active**. An active phase has white centre, since at a black centre
$b_0=\neg y_{-1}$. The clock must contain black too. On an all-white
tail $z$ would be nondecreasing by the update $z_{-1}=z_0\lor w_0$,
and $b_0=z_0$ would eventually be constant.

We may always freeze one eventually periodic stream while preserving
another active one. Discard a finite prefix and split into residue classes
modulo the period of the first. It is constant on each class and the second
remains aperiodic on at least one. This accounts for allowing a multiple
of $p$.

Pick an active phase immediately after an inactive phase, so $b_1$ can
be frozen. Necessarily $b_1=y_1$. Otherwise $y_0=0$ forces $y_1=0$ and
$z_1=1$, hence $z_0=1$ and $b_0$ is fixed. Now the four copies are

$$
b_0,\qquad z_0=b_0\oplus y_{-1},\qquad
a_1=b_0\oplus y_1,\qquad x_2=b_0\oplus y_2.
$$

If $y_1=0$ we also have $z_1=0$, so **$w_1=z_0$** gives the fifth.
Otherwise we are at the start of a white run. The inverse rule
$a_j=b_{j-1}\oplus(b_j\lor y_j)$, iterated westward, gives

$$v_3=b_0\oplus y_2\oplus(\neg y_2\lor y_3\lor b_3).$$

Thus **$v_3$** works unless the centre reads $0110$ in chronological
order and $b_3$ is active. If $b_3$ is inactive we can freeze it as above.

## The exceptional word supplies a second place to look

The earlier white in $0110$ is the last white of the preceding run.
Starting there, walk backwards through consecutive active phases to
the first of them. This terminates since the clock contains black. Move
the time origin $t$ to that first active phase. If the preceding tick
is white, use $w_1$ as before. If the preceding tick is black and the
two ticks before the chosen white are not both black, use $v_3$.

The remaining case starts with two blacks, then a whole run of active
whites, then two blacks. Write $L$ for the length of this run. Three
short identities close all cases.

| Centre word from time $t-2$ | White tick to sample | Extra copies |
| --- | --- | --- |
| $11011$ | first | $u_2=b_0\oplus y_{-3}$ |
| $110011$ | first | $u_2=b_0$ |
| $11000$ | third | $x_0=b_{-2},\ v_1=\neg b_{-2},\ u_2=b_{-2}$ |

In the third line the other two sites are $b_{-2}$ and
$z_{-2}=b_{-2}\oplus y_{-3}$. The third white is active by construction.

For the cancellation, put $c_i=b_{-i}$. The initial $110$ forces
$b_2=0$, $b_1=1$, $a_2=0$ and $a_1=x_2=\neg c_0$. Hence
$x_1=\neg(c_0\oplus c_1)$, $v_2=c_1$ and

$$u_2=x_0\oplus(x_1\lor a_1)\oplus(c_1\lor\neg c_0).$$

For $L=1$ we have $c_1=0$, $c_2=\neg y_{-3}$ and
$x_0=\neg c_2\oplus c_0$. For $L=2$ we have $c_2=0$ and
$c_0c_1=0$ because $z$ is nondecreasing through the whites and
the final white has $c_1=\neg z_{-1}$. Thus $x_0=c_0$. In both
short cases the two OR terms cancel. For $L\ge3$ we have
$c_0\le c_1$ by the same monotonicity, giving $x_0=c_2$ and both OR
terms equal to one. In particular $v_1=\neg c_2$.

## What the five copies imply

After any common deletion of samples, the aperiodic bit has binary
linear complexity strictly above $N/2$ for arbitrarily large prefix
lengths $N$. Even the raw streams reach $\lceil N/2\rceil$ together for arbitrarily large $N$.
Indeed any recurrence of order $L$ on $N$ raw bits gives the same recurrence
on the first $N-1$ one-step differences. Apply the strict half bound to those
differences and add one date. Any
nonempty finite chain of XOR differences at positive lags cancels the
signs and preserves aperiodicity. The five differenced streams are
then identical and exceed $N/2$ together infinitely often. [FiveAges.lean](FiveAges.lean) also proves that for arbitrarily large $N$, each of
the five sites can distinguish the first $N$ starts in that progression from $N-1$
samples. This uses the nonperiodic direction of [Bugeaud and Kim, Theorem 2.3](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=4)
proved in [Ages.lean](Ages.lean). These recording lengths and the high-complexity
lengths need not be the same. These are statements about the sampled streams. They give no contradiction to
a repeating centre by themselves.
