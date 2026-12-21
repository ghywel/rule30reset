# How much activity must the single seed sustain?

**PROOF-SKETCH.** The inputs cited below are in Rule30PrizeKit at
[95a302d](https://github.com/WolframInstitute/Rule30PrizeKit/tree/95a302d/lean/Ruliology/CellularAutomata).
The event counts use [Census.lean](Census.lean). The deductions here
have not been formalised.

Write $x_t(u)$ for the bit at site $u$ on row $t$, and $P_t$ for that
row's black population. A *parent date* $t$ means the transition into
row $t+1$. On $[-t-1,t+1]$ compare the **same physical site** on the
two rows. Denote the four counts by $B$ (birth), $D$ (death), $S$
(survival) and $E$ (empty on both rows). Subscripts are parent dates.
For a window of transitions, use the same letters for their totals.

For every starting date and every $n=2^k$ consecutive transitions, $k\ge1$,

$$
B\ge (k+3)n/4,\qquad D\ge (k+1)n/4,\qquad
E\ge (k-2)n/14,\qquad S\ge 5\cdot3^k/567.
$$

In particular births, deaths and empty pairs each total
$\Omega(n\log n)$ and survivors total $\Omega(n^{\log_2 3})$.
For other lengths use the largest power of two that fits. These are
lower bounds. They leave open whether each total over the first $n$
ticks is asymptotic to a positive fraction of the area.

## Right edge · all possible simultaneous flip patterns

The right depths are $R_j(t)=x_t(t-j)$. Let $j_i$ be the **first**
depth whose least power-of-two period is $2^i$. These exist for every
$i\ge1$ and strictly increase. Indeed $R_0$ is always black,
the exponents increase by zero or one, and a depth with period $2^h$
is at most $2^{h+1}-2$. In particular $j_i\le 2^i-1$.
See [Rule30RightPeriods, per_bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L750)
and [exists_IsE and e_step](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L783-L815).

At each date check for a flip at parent depth $j_i-1$.
That site has child depth $j_i$, so the flip bit is

$$
F_i(t)=R_{j_i-1}(t)\mathbin{\mathrm{xor}}R_{j_i}(t+1).
$$

After $2^{i-1}$ ticks the first input repeats and the second
[complements](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L387-L394).
Thus $F_i$ complements too.
The [right record mask calculation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightRecordMaskOrder.lean#L23-L43)
already uses this half-period pairing on the cell values. Here it
survives the comparison of parent and child at the same site.

**Every block of $2^k$ dates contains each of the $2^k$ words**
$(F_1,\ldots,F_k)$ **exactly once.** For $k=1$ this is alternation.
Split a longer block into equal halves. By induction the first half
lists each shorter word once. Its paired date in the second half
has the same first $k-1$ bits and the opposite final bit.

Exactly $\binom{k}{r}$ dates have $r$ flips at these selected sites.
The separate eastern edge birth is always additional. The binomial
count concerns a moving selection of sites and a complete cycle.
The order of its words is deterministic.

### Separating births and deaths by the boundary of a moving strip

Put $d=j_k$. In parent depths $0,\ldots,d-1$ the selected sites
give $B_*+D_*\ge kn/2$, with stars denoting strip totals.
At early dates the strip may reach outside the footprint. This
only adds empty pairs. Put $p(t)=\sum_{j=0}^{d-1} R_j(t)$. At the
same physical sites the child depths are $1,\ldots,d$, so

$$
B_*-D_*=\sum_t\big[p(t+1)-p(t)+R_d(t+1)-1\big]=-n/2.
$$

The population terms telescope by periodicity and $R_d$ is half
black by complementation. Consequently $B_*\ge(k-1)n/4$ and
$D_*\ge(k+1)n/4$. Adding the birth at site $u=t+1$ on the eastern edge,
outside the strip on every date, proves the stated bounds.

### Empty pairs inside the footprint

First take a window where the entire strip lies inside the footprint.
Write $E_h$ here for the number of empty pairs at **depth** $h$.
For $i\ge2$ put $j=j_i$ and let $z$ count zeros of $M=R_{j-1}$
in the window. Half-period pairing preserves $M$ and flips $F_i$,
giving $2E_{j-1}=z$.

At least $n-3z$ dates begin three consecutive ones of $M$ by periodicity
and the union bound. By the [right recurrence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean#L70-L86),
an unchanged bit $R_h$, $h\ge2$, forces $R_{h-1}=R_{h-2}=0$ on
the parent row. Hence three ones of $M$ force $R_{j-2}=R_{j-3}=0$
on two consecutive rows in moving coordinates. The unchanged
$R_{j-2}$ then forces $R_{j-4}=0$ on the first. This gives a physical
$000$ neighbourhood at depth $j-3$ and an empty pair there. For
$j=2,3$ the three ones are impossible since $R_1,R_2$ both alternate.

Thus $6E_{j-1}+E_{j-3}\ge n$, omitting the second term for $j<4$.
Summing over $i=2,\ldots,k$ charges each depth with coefficient at most
seven, so $E\ge(k-1)n/7$. For any start and $k\ge2$, apply this result
on just the last $n/2$ dates with $k-1$ in place of $k$. Their strip
fits because $j_{k-1}<n/2$ and each parent is already at least $n/2$
ticks old. This proves the advertised bound. For $k=1$ it is vacuous.

## Survivors · use the cone packing bound

Every survivor starts a black run. Each run can contribute at most two
births, so $P_{t+1}=S_t+B_t\le3S_t$. The kit's
[singleton_right](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30ConePacking.lean#L1594-L1600)
counts at least $5\cdot3^k/189$ black cells in the first $n$ right
depths on **any** $n$ consecutive rows. Apply it to the child rows
and divide by three. In particular every such window has a date
with at least $(5/567)(3/2)^k$ survivors. For the initial cone the
same source's stronger `singleton_cone` gives, for $k\ge3$,

$$
\sum_{t=0}^{n}P_t\ge(5\cdot3^k+18n+45)/126.
$$

## Left edge · growth on every sufficiently late row

The preceding window averages could leave some individual rows almost
inactive. The left edge gives a separate guarantee. For any $m\ge1$ put

$$
L=2^{2^m},\qquad T_m=1+(L+2)2^m.
$$

Every parent date $t\ge T_m$ satisfies

$$
S_t\ge m+1,\quad P_t\ge m+2,\quad B_t+D_t\ge m+3.
$$

Across the **two** transitions with parent dates $t,t+1$,

$$
B_t+B_{t+1}\ge2m+4,\quad D_t+D_{t+1}\ge m+2,\quad
E_t+E_{t+1}\ge m.
$$

Thus even the minimum late-row turnover grows at least on the order
of $\log\log t$. The threshold is very conservative.

**Where the witnesses come from.** Write $A_j(t)=x_t(j-t)$, called
$D_j$ in [Rule30Diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean#L139-L152).
By [whiteCount_two_pow_lower_bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LeftUnbounded.lean#L415-L427)
with $N=m-1$, at least $m$ depths through $L$ settle to white.
Take the first $m$ and let $d$ be the last of them.
[D_no_two_white and D_black_after_white](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LeftUnbounded.lean#L343-L387)
give no adjacent settled whites and a settled black two depths
east of each. Their depths $j$ therefore differ by at least three.
Through $d+1$ there are exactly $m$ settled whites. By
[frontBound_le_count and D_settled_from_frontBound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30SettledBarrierEffective.lean#L143-L169)
all eventual constants through $d+2$ have settled by $T_m$.

**Counting at fixed physical sites.** At each such $j$, put $u=j-t$.
The parent triple at $u,u+1,u+2$ is $0b1$. Its next copy lies one
site west, at $u-1,u,u+1$, and reads $0b'1$. The middle can change.
The two bits immediately west of the old triple must agree, say $aa$,
since $u-1$ becomes white with east neighbour zero. Thus $b'=a\oplus b$.

* Each triple has a survivor at its first black. If $b=0$ its middle
  is born. If $b=1$ its rightmost black dies. These witnesses are
  disjoint. Depths zero and one are always black here, giving another
  survivor and death. The two extreme births are additional.
* Every triple gives a birth of type $001$ within two transitions.
  For $b=0$ it happens now. For $b=1,b'=0$ it happens on the next
  transition. For $b=b'=1$ we have $a=0$, so it happens now at $u$.
  These sites at a given date are distinct. Add the western edge
  birth on both dates and use the [equal totals of the two birth types](Census.lean#L112-L124).
* If $b=0$ the newborn and the rightmost black are both black on the
  child row, so $u+2$ dies one transition later. For $b=1$ it dies
  immediately. The sites $u+2$ are distinct and separate from the
  death at left depth one on both dates.
* When $a=0$ the site $u-1$ stays white. When $a=b=1$ the site $u$
  stays white. The only remaining case $a=1,b=0$ gives $b'=1$,
  which guarantees one of the first two cases on the next date.
  The candidate pairs of sites for distinct depths do not overlap
  at any one date.

The two-date results do not assert separate pointwise growth of each
of births, deaths and empty pairs. None of these proofs assumes a
random row, a limiting density or a hypothesis on the centre column.
