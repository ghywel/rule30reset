# One known cell settles a whole group on the same future row

**KERNEL CHECKED** in [Fanout.lean](Fanout.lean) for both families at the
powers of two, their attainability and the distance bound. The shorter
clock below is a **PROOF-SKETCH**. [Try both families](../../../../viz/walls/links.html).

Number sites from west to east. Write $X_s(i)$ for the bit
at site $i$ after $s$ ticks and $x_i=X_0(i)$. All unspecified initial cells
are independently free. Treat the fixed initial cells as the available
information, even when the actual row contains more.

## A group spanning the full diameter

At tick 0 fix sites $-31$ through $-2$ white, leave $b=x_{-1}$ unknown and
put the alternating stripe $101010101010101$ at sites 0 through 14. At tick 15,

| Future site | $-16$ | $11$ | $12$ | $13$ | $14$ |
|---|---|---|---|---|---|
| If $b=0$ | 0 | 1 | 1 | 1 | 1 |
| If $b=1$ | 1 | 0 | 0 | 0 | 0 |

Every site in the table is initially undecided. A pin at **any one** of them
settles the other four. A proposed five-bit pattern must match one of the two
rows. Sites 15 through 26 on the initial row are free even though they lie
inside the past cones of **all four** eastern outputs.

In general take $k\ge1$, $t=2^k-1$. Use the white interval $[-2t-1,-2]$,
the unknown $b=x_{-1}$ and a stripe starting black on $[0,t-1]$. Then

$$X_t(-1-t)=b,\qquad X_t(t-j)=1-b\quad(1\le j\le k).$$

This gives an unbounded number of linked cells. Their diameter $2t$ is
optimal for independent initial holes. Two outputs farther apart have
disjoint input cones. If each can take either colour, so can the pair in
every combination. Inside this family, exactly two of the $2^{k+1}$ possible
patterns on the group can occur. The $t-k+1$ initial sites $t,\ldots,2t-k$
are free in the common part of the eastern cones.

## Why the link holds

The western output has only $b$ and white cells in its cone. A lone black
advances one place west each tick. For the eastern outputs apply the
[stripe replacement](patches.md#replacing-the-east-by-one-black-cell) with
$L=0$. Keep $x_i$ through 0, put a black cell at 1 and white everywhere
farther east. The stripe through $t-1$ suffices because $s\le t-1$ for
every earlier tick. Let $Y_j$ be the **replacement** value at $t-j$ at
tick $t$. We use $Y_j=X_t(t-j)$ only for $j\ge1$.

On the replacement row the moving bits through depth $k+1$ from the right
edge return after $2^k$ ticks. Indeed sites $s$ and $s-1$ at time $s$ toggle
at every step in moving coordinates, since the cell at $1+s$ stays black.
Each additional bit XORs in a periodic OR of its two predecessors, so twice
their common period suffices. We are one tick before the return. Hence

$$Y_0=0,\qquad Y_1=1-b,\qquad
Y_j=x_{-j}\oplus(Y_{j-1}\lor Y_{j-2})\quad(2\le j\le k).$$

Here $Y_0=0$ is needed only on the replacement row. The real cell at $t$
could still be unknown. All the $x_{-j}$ in the recurrence are white, so
every $Y_j$ for $1\le j\le k$ equals $1-b$.

## Two independent holes inside the linked group

Change the time to $t=2^k-2$, $k\ge7$. Use a black-starting stripe on
$[0,t]$. West of it the only conditions are the following $k$ bits, listed
**nearest first**. Both $b$ and $u$ are free.

| $j$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | … |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $x_{-j}$ | $b$ | 0 | 1 | 1 | $u$ | 0 | 0 | 0 | 0 | 0 | … |
| $X_t(t-j)$ | $b$ | $b$ | 0 | $b$ | $u$ | $bu$ | $b$ | $u$ | $bu$ | $b$ | … |

Truncate at $k$. The triple $u,bu,b$ repeats from $j=5$ onwards. Thus a
second independent unknown sits between copies of the first. Pinning a
product site black fixes both groups black. Pinning it white rules out the
joint choice $b=u=1$ and leaves three choices. Once $b=1$ is known, the
product sites and the $u$ sites all belong to the same equality group.

For the proof use the same replacement. Two ticks now remain until the
return, so the [two-tick identity](patches.md#rejecting-a-proposed-two-tick-repeat)
gives

$$Y_j=x_{-j}\oplus [Y_{j-1}=Y_{j-2}]\,(Y_{j-3}\lor Y_{j-4})
\qquad(2\le j\le k).$$

Start with $Y_{-2},Y_{-1},Y_0,Y_1=0,1,1,b$, since the time is even.
The next five entries are $b,0,b,u,bu$. The next is
$[bu=u]\,(b\lor0)=b$. From the four entries $b,u,bu,b$ with all later
inputs zero the next three are

$$[b=bu]\,(u\lor b)=u,\qquad [u=b]\,(bu\lor u)=bu,\qquad
[bu=u]\,(b\lor bu)=b.$$

This restores the same four entries. Exactly four complete output words
are possible because the entries at $j=1,5$ recover $b,u$.

## A shorter clock

For $k-1=3q+r$ with $0\le r<3$, both constructions still work on replacing
$2^k$ by $2^{1+2q+r}$. In particular the first seven entries of the second
table already work at tick **30** with a stripe on $[0,30]$.

Here is the kit's [third doubling veto](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RightEdgeDoublingParity.lean#L149-L157)
in the needed form. Start with common even period $P$ for all earlier moving
traces. Three more traces $A,B,C$ cost at most two doublings. The only case to
check is when $A$ doubles and $B$ doubles again. By XORing the increments
over one input period, $A$ inverts after $P$ and $B$ after $2P$. Now $C$
receives $A\lor B$. Pair its increments $2P$ apart over $4P$ ticks. Each
pair XORs to $1-A$ at the earlier tick, so the total parity counts the
zeros of $A$ over $2P$ ticks. There are $P$, an even number. Thus $C$ also
returns after $4P$. Start at period two through $j=1$ and apply this to
successive triples.

These examples give exact constraints on specially prepared intervals.
They give no frequency estimate for such intervals on the single-seed orbit.
