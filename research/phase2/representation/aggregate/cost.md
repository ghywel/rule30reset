# What must a sum remember?

**PROOF-SKETCH.** A two-cell strip can test exactly what information a proposed summary
of its incoming side retains. The strongest counting bound below allows arbitrary inputs.
The consequence for the single seed concerns the width of a replacement row.

## Four top words recover the incoming side

Count depths from the right, increasing to the left. Use
$\phi(b,c)=b-c+bc$ as in [Signed.lean](../Signed.lean). The input digit
$d=\phi(b,c)$ is $1$ for $b=1$, $-1$ for $(b,c)=(0,1)$, and $0$ for $(0,0)$.
Set $D=\sum_{t<h}3^{h-1-t}d_t$. In a width-two strip write $u,v$
for the bits at the smaller and larger depths. Thus $X=u-2v$ at the top.
With the two outside bits $b,c$ in order of decreasing depth, the update is

$$u'=u\mathbin{\mathrm{xor}}[d\ne0],\qquad
v'=v\mathbin{\mathrm{xor}}(u\lor[d=1]).$$

The two 101 indicators, indexed by their left ends, are $u[d=-1]$ and
$v(1-u)[d=1]$. Let $C_X$ be their unscaled sum with spatial weights $1,-2$
and temporal weights $3^{h-1-t}$. For a fixed incoming word each tick permutes
the four states. Recover $u$ from $u'$ first, then $v$ from $v'$.
Running all four tops therefore counts the first indicator twice when $d=-1$
and the second once when $d=1$. At every tick the combined signed count is $-2d$.
Hence

$$\boxed{\sum_{X\in\{-2,-1,0,1\}} C_X=-2D.}$$

This also follows from $2C_X=3^h X-Y-D+4E$ using the bottom word $Y$ and
outgoing side $E$. The four $Y$ values sum to $-2$ and the four outgoing digits
$\phi(v,u)$ sum to $1$ at every tick.

Balanced ternary words of length $h$ fill every integer from $-(3^h-1)/2$
through $(3^h-1)/2$ once. Consequently any single summary prepared before the top
is chosen that answers $C_X$ exactly for **all four** choices needs at least
$3^h$ possible values if arbitrary trit words are allowed. If the answers are
only required modulo $2^m$ for $m\ge1$, their sum still gives $D\bmod 2^{m-1}$,
requiring at least $\min(3^h,2^{m-1})$ values. At $m=h\ge1$ this costs at least
$h-1$ bits of fixed-width storage. The count does not assume every trit word can
come from a Rule 30 half-row. It applies to the more general free-input task.

## A consequence for real right halves

At time zero let $x$ be the row at sites $0,1,\ldots$ and place $u,v$ at
$-1,-2$. At tick $t$ the two strip sites have moved to $t-1,t-2$. The side bits
$b,c$ at sites $t,t+1$ depend only on $x$, so all four experiments see the same
incoming digits. In the kit's notation they are the first two bits of
$\operatorname{iterate}(x,t)$ by [Lowry's `iter_tail`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/39780ab/lean/Ruliology/CellularAutomata/Rule30ResponseAncestry.lean).

The digit $\phi(b,c)$ is equivalent to observing $(b,b\lor c)$. By the four-top
identity and balanced ternary uniqueness, two right halves give the same total
across the four tops at height $h$ exactly when these observations agree for
$0\le t<h$. Iterating [Lowry's `responseEq_two`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/39780ab/lean/Ruliology/CellularAutomata/Rule30ControlledResponse.lean)
identifies this with $\mathrm{ResponseEq}(2h,x,y)$, equality of head readings
for the first $2h$ ticks under every shared left driver. Equality for every height
is exactly $\mathrm{SameResponse}$.

Apply [Lowry's response width theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/39780ab/lean/Ruliology/CellularAutomata/Rule30ResponseWidth.lean)
to the single seed's centre-inclusive right half at age $a$. A finite half-row
matching those totals for every height needs at least $a+1$ cells. The actual
half-row attains that width, and distinct ages are distinguished. Even a single
height $2^{\max(a+1,W)}$ suffices against an alternative of width $W$, since
both diagonal registers return after this many ticks by Lowry's `finite_return`.
This constrains physical replacements tested with four tops. It gives no time
bound for one prescribed query on the seed.

## Grouping by fixed physical column

Let $H_i(t)$ indicate a 101 centred at physical site $i$. Its left end is at
depth $t-i+1$. Factoring out $(-2)^{1-i}$ from its contribution to the unscaled
sum leaves

$$Q_i=\sum_{t<n}3^{n-1-t}(-2)^t H_i(t).$$

For two different histories the first differing tick $s$ gives a difference
divisible by $2^s$ and by no higher power of two. Thus $Q_i\bmod 2^m$ remembers
exactly the first $\min(m,n)$ observations. For the centre, the factor is $-2$,
so retaining its separate contribution to $C\bmod 2^n$ retains the first $n-1$
observations when $n\ge1$.

Combining even two columns can erase this information. Start on sites $-3$
through $2$ with either `010001` or `010100`, white elsewhere. Applying Rule 30
once gives the strings `111011` and `110110` on those same sites, respectively.
The two digits $H_0(t)-2H_{-1}(t)$ at ticks zero and one are $(0,1)$ and
$(-2,-2)$. Both yield $Q_0-2Q_{-1}=-2$.

### All exact collisions for two adjacent sites

**Claim.** For any two actual Rule 30 histories of length $n$, write
$A_t,B_t$ for their respective digits $H_0(t)-2H_{-1}(t)$.
Their exact sums agree if and only if their differing positions split into
disjoint replacements

$$(0,1)\quad\longleftrightarrow\quad(-2,-2).$$

Each replacement preserves the sum by the example's arithmetic. We compare two
valid histories without requiring arbitrary substitutions to produce valid histories.
The statement uses exact sums throughout, with no reduction modulo a power of two.

1. Each digit belongs to $\{-2,0,1\}$ because adjacent sites cannot both be
   marked. A mark keeps its centre white at the next tick, so neither $1,-2$
   nor $-2,1$ can occur consecutively.
2. For equal sums put $\delta_t=A_t-B_t$, $q_0=0$ and
   $q_{t+1}=-3(q_t+\delta_t)/2$. Then $q_n=0$. Every carry is an integer
   multiple of three. Forward recurrence puts it in $3\mathbb Z[1/2]$,
   and backward recurrence puts it in $\mathbb Z[1/3]$.
3. A carry of absolute value six cannot decrease in magnitude because its
   next $\delta$ must be even, hence at most two in magnitude. At magnitude
   nine or above even a change of three cannot reduce the magnitude.
   Thus only $0,3,-3$ can occur on a path back to zero.
4. From zero the first nonzero difference must be $2$ up to exchanging the
   histories. This means $(A_t,B_t)=(0,-2)$ and gives carry $-3$.
   The next difference is either $3$, closing the displayed replacement,
   or $1$, taking the carry to $3$. In the latter case the pair just read
   was $(1,0)$. Closing now would need $(-2,1)$, forbidden by step 1.
   The only continuation is $(0,1)$, taking the carry to $-3$, where the
   same argument with the histories exchanged prevents closing. Such a path
   never returns to zero. Hence every excursion lasts exactly two ticks.

One can therefore compare exact sums by replacing every $(0,1)$ with
$(-2,-2)$ in both words. This cannot create a new $(0,1)$, and it makes
the two sides of each permitted replacement identical.

In fact at most $2^{\lfloor(n+1)/3\rfloor}$ distinct realizable digit words
can share one exact sum. Within a run of $-2$ in the normalized word, a
replaced pair can only end at the last position. Otherwise its original $1$
was followed by $-2$, or by another replaced pair $(0,1)$. The first case
is forbidden by step 1. The second gives $1,0,1$, also impossible. After a
101 at site zero, the middle cell stays white and its right neighbour stays
black. If the mark then disappears, the left neighbour must have turned
white, forcing the middle cell black on the following tick. Thus each run
of length at least two allows at most two choices, and those runs need
at least one separator between them.
