# East · a fixed checkerboard and a receding edge

[R514–R528](README.md) · [West](west.md) · [Arithmetic](arithmetic.md)

## An exact slice of ordinary Rule 30

**KERNEL CHECKED** [`east_cut`](GrowingRing.lean#L186) and [`east_locked`](GrowingRing.lean#L227).
Let $f_t$ be the growing word starting at length $n\ge1$. In coordinates increasing to the right,
make this ordinary infinite initial configuration

$$
u_0(i)=
\begin{cases}
i\bmod 2 & i<0,\\
f_0(i)&0\le i<n,\\
1&i=n,\\
0&i>n.
\end{cases}
$$

The checkerboard on negative sites is stationary, including the black at $-1$.
The rightmost black advances from $n$ to $n+t$. Read the half-open interval $[0,n+t)$
at each tick. At the old end the cell just inserted is black, so its new value is
the opposite of its left neighbour whatever lies to its right. This exactly implements the
circular rule there. At the left endpoint the black at $-1$ does the job. The proof also
covers $n=1$ where neighbours on the first two-site ring coincide.

For a black wall, jangsa and Harry Wade's
[`Rule30WallPotential.Refined.builds`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/583927cb0fca19d02386c0818f77112f77e6ac0c/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean#L519)
forces the first $k$ pairs by

$$H(k)=\left\lfloor\frac{108k+61}{13}\right\rfloor.$$

Every complete `01` pair stays fixed once the preceding pairs are fixed. Only count
complete pairs. The next unmatched white can turn black again, for example at ticks 6 and 7.
If $m(t)$ counts initial `01` pairs, then

$$m(t)\ge\max(0,\lfloor(13t-49)/108\rfloor),\qquad
\liminf_{t\to\infty}\frac{2m(t)}t\ge\frac{13}{54}.$$

The `−49` uses the integer rounding in $H$. This improves the initial application
of Quint's 2/9. Our own finite-window attempt recovered 4/17 before locating the stronger
kit result. The [window graph](front.cpp), [modified graph](upper.cpp) and
[unrestricted potential](potential.cpp) are kept for reproduction. The local graphs
allow speeds above one. They do not give a useful upper bound for this particular seed.

### Only two words advance the boundary

**PROOF-SKETCH.** At the first unmatched pair read five old bits from the ordinary
extension. The starting pair cannot be `01`. The first two outputs after the black wall
are `01` exactly when the input starts `100`. Given that, outputs two and three
(zero-based) read `01` precisely when the next two inputs are `01`. The first five
outputs are then `01011`, whatever follows. A third pair cannot join. For the seed
the first double jump lands at tick 143. The even prefix can grow by **zero, two or
four sites** per tick. This corrects the possibility of six or more in the initial report.

In particular if $C_w(T)$ counts ages below $T$ at which the current boundary
starts with $w$, then exactly

$$m(T)=m(0)+C_{100}(T)+C_{10001}(T).$$

The second count is a bonus on a subset of the first. At the exposed right end
the ghost black prevents a jump past the available cells. The nine-black lemma
also forces a fresh pair within nine ticks from any starting time. To keep the
front uniformly short of the midpoint it would suffice to bound the limsup of
the sum of these two counts divided by $T$ strictly below $1/4$. The count
identity itself supplies no such bound.

**MEASURED** from `1`, [bit-parallel evolution](speed.cpp), [full trace](speed.txt).

| Tick $t$ | Permanently locked cells $2m(t)$ | $2m(t)/t$ |
|---:|---:|---:|
| 16,000 | 6,036 | 0.377250 |
| 100,000 | 38,054 | 0.380540 |
| 200,000 | 76,056 | 0.380280 |
| 500,000 | 190,458 | 0.380916 |
| 1,000,000 | 380,710 | 0.380710 |

The large samples sit above 3/8. A limit, its value, and even an eventual linear
upper bound of slope below one remain open here. The −2/3 of the signed reading
is a separate quantity.

## The past of the single-seed cut

For the rest of this page take $n=1$, $f_0=1$. Use depth $v$ from the rightmost
**displayed** site. Its diagonal is $r_v(t)=u_t(t-v)$, visible from $t=v$.
The actual rightmost black of the extension is at depth $-1$. The ray at $-2$ is white.
For $v\ge0$,

$$r_v(t+1)=r_v(t)\oplus\big(r_{v-1}(t)\lor r_{v-2}(t)\big).$$

A common period of the two drivers either repeats or complements the next ray.
Twice that period always works. This gives a power-of-two period from the first tick
of **any** right-bounded extension. Every eventual period holds from the beginning
by moving both sides of the comparison forward by a common clock.
The [direct computation](audit.txt) reproduces geminiM5's first 29 least periods.
There is no assumption that individual least periods increase with depth.

**The key is to start the clock earlier.** An ordinary row with rightmost black at $r$
has a predecessor with rightmost black at $r-1$. Start with two whites at and beyond
$r$, then read to the left by $x_{i-1}=y_i\oplus(x_i\lor x_{i+1})$. This gives a
consistent right-bounded past at every age. It extends ordinary Rule 30, with no
negative-length rings.

At time $-2$, sites $-8,\ldots,1$ read `1000111100`. Against `0101010101` their
differences are `1101101001`. Everything further left agrees. This is Cappallo's
[checkerboard lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/583927cb0fca19d02386c0818f77112f77e6ac0c/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean).
At time $-k$, $k\ge2$, the first difference is exactly at $-4k$ and the next ten
differences including this first one are `1101101aa1`, for a bit $a$.
This is [`past_lock`](GrowingRing.lean#L309). The endpoint moves one cell while the front
moves four. That difference of three explains the depth classes.

**KERNEL CHECKED** [`wheel_lower`](GrowingRing.lean#L425). Put
$m_v=\max(0,\lfloor(13v-75)/82\rfloor)$.
For $k\ge2$, $v=3k$ or $v=3k-1$, any positive eventual period $p$ of the displayed ray satisfies

$$\boxed{\quad p\text{ is even},\qquad p\ge k+v+2m_v.\quad}$$

1. At $-k$ the ray is at $-4k$ or $-4k+1$. Both positions disagree with the checkerboard.
2. At every $0\le t<v+2m_v$ the ray agrees. Before $v$ it is at a negative position.
   At $t=v+2i-2$ it enters pair $i$, already secured since
   $H(i)\le v+2i-2$ exactly when $82i+75\le13v$.
3. Start the dyadic clock at $-k$. The proposed period applies all the way back.
   An odd period together with the dyadic clock would force a constant, contradicted at
   times 0 and 1. An even period takes the discrepancy to the same checkerboard phase.
   If $p<k+v+2m_v$, the first positive multiple of $p$ at least $k$ carries it into
   the clean interval. This is impossible.

Thus the lower bound grows as $(203/123)v+O(1)$. For example depth 300 has
$m_v=46$ and requires at least 492 ticks, hence a least dyadic period of at least 512.
Already these two depth classes prove unbounded clocks. The condition
“provided the period exceeds two” by itself would leave a gap in that inference.

## At most one possible exception in eighteen

**PROOF-SKETCH with a finite COMPUTED step.** For $v=3k-2$, $k\ge2$, the same bound
holds unless the ray alternates perfectly forever. In fact at times $-k$ and $-k-1$
the offsets into the lock are 2 and 5, both matches. At $-j$, $1\le j<k$, the position
is strictly left of the first possible disagreement ($-4j$, also valid as a bound
for $j=1$ by `pre_clean_left`). The clean interval now runs from $-k-1$ to $v+2m_v-1$.
An even period no longer than this interval extends its alternating word forever.

Suppose two such exceptions occur at depths $q$ and $q+d$, with $q\ge5$.
Their distance is a multiple of three. Sample rows every two ticks when ray $q$ is
white. Keep $h$ cells immediately towards the right edge from $q$, the ray $q$
and the $d-1$ intervening cells. Require both end rays to flip on each update.
Only the two missing right neighbours are free. Their effects on the bit-packed
word $x$ give three possible masks $b=0,1,3$. With bit zero at the shallow end,
each tick is

$$x\mapsto x\oplus ((x\ll1)\lor(x\ll2)\lor b)$$

truncated to $h+d$ bits. Reject a step if the last two stored bits are both white
or if bit $h$ fails to flip. This is a relaxation of the actual orbit.
The initial checkerboard is present on the strip at time 0 or 1 for $h\le4$
and $q\ge5$, by the initial values and the first tick.
Every retained ray has a dyadic period, so the sampled strip returns to this state.

| Gap $d$ | Fewest tick pairs for a nontrivial return, $h=0$ | With $h=4$ |
|---:|---:|---:|
| 3, 6 | impossible | impossible |
| 9, 12, 15 | 7 | impossible |
| 18 | 7 | 28 |

[`more.cpp`](more.cpp) intersects states reachable from the initial word with states
that can return to it. [All counts](more.txt) and [independent unguarded check](gaps.txt).
Nontrivial means a sampled change strictly inside the gap.
For gaps through 15, with four neighbours, that never happens on a return.
So $q+1$ agrees at every sample. In the intervening tick $q$ is black and forces
$q+1$ to flip into the next sample. Thus $q+1$ alternates throughout, contradicting
the kernel bound for its depth class. For gap 18 the abstract graph permits a loop.
The missing inputs need not be generated by the actual edge.

Consequently **at least 17 out of every 18 consecutive depths starting at depth 5**
obey the growing bound, with $k=\lceil v/3\rceil$. The gap argument is outside Lean.
No perfectly alternating exception beyond the first two was found in the period table.

## A moving remainder cannot repeat

**KERNEL CHECKED** [`no_padded_return`](GrowingRing.lean#L502).
Delete the maximal initial string of complete `01` pairs at every step.
If the same remaining word occurred at $t$ and $t+p$, the later row would be
the earlier one prefixed by $p/2$ such pairs. The two infinite configurations
would then be translates. Translation commutes with every later tick, making $p$
an eventual period of **every** right diagonal, which the lower bound forbids.

**PROOF-SKETCH.** The remaining width $w(t)=t+1-2m(t)$ therefore tends to infinity.
In the entire infinite history there are at most $2^{W+1}-1$ dates with $w(t)\le W$,
by counting all binary strings of those lengths. This also gives a logarithmic
lower bound on a density-one set of times. For any $0<\epsilon<1$, up to $T$
at most $2T^{1-\epsilon}$ dates have $w(t)\le(1-\epsilon)\log_2 t$ for $t\ge1$.
This still permits a thin, growing remainder. It says nothing about whether the
front can reach the moving midpoint.
