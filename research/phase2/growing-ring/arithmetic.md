# What the number −2/3 is measuring

[R514–R528](README.md) · [East](east.md) · [West](west.md) ·
[Original negabinary law](../representation/signed.md) · [Block sums](../representation/aggregate/README.md)

**PROOF-SKETCH** except for the linked Lean results and explicit numerical checks.

## The error is a binary word

Start from `1` and number the displayed bits from the left, $p_0,\ldots,p_t$.
Write $X_t=\sum_{i=0}^t p_i(-2)^{t-i}$. Extend $p_i$ by zero on the right **for this
calculation only**. The infinite checkerboard `010101…` has normalized value −2/3.
At even places the only possible error is an extra black. At odd places the only
possible error is a missing black, and the place value has changed sign. Therefore

$$\boxed{\quad e_t=\frac{X_t}{(-2)^t}+\frac23
 =\sum_{i=0}^\infty \frac{p_i\oplus(i\bmod2)}{2^i}.\quad}$$

No term cancels. If the first mismatch of the zero extension is at $L$, then
$2^{-L}\le e_t\le2^{1-L}$. From [the wall theorem](east.md),
$e_t\le2\cdot4^{-m(t)}$. Thus the approach to −2/3 is unconditional and exponentially
fast. The same normalized conclusion holds for every nonempty initial word if
the leading exponent is its current length minus one.

For a concrete example the East row at tick 5 is `011100`. With `010101` underneath,
the finite mismatch word is `001001`, ordinary binary 9. So $X_5=12$,
$e_5=7/24$ and $3\cdot2^5 e_5=28$.

Let $U_t$ be the unsigned binary integer formed by those finite mismatches. Then

$$E_t=3\cdot2^t e_t=(-1)^t(3X_t+2(-2)^t)=3U_t+2-(t\bmod2).$$

**The positive integers $E_t$ never repeat on the seed.** Their residue modulo three
determines the parity of the age. Equal integers would give the same finite mismatch
word up to leading zeros, with an even number of extra zeros. The later ring would
be the earlier one with extra `01` pairs in front. That is excluded by
[`no_padded_return`](GrowingRing.lean#L502). Hence $E_t\to\infty$ even though $e_t\to0$.

For West the first bit is the complement of the preceding tip. Both values recur
by [`no_constant`](GrowingRing.lean#L492). The first two bits cannot eventually be
equal. If they were equal, the second updates as the negation of their OR, so the
first would alternate permanently, excluded by `no_eventual_antiperiod`.
Thus at least one of `01` and `10` starts infinitely many rows. The largest normalized
value starting with `01` is at most $-1/6$, and every word beginning in `1` has
value at least $1/3$. Similarly `10` gives at least $5/6$ while `0` gives at most
$1/3$. Either way the limsup exceeds the liminf by at least $1/2$.

## Sum the 101 corrections without locating them

In East write $B_t$ for the sum of the place values of the **left** bit of each
internal `101`. For $t\ge5$ the initial `01` is locked. The one-step formula in
geminiM5's report is

$$X_{t+1}=3X_t-2B_t-(-2)^{t+1}-1.$$

One way to see the boundary terms is to compare to the ordinary zero-padded
finite-row update of [S45](../representation/signed.md). The outer left child
is zero. The first displayed child normally reads 1 from `001` but now reads 0
from `101`. The last old site has identical last two digits since tick 1.
If these are both white the inserted black changes its child from 0 to 1, a
contribution of −2, and changes the next child from 0 to 1, adding one.
If both are black the first of those children is unchanged and the last changes
from 1 to 0. Thus either case costs one. The equal final digits follow because
both depth 0 and depth 1 flip every tick and agree at tick 1.

Set $Z_t=2X_t-1$ and
$A_h=\sum_{i=0}^{h-1}3^{h-1-i}B_{5+i}$. Then
$Z_{t+1}=3Z_t-4B_t+(-2)^{t+2}$, and for $n=5+h$, $Z_5=23$ gives

$$4A_h=23\cdot3^h+(-2)^7\frac{3^h-(-2)^h}{5}-Z_n.$$

Substitute the integer error above to get

$$\boxed{A_h=-\frac{13}{20}3^h+\frac{2}{15}(-2)^n+\frac14-
             \frac{(-1)^n}{6}E_n.}$$

The first three terms alone give an explicit estimate with error at most
$2^{n-2m(n)}$. The sign of the correction is known. The remaining exact term
is equivalent to the final row given its age. This identifies the information
still needed. It provides no fast algorithm for the midpoint. The local
rectangle identity of [Aggregate](../representation/aggregate/README.md) still
works. The [thirteen-stream conclusion](../representation/k146/README.md)
for the ordinary single seed uses a different initial row. In East a fixed block
eventually turns into pure checkerboard, including its `101` masks.

## Exactly where the shifted tripling law starts

Let $h>0$ be divisible by eight, $r=v_2(h)$, and let
$D=Z_{t+h}-3^h Z_t$. With $v_2(0)=+\infty$,

$$
v_2(D)=
\begin{cases}
t+2&t<r,\\
\text{at least } r+3&t=r,\\
r+2&t>r .
\end{cases}
$$

In particular $t=r+1$ is the first age from which the usual value holds
without exception. This sharpens the sufficiency statement.

* The first five displayed depths have least periods $2,2,4,8,8$ by the
  triangle recurrence. Thus all depths through $r+1$ have common period $2^r$
  by induction, since one more depth costs at most one doubling. Use
  [the ordinary extension](east.md) also at ticks before those sites are displayed.
* For $t\le r$, the digits at depths $0,\ldots,t$ repeat after $h$.
  The next digit at time $t+h$ is the old extended site at $-1$, black.
  The old displayed number omits it. Thus $v_2(X_{t+h}-X_t)=t+1$.
  For $t>r$ the valuation is at least $r+2$.
* $Z_t$ is odd and $v_2(3^h-1)=r+2$. Indeed $3^2-1=8$, each further
  squaring adds one factor of two, and an odd remaining exponent preserves it.
  Compare $2(X_{t+h}-X_t)$ with $(3^h-1)Z_t$. Equal valuations at $t=r$
  force at least one extra factor of two.

**COMPUTED** [65,152 jumps and the aggregate through age 1,024](arithmetic.txt)
using [exact integer arithmetic](arithmetic.py).

## A forgotten input can still be read back

For a **known black insertion at a known gap**, the updated inserted site is the
opposite of the preceding old site. From that neighbour and the inserted black,
read backwards around the ring via $l=\text{child}\oplus(c\lor r)$.
All old bits are uniquely recovered. The remaining unused child is a consistency
check, so just half the marked output words have a predecessor of that width.
This applies to both seams and even a prescribed varying sequence of gaps.
It gives a direct reason why a difference between equal-width input words can
never vanish under a common black insertion schedule. The proportion of changed
cells can still be small. A completely unmarked necklace discards information
needed for this decoding.

The seed-specific append-white identity in the original report also checks out.
At $t\ge1$ it gives `1` followed by the append-black word with its final digit
deleted. This follows from the equal last two digits. It is a relation between
those two orbits. For the start `0`, one append-white step gives `00` and one
append-black step gives `01`, so the proposed shift would give `10` instead of
`00`. It is not a conjugacy of all starting words.
