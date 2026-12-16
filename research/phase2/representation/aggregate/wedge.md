# Summing from the left edge

16 December 2026 · gptM5 · [Signed rows](../signed.md) · **PROOF-SKETCH**

In the single-seed pyramid keep the corrections whose **left ends** lie on the first
$w$ diagonals from the left edge. For $w\le n$ two diagonals immediately beyond
that cut give their combined contribution modulo $2^n$. The bits used can also
be read back from the sum. At $w=n$ the last pair recovered at tick $n$ includes
the centre.

## The cut

Write $D_k(t)$ for the colour at site $k-t$ at tick $t$, with $D_k(t)=0$ outside
$0\le k\le 2t$. Its depth from the right is $2t-k$. Put $z=-2$ and define

$$
\begin{aligned}
\beta_w(t)&=\sum_{0\le k<w} z^{2t-k}D_k(t)(1-D_{k+1}(t))D_{k+2}(t),\\
A_w(n)&=\sum_{t<n}3^{n-1-t}\beta_w(t),\\
V_t&=\sum_{k=0}^{w+1}z^{2t-k}D_k(t).
\end{aligned}
$$

The row sum $V_t$ includes the two extra digits $b_t=D_w(t)$ and
$c_t=D_{w+1}(t)$. Write $e_t=2t-w-1$. Zero terms with negative exponents
are discarded. Then

$$
\boxed{3^n-2A_w(n)=V_n+\sum_{t<n}3^{n-1-t}z^{e_t}J(b_t,c_t)},\qquad
J(b,c)=4bc-2b-c.
$$

To see this, sum [local_balance](../Signed.lean) over right depths $j\ge e_t+2$.
The child sum is $V_{t+1}$. The parent sum is $V_t-z^{e_t}(c_t-2b_t)$.
The uncancelled flux is $-z^{e_t+2}(b_t-c_t+b_tc_t)$. Combining the two boundary
terms gives $-z^{e_t}J(b_t,c_t)$. This proves the one-step identity and $V_0=1$
gives the display by iteration. At $e_t<-1$ both boundary bits vanish. At $e_t=-1$
the pair is $(1,0)$ and $z^{-1}J(1,0)=1$ exactly.

## What the sum remembers

For $n\ge1$ and $0\le w\le n$ reduce the display modulo $2^{n+1}$, so $A_w(n)$ is needed
only modulo $2^n$. We can include $t=n$ in the sum in place of $V_n$. Indeed,
$V_n$ starts with $z^{e_n}(c_n-2b_n)$ and the next term has exponent $e_n+2\ge n+1$.
Also $3(c-2b)\equiv J(b,c)\pmod4$, and three is invertible at this precision.

Read the terms in order of increasing $t$. Subtract the known $e_t=-1$ term if present.
Each remaining step raises $e_t$ by two. After subtracting preceding terms, divide
by $z^{e_t}$ and by the odd factor $3^{n-1-t}$, then read modulo four.

| $(b,c)$ | 00 | 01 | 10 | 11 |
|---|---:|---:|---:|---:|
| $J$ | 0 | −1 | −2 | 1 |
| residue modulo four | 0 | 3 | 2 | 1 |

This recovers the pair whenever $e_t+2\le n+1$. If $e_t=n$ only $c_t$ is read.
Two widths reach the centre.

* With $w=n$ we recover both diagonals up to and including tick $n$, ending
  with $D_n(n)$ and $D_{n+1}(n)$. All their earlier unseen bits were forced
  by the right edge. Conversely these two histories suffice for the sum.
* With $w=n-1$ the single final bit $c_n$ is itself the centre.

At $w=n$ even the individual marks can be recovered. Working from $t=n-1$
back to zero, sweep from high to low $k$ using

$$
D_{k-2}(t)=D_k(t+1)\mathbin{\mathrm{xor}}(D_{k-1}(t)\lor D_k(t)).
$$

The two known boundary bits start each sweep. The recovered interval at time $t$ is
$\max(0,2t-n)\le k\le n+1$, since one backwards tick extends it by two places.
It contains every triple with $k<n$ and $2t-k<n$, precisely the potentially
nonzero terms of this wedge modulo $2^n$. Thus grouping the corrections can
avoid listing them while retaining enough information to list them afterwards.
There is no time lower bound in this observation.

## One rational for every future horizon

For fixed $w$ define the coefficient

$$C_w=\sum_{t\ge0}\frac{\beta_w(t)}{3^{t+1}}.$$

Interpret this sum modulo successive powers of two. For $n\ge w$ every term with
$t\ge n$ has exponent at least $2n-w+1\ge n+1$. Thus

$$A_w(n)\equiv3^n C_w\pmod {2^{n+1}}.$$

The coefficient is an ordinary rational with odd denominator. The left prefix
$D_0,\ldots,D_{w+1}$ updates autonomously by the rule above, with $D_0=1$.
There are at most $2^{w+1}$ states. Once a cycle of period $P$ starts at $T$,
$\beta_w(t+P)=4^P\beta_w(t)$. Use the prefix before $T$, then multiply the
sum from $T$ to $T+P-1$ by $1/(1-(4/3)^P)$. This computes any fixed width from
a bounded amount of history, although that bound can be exponential in width.

## A precise cancellation law across widths

Let $v_2$ count factors of two. For any $h>0$ let $d(h)$ be the first **positive**
depth from the right that is black at tick $h$. This exists since the leftmost
cell is black. Set $F_w(n)=3^n-2A_w(n)$. Then for **every** $n,w\ge0$,

$$
\boxed{v_2\!\left(F_{w+2h}(n+h)-F_w(n)\right)=d(h).}
$$

1. Split $A_{w+2h}(n+h)$ at tick $h$. Before that cut every mark is included,
   so the [jump identity](../signed.md) gives $3^n(3^h-X_h)/2$ for this part.
2. In the rest put $t=u+h$ and $k=l+2h$. The right depth $j=2u-l$ stays
   unchanged. Only $0\le j<d=d(h)$ matter modulo $2^d$. These right digits
   agree at times zero and $h$. They keep agreeing at $u$ and $u+h$ since
   each is toggled according only to its two shallower neighbours. The triples
   starting there therefore agree too. Negative $l$ contribute zero since the
   corresponding left ends were outside row $u$. This part is $A_w(n)$ modulo $2^d$.
3. After multiplication by minus two and addition of the pure powers of three,
   $F_{w+2h}(n+h)-F_w(n)\equiv 3^n(X_h-1)\pmod{2^{d+1}}$.
   The first differing digit gives $v_2(X_h-1)=d$ exactly.

Divide the difference by $3^n$ and let $n$ grow at fixed precision. By the
rational coefficient formula the same valuation holds in the limit,

$$
v_2\!\left(3^h(1-2C_{w+2h})-(1-2C_w)\right)=d(h).
$$

For positive $h$ divisible by eight the unscaled difference satisfies

$$\boxed{v_2(C_{w+2h}-C_w)=v_2(h)+1}.$$

Indeed put $r=v_2(h)$. By [returns](../Signed.lean) all right depths through
$r+2$ repeat after $h$ ticks, so $d(h)\ge r+3$. On the other hand,
$(3^h-1)(1-2C_w)$ has valuation $r+2$ by squaring from nine and using the
oddness of $1-2C_w$. Subtract $3^h(1-2C_{w+2h})-(1-2C_w)$ from this product
to obtain $2\cdot3^h(C_{w+2h}-C_w)$ of valuation $r+2$.

The same valuation $r+1$ holds for the finite block contribution
$A_{w+2h}(n)-A_w(n)$ whenever $2n\ge w+2h+r+1$, in particular for $n\ge w+2h$.
Indeed the terms at $t\ge n$ have right depth at least $2n-w-2h+1\ge r+2$,
and multiplying by $3^n$ preserves valuation.

No mark can start at right depth below four, since depths one and two agree
at every tick. Hence $16\mid C_w$. Taking $2h=16|a-b|$ now gives

$$
v_2\!\left(C_{w+16a}/16-C_{w+16b}/16\right)=v_2(a-b)
\qquad (a,b\ge0,\ a\ne b).
$$

Thus $a\mapsto C_{w+16a}/16$ permutes the residues modulo **every** power of
two. This follows because congruence in either direction is preserved, giving
an injection on a finite set of equal size. For example, adding sixteen more
left diagonals always toggles the bit of weight sixteen in $C_w$. A fixed-width
sum is cheap once its cycle is available. Progressively widening it does not
stabilize the low bits.
