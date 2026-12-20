# Which local measurements diffuse?

**PROOF-SKETCH.** For each fixed sensor there is a finite test. Its centred
sum either stays bounded on **every** initial row, including the single
seed, or has a Brownian scaling limit when the initial west is fair.
The second conclusion leaves the single seed open.

Write $X_t=F^t x$ for Rule 30, $(Fx)_i=x_{i-1}\mathbin{\mathrm{xor}}(x_i\lor x_{i+1})$.
The spin $s_i=2x_i-1$ is positive for black. Take any real function $f$
of sites $0,\ldots,r$, of width $w=r+1$, subtracting its mean over the
$2^w$ equally weighted words. The origin can be translated. Assume an
independent fair initial row, or **fix all sites $i\ge0$ arbitrarily**
and take independent fair bits at $i<0$. There is no noise after tick zero.

For $S_n=\sum_{t=0}^{n-1}f(X_t)$ the limit in distribution on finite time
intervals is

$$
n^{-1/2} S_{\lfloor nu\rfloor}\ \Longrightarrow\ \sqrt D\,B(u).
$$

Here $B$ is standard Brownian motion and $D$ denotes variance per tick.
For several sensors the same argument gives a joint Brownian motion
with the covariance matrix below. A fixed finite spacetime measurement
can first be written on one row by taking its input cone.

## Remove a bounded endpoint term

For $j=0,\ldots,r+1$, let $a_j$ average $f$ over the first $j$ bits,
keeping the remaining bits. Then $a_0=f$, $a_{r+1}=0$ and

$$
d_j=a_j-a_{j+1}=s_j h_j(x_{j+1},\ldots,x_r),\qquad f=\sum_{j=0}^r d_j.
$$

The factorization holds because the two values at site $j$ sum to zero.
Read each term $j$ ticks later, and put

$$
M=\sum_{j=0}^r d_j\circ F^j,\qquad
g=\sum_{j=1}^r\sum_{k=0}^{j-1} d_j\circ F^k .
$$

Telescoping gives $f=M+g-g\circ F$ pointwise. The difference between
$S_n$ and $\sum_{t<n}M(X_t)$ is exactly $g(x)-g(X_n)$, uniformly bounded
even on a deterministic row.

Each cell $(F^j x)_j$ equals $x_0$ XOR a function of sites strictly to
its east, by induction on $j$. The cells to its right ignore $x_0$.
Thus $M(x)=s_0 H(x_1,\ldots,x_{2r})$ for some $H$. The finite answer is

$$
D=2^{-(2r+1)}\sum_{z\in\{0,1\}^{2r+1}} M(z)^2 .
$$

For vectors replace the square by the outer product. This formula uses
one common newly revealed bit for all sensors at each tick.

## Why Brownian motion follows

Let $\mathcal F_t$ reveal the initial bits at sites $i\ge-t$. For $t\ge1$,
$M(X_t)$ is the sign of the fresh bit $x_{-t}$ times an
$\mathcal F_{t-1}$-measurable multiplier. It is a bounded martingale
difference. Its square or outer product is already predictable.

For $t\ge m$, conditional on $\mathcal F_{t-m}$, the row segment
$X_t[0,\ldots,m-1]$ is uniform. Recover the $m$ fresh bits at sites
$-t,\ldots,m-1-t$ from the segment, east to west, using the same
leftmost-input identity. This gives a bijection for every fixed older
history. Along each residue class modulo $m=2r+1$ those segments are
therefore independent and uniform after the initial term. The strong
law on these finitely many classes makes the scaled martingale
quadratic variation converge to $uD$. Scaled jumps are bounded by a
constant times $n^{-1/2}$. The [multidimensional martingale functional
central limit theorem, Whitt, Thm 2.1(i)](https://doi.org/10.1214/07-PS122)
now applies. Tick zero and the bounded endpoints disappear under scaling.

Equivalently, compute $C_k=\mathbb E[f(X_0)f(X_k)^\mathsf{T}]$ under
the fully fair law. That law is stationary since the one-step rule maps
any block of fresh left inputs bijectively to its output block given
the bits beyond it. The conditional uniformity just proved gives
$C_k=0$ for $k\ge w$. Expanding the variance of $S_n$ gives the finite
Green–Kubo sum

$$
D=C_0+\sum_{k=1}^{w-1}(C_k+C_k^\mathsf{T}).
$$

It equals the earlier formula because the martingale terms are
orthogonal and bounded endpoint terms change the variance by at most
$O(\sqrt n+1)$. Vanishing covariance at large lags does not establish
mutual independence of the entire time series.

## Exactly which sensors cancel?

If $D=0$, the finite sum of squares makes $M$ identically zero. Hence
$f=g-g\circ F$. Conversely this form telescopes and gives $D=0$.
In fact $g$ only needs the **interior** sites $1,\ldots,r-1$.

The construction initially uses sites $1,\ldots,2r-1$. Suppose the
rightmost essential site of $g$ is $q\ge r$, $q\ge1$. Fix $x_q=0$.
Choose $x_{q-1}$, then solve westwards for $x_{q-2},\ldots,x_0$
to prescribe $(Fx)_1,\ldots,(Fx)_{q-1}$ at values where the last bit
matters. Changing $x_{q+1}$ toggles $(Fx)_q$ and changes $g(Fx)$,
leaving both $f(x)$ and $g(x)$ fixed. This contradicts the identity.
The same argument at any essential rightmost site shows that only
constant $g$ satisfy $g=g\circ F$.

For $w\ge2$ the centred null space thus has dimension $2^{w-2}-1$.
The diffusion matrix of all width-$w$ pattern counts has rank
$3\cdot 2^{w-2}$, after allowing for the constant sum of the counts.
At width one the rank is one. At width three the only nonconstant
cancellation up to scale is $x_1-(Fx)_1$.

Every **nonconstant binary indicator** has $D>0$. At the all-white
fixed row its centred value is nonzero, which rules out telescoping.

## Two predictions for a fair row

* **Occurrences of 101.** The probability is $1/8$. Given 101 at sites
  0 through 2, another 101 one tick later requires exactly $x_{-1}=0$.
  Two ticks later it requires $x_{-1}=0,x_{-2}=1$. This follows by
  substituting the three fixed bits in Rule 30. Thus the variance and
  first two covariances are $7/64,3/64,1/64$, giving **$D=15/64$**.
* **Signed area of the raw neighbouring spins.** Write $U_t=s_0(X_t)$,
  $V_t=s_1(X_t)$ and $f_t=(P_t-Q_t)/2$ with $P_t=U_t V_{t+1}$ and
  $Q_t=V_t U_{t+1}$. This is the oriented area of a triangle from the
  origin to two successive spin pairs. Its mean is $-1/4$. The variance
  is $7/16$ and the only nonzero positive-lag covariance is $1/32$ at
  lag two. Hence **$D=1/2$** after centring. This calculation concerns
  the raw spin pairs, distinct from the area of their accumulated walks.

For the area calculation, $P_t$ is twice the indicator of 00 at sites
1,2 minus one. Adjacent such indicators are independent since two
successive hits require four white cells. Larger lags use the width-two
bound. $Q_t$ has a fresh fair factor at initial site $-1-t$. This makes
its serial covariances and $\mathbb E[P_tQ_{t+k}]$ vanish for $k\ge0$
(serial lags positive). The same fresh-bit argument gives
$\mathbb E[Q_tP_{t+k}]=0$ for $k=1$ or $k\ge3$.

For the remaining lag take $t=0$, $(e,b,c,d)=(x_1,x_2,x_3,x_4)$,
and $(A,B,C,E)=X_1[0,\ldots,3]$. Conditional on $e,b,c,d$, the bits
$A,B$ are independent fair. Now $Q_0=(2e-1)(2A-1)$ and $P_2=1$
exactly when $A=B\lor C$ and $B=C\lor E$. Averaging over $A,B$ gives
$\mathbb E[Q_0P_2]=\tfrac12\mathbb E[(2e-1)(2(C\lor E)-1)]$.
Since $C=e\mathbin{\mathrm{xor}}(b\lor c)$ and
$E=b\mathbin{\mathrm{xor}}(c\lor d)$, averaging over $e$ reduces this
to $\tfrac12\mathbb E[\mathbf1_{\{b=c\lor d\}}(-1)^{b\lor c}]
=\tfrac12(1/8-3/8)=-1/8$, as required.

The kit's [OrbitFrequencies](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/equivalents/Rule30Equivalents/OrbitFrequencies.lean)
uses separated windows for a frequency law. The cancellation here
telescopes in **time**. The kit's [LocalConservation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LocalConservation.lean)
classifies a different, spatial cancellation. No priority claim.
