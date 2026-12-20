# Two neighbours, two different areas

[Overview](README.md) · [Local measurements](local.md) · [Numerics](data.md) · [Lean](Area.lean)

Place the centre spin $X_t=2x_{t,0}-1$ on the horizontal axis and its
eastern neighbour $Y_t=2x_{t,1}-1$ on the vertical. Positive area is
counterclockwise. Two plots use the same readings.

1. The **raw** point $(X_t,Y_t)$ moves among the four corners of a square.
   Successive points give a signed triangle with the origin. Its average
   detects the direction of time.
2. The **accumulated** point $(\sum_{t<n}X_t,\sum_{t<n}Y_t)$ wanders in
   the plane. Its signed polygonal area divided by elapsed time still
   fluctuates even in the limit. It carries a deterministic offset.

## How a fair pair turns

**PROOF-SKETCH.** Start with a fully independent fair row. Each column
alone gives independent fair signs. At the same date the signs across
sites are independent. The update also gives

$$
Y_{t+1}=X_t\eta_t,\qquad
\eta_t=2G_t-1,\qquad
G_t=\mathbf1_{\{x_{t,1}=x_{t,2}=0\}}.
$$

This is the local content of the kit's [cross-correlation law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30P2Bridge.lean#L1595-L1619).
The initial leftmost inputs at dates $s,t$ are $-s,1-t$. Unequal
inputs make the spins independent since the more westerly bit is fresh.
Thus $\mathbb E X_sY_t$ vanishes except at $t=s+1$, where it equals
$\mathbb E\eta_s=-1/2$. Agreement in that direction occurs one time
in four. Looking in the other direction gives one in two.

The triangle
$J_t=(X_tY_{t+1}-Y_tX_{t+1})/2$
scores +1 on a counterclockwise edge, −1 on a clockwise edge and zero
on a diagonal or a pause. Therefore $\mathbb E J_t=-1/4$.
The raw time average converges almost surely to this value by the
separated-block law in [local.md](local.md). Its centred variance rate
is $1/2$. Reversing the recording changes the sign of every triangle.
An exchangeable-in-time pair of frames would have zero expected area.
We have thus detected time asymmetry without fitting a Markov chain.

Even the agreement indicator $G$ by itself hides a direction. Its
distinct-time pairs are independent. At spacing one two hits require
four white inputs, with probability $1/16$. At larger spacings the
two fresh left inputs suffice. Its power spectrum after centring is flat.
Yet exact enumeration gives

$$
\Pr(1{?}11)=5/256,\quad \Pr(11{?}1)=4/256,
\qquad \Pr(1011)=4/256,\quad \Pr(1101)=3/256 .
$$

Here ? is unconstrained. For a direct count use the eight initial bits
at sites −2 through 5, apply Rule 30 three times, dropping the outside
cell at both ends each time. Test the middle two bits for 00 at each
date. [cones.py](cones.py) performs the same count in a larger cone.
Thus even **all pair correlations** miss an observable arrow of time.

## Diffusion in two directions

Align the eastern observation one tick ahead. In the information
revealed by initial sites $i\ge-t$, the vector $Z_t=(X_t,Y_{t+1})$
for $t\ge1$ is a fair fresh sign times the known vector $(1,\eta_t)$.
Its conditional covariance has diagonal 1 and off-diagonal $\eta_t$.
The time average of $\eta$ tends to $-1/2$ almost surely by separating
even and odd dates. The bounded-jump [martingale functional central
limit theorem](https://arxiv.org/abs/0712.1929) gives a bivariate
Brownian motion $B=(B^1,B^2)$ with covariance per unit time

$$
\Sigma=\begin{pmatrix}1&-1/2\\-1/2&1\end{pmatrix}.
$$

The aligned and original walks differ by at most two units at every
date, so both scaled paths have that same limit. The sum has variance
rate 1 and the difference 3. Exactly at length $m$ under the fully fair
law the corresponding variances divided by $m$ are $1+1/m$ and $3-1/m$.
The scaling limits also hold with fixed arbitrary initial sites $i\ge0$
and independent fair sites $i<0$, by the same conditional uniformity.
The exact finite expectations quoted above use the fully fair law.

## A finite identity on every row

**COMPUTED, Lean checked.** Define
$A_n=\tfrac12\sum_{0\le s<t<n}(X_sY_t-Y_sX_t)$, the signed area of the
accumulated walk closed to the origin, and $A'_n$ by replacing every $Y_t$
by $Y_{t+1}$. Let $e_t=x_{t,1}$ and
$H_t=\mathbf1_{\{x_{t,0}x_{t,1}x_{t,2}=101\}}$, with juxtaposition here
denoting a word. Then

$$
A_n-A'_n+\frac{Y_0+Y_n}{2}\sum_{t<n} X_t
=n-2\sum_{t<n} e_t-2\sum_{t<n}H_t+e_0-e_n .
$$

Discrete integration by parts gives twice the left side as
$\sum_{t<n} X_t(Y_t+Y_{t+1})$ for arbitrary traces. Each summand is
$2(1-e_t-e_{t+1}-2H_t)$ by the eight local updates. This proves
the identity at any site and length, including on the seed.
The endpoint times the horizontal displacement can be of order $n$.
It cannot simply be discarded on an individual orbit.

In [S45](../representation/s45/essay-draft.md), each isolated white
cell contributes −2 times the base −2 place weight of its western
neighbour. Here the same local events are counted over **time** with
weight −2 each. This replaces the spatially weighted sum by a different
measurement of the same marks. [Area.lean](Area.lean) also shows that
when a mark disappears it cannot return for the next two ticks after
that first miss. A hit followed by a miss forces three consecutive
misses in total. This holds for every row.

## The area that survives scaling

**PROOF-SKETCH.** On a fully fair row only pairs of dates one apart
contribute to the mean of $A_n$. Thus
$\mathbb E A_n=-(n-1)/4$ for $n\ge1$, whereas $\mathbb E A'_n=0$.
The strong laws for $X,e,H$ give averages $0,1/2,1/8$ respectively.
By the finite identity, $(A_{\lfloor nu\rfloor}-A'_{\lfloor nu\rfloor})/n$
converges almost surely to $-u/4$, uniformly for bounded $u$. Indeed a
sequence $o(k)$ has maximum absolute value through $n$ of order $o(n)$.
The same limit holds with the one-sided fair supply.

Write $\mathcal A_u=\tfrac12\int_0^u (B^1\,dB^2-B^2\,dB^1)$.
The Itô and Stratonovich conventions agree in this antisymmetric
combination. Jointly with convergence of the two rescaled paths,

$$
(A'_{\lfloor nu\rfloor}/n,\ A_{\lfloor nu\rfloor}/n)
\Longrightarrow (\mathcal A_u,\ \mathcal A_u-u/4).
$$

Here is why path convergence suffices **after alignment**. On $[0,1]$
divide the steps into $K$ consecutive blocks of length at most
$\lceil n/K\rceil$. In the area sum for $Z_t$, replace the accumulated
position before each step by the position at that block's start.
At fixed $K$ the resulting expression, including a partial final block,
is a continuous function of the scaled path up to rounding of dates.
The discarded sum of triangles within blocks is a martingale. At
offset $r$ its increment has second moment at most $r$ since
$\|Z_t\|^2=2$ and the expected squared within-block displacement is
$2r$ by orthogonality. Tick zero contributes no triangle. The total
terminal second moment is at most $n\lceil n/K\rceil$. Doob's inequality
bounds the expected squared supremum after division by $n$ by
$4\lceil n/K\rceil/n$. Itô isometry and the same maximal inequality
give vanishing error on the Brownian side as $K$ increases. First
pass to the limit at fixed $K$, then let $K$ grow. Rescaling proves
the assertion on every bounded interval. The unaligned conclusion
follows from the exact identity.

For a numeric check, a positive-determinant linear map giving $\Sigma$
scales area by $\sqrt{\det\Sigma}=\sqrt3/2$. The [classical Lévy area
formula](https://ems.press/content/serial-article-files/39373#page=2)
therefore gives $\mathbb E e^{i\theta\mathcal A_1}=
\operatorname{sech}(\theta\sqrt3/4)$, about 0.714780 at $\theta=2$.
The limiting area has positive variance. A single long polygon divided
by its length need not approach its mean.

This is a concrete case of the distinction between a covariance and a
lag-asymmetric area correction studied by
[Engel, Friz and Orenshtein](https://arxiv.org/abs/2402.13748).
A one-tick shift vanishes in the macroscopic position and survives
in the macroscopic area. The location of the 101 terms is specific
to Rule 30.
