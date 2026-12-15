# A polynomial cannot follow a pair of columns east

R192 · [Main result](README.md) · [Other limits](limits.md)

**PROOF-SKETCH on the actual single seed.** Fix an integer separation
$h>0$. Let $F$ be a nonzero real analytic germ at $(0,0)$. Then in every
arithmetic progression of eastern sites with positive step there is a
subprogression on which, for all sufficiently large $j$,
$$F(x_j,x_{j+h})\ne0.$$
In particular no fixed nonzero polynomial in
$2^{x_j},3^{x_j},2^{x_{j+h}},3^{x_{j+h}}$ can follow the pair forever,
even if we allow any one of a fixed finite list of equations to work
at each site. Take the product of the equations. Distinct monomials
give distinct exponential rate vectors by unique factorisation. Restrict
to a generic line and differentiate at zero to get an invertible
Vandermonde matrix. Thus the product is a nonzero analytic germ.
Separate real and imaginary parts if required.

This is a spatial result. A law restricted to the centre or conditioned
on a special temporal pattern could escape it. A law with changing
coefficients need not be analytic in the two shrinking column values.

## Two views from the edges

The [kit's diagonal periods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean)
are the critical input. At distance $u$ inwards from the right edge
the bit $R_u(t)=X(t,t-u)$ repeats from time zero with period dividing
$2^u$. At distance $u$ from the left edge, $D_u(t)=X(t,u-t)$ eventually
does so. Extend the first sequence periodically to every integer time,
and the second by extending its eventual cycle, writing it $\tilde D_u$.
For **all signed** integers $j$ put

$$
E(j)=\sum_{u≥0}2^{-u-1}R_u(j+u),\qquad
W(j)=\sum_{u≥0}2^{-u-1}\tilde D_u(j+u).
$$

Adding a multiple of $2^N$ to the argument of either function preserves
the first $N$ digits and changes its value by at most $2^{-N}$. The
leading digits give $1/2≤E≤1$ and $3/4≤W≤1$, since the first two left
diagonals are eventually black. For $j≥0$ we have
$$E(j)=2^j x_j,\qquad \ell_j:=2^j x_{-j}=W(j)+o(1).$$
For the second assertion first fix a digit cutoff. All those finitely
many left diagonals have settled for large $j$. The remaining error
tends to zero as the cutoff increases.

The $E(j)$ for $j≥0$ are all distinct. After removing the first $j$
whites of column $j$, its bits are the trace of row $j$ viewed from
its rightmost black cell, with a white right half. Equal traces imply
equal translated rows by [realization uniqueness](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L177).
Their left edges sit at $-2j$. [EdgeProfiles.lean](EdgeProfiles.lean)
checks this separation of bit strings and the right prefix returns.
No two distinct expansions give equal numbers here, since no column
is eventually constant.

## Reduce an equation to a constant ratio

Let $H$ be the first nonzero homogeneous part of $F$, of degree $d$.
Uniformly as $j$ increases,

$$2^{dj}F(x_j,x_{j+h})=H(E(j),2^{-h}E(j+h))+O(2^{-j}).$$

If $H$ on the right is ever nonzero in the given signed progression
of step $p$, the uniform prefix return keeps its absolute value
bounded away from zero on a subprogression of step $p2^N$ for large
enough $N$. This proves the result. Otherwise $E(j+h)/E(j)$ takes only
finitely many values, from the roots of $H(1,2^{-h}z)$. Since $E$ is
bounded away from zero, the same uniform return makes this ratio constant
on each sufficiently fine subprogression. We show this is impossible.

For step one only, a short proof suffices. A finite-valued ratio would
be periodic on the integers. Multiplying along an $h$-step cycle of its
residues gives product 1 by the upper and lower bounds on $E$. This
would make $E$ periodic, contradicting separation. For a general
progression, stepping by $h$ can leave it. The other edge repairs this.

## Why the ratio cannot be constant even on a progression

Assume $U_m=E(-m)$ satisfies $U_{m-h}=\lambda U_m$ on a two-sided
progression of step $q≥2$ (refine if necessary), with $1/2≤λ≤2$.
For $m≥h$, peel the first $m$ digits from $U_m$. From digit $m$
onward its bits are exactly those of column $-m$, because $R_u$
uses the actual history whenever $u-m≥0$. Thus for integers $a_m$
and $b_m=2^h a_{m-h}$,

$$2^m U_m=a_m+2^{-m}\ell_m,\qquad
b_m-\lambda a_m=2^{-m}(\lambda\ell_m-4^h\ell_{m-h}).$$

The multiplier $4^h$ comes from the shift of the index and rescaling
the numerator. Set
$$D_m=\lambda W(m)-4^h W(m-h),\qquad V_m=(2^m U_m,2^{-m}D_m).$$
On all signed indices $4^h/4≤-D_m≤4^h$. For $s=q,2q$ the determinant

$$A_s(m)=\det(V_m,V_{m+s})=2^{-s}U_mD_{m+s}-2^sU_{m+s}D_m$$

is at least $4^h(2^s/8-2^{-s})>0$. It approaches the integers as
$m$ tends to positive infinity in the progression. Indeed replace
$V_m$ by $(a_m,b_m-\lambda a_m)$. The first coordinate incurs error
$O(2^{-m})$, the second $o(2^{-m})$. Since $s$ is fixed the determinant
error is $o(1)$, and the new determinant is $a_m b_{m+s}-b_m a_{m+s}$.

For **each fixed signed** $m$, the values $A_s(m+q2^N)$ converge to
$A_s(m)$ by uniform digit returns in the displayed determinant formula.
Hence $A_s(m)$ itself is an integer. Choose $P=q2^N$ large enough
that both determinants change by less than one under that shift,
uniformly in $m$. They now repeat exactly.

There is a single linear map $B$ sending every $V_m$ to $V_{m+P}$ on
this progression. Define it on two successive independent vectors.
It has determinant one. The recurrence
$$A_q(m)V_{m+2q}=A_{2q}(m)V_{m+q}-A_q(m+q)V_m$$
propagates the assertion forward and backward, because its coefficients
have period $P$ and both outside coefficients are nonzero.
As $m$ tends to negative infinity the first coordinates tend to zero,
the second coordinates are unbounded in magnitude. Thus $B_{12}=0$.
We get $U_{m+P}=2^{-P}B_{11}U_m$. The factor must be one since
$U$ stays in $[1/2,1]$. Now $E(j)$ repeats on a progression of positive
$j$, contradicting separation.

Only the bit-string lemmas and cited kit results have been kernel checked.
The determinant argument is a hand proof.
