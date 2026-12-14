# Both first-check outcomes after every fixed history

**PROOF-SKETCH.** Fix $n\ge 0$. For every $N\ge 4n+5$ there are at least two indices
$m$ among $N,N+1,N+2$ with the following property **simultaneously for every** $n$-bit
word $f$. Prescribe the first $n$ odd-time readings beside a white wall to be $f$,
the other $m-n$ odd-time readings before tick $2m$ independently and uniformly, and
all even-time readings before $2m$ black. Reconstruct the first $2m$ cells and fill
the rest with white. Each colour at the first post-support check, tick $2m$,
has probability at least $2^{-(3n+9)}$.

Here $2m$ is a width bound. The outermost cell may be white. The same two widths
work even if the observer picks the early readings after seeing the widths.

## Transferring an early history

Write $C(w)=\Theta(w)(2|w|+1)$ for the next required physical bit of the infinite
row with every even reading black and the odd readings prescribed by $w$, extended
arbitrarily. Triangularity makes the extension irrelevant. Setting that required
bit to white instead gives a black reading at tick $2|w|$ exactly when $C(w)=0$.
This is the [kit's first check](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstChecks.lean).

For $\ell\ge4n+1$ and every word $v$,

$$C(f\,1^{\ell-n}v)=C(1^\ell v).$$

Indeed the row $Y=\Theta(1^\ell v)$ starts with the stationary checkerboard through
depth $2\ell$, by triangularity and the all-black trace. Replace those $2\ell$ cells
by the corresponding cells of $\Theta(f\,1^\infty)$. The first $2n$ readings of the
replacement follow this latter trace by locality. At time $2n$ the entire row agrees
with the evolution of $Y$ by [R143, splice_merges](../../ladder/StripeHistory.lean),
since $2\ell\ge8n+2$. Thus all later readings agree. By uniqueness of reconstruction
the splice is $\Theta(f\,1^{\ell-n}v)$ with the same continuation as $Y$.
Its cell at depth $2(\ell+|v|)+1$ was outside the replacement.

## Two of three widths

Put $L=4n+1$ and $u=N-L\ge4$. Use a common uniform $u$-bit word $v$. For $i=0,1,2$
let $X_i=C(1^{L+i}v)$ and $g_i=\min(\Pr[X_i=1],\Pr[X_i=0])$. Let $Y_i$ use the same
prefix with the last two bits of $v$ omitted, and put $q_i=\Pr[Y_i=1]$.

For $i=1,2$, the kit's `four_sum` counts the disagreements between a check and the
check after deleting the first free bit. Over the four possible final pairs, the
number is one plus the earlier check with that pair omitted. Deleting the leading
one here gives exactly $X_{i-1}$. Hence

$$d_i=\Pr[X_i\ne X_{i-1}]=(1+q_i)/4\in[1/4,1/2].$$

For two bits, the smaller of agreement and disagreement probabilities is a
distance up to complementation. Its triangle inequality follows by complementing
each endpoint to minimise its disagreement with the middle bit, then taking a union
bound. Distance from a constant is the smaller colour probability. Thus
$g_{i-1}+g_i\ge d_i\ge1/4$, and $|d_1-g_1|\le g_0$, $|d_2-g_1|\le g_2$.
In particular $|q_1-q_2|\le4(g_0+g_2)$.

Write $b(q)=\min(q,1-q)$. The law of $Y_2$ is that of $X_0$ conditioned on the
first two suffix bits both being black, an event of probability $1/4$. Thus
$b(q_2)\le4g_0$. The same disagreement bound applies to $Y_1,Y_2$ since their
suffix has at least two bits. Using $|b(q_1)-b(q_2)|\le|q_1-q_2|$ gives

$$1/4\le b(q_1)+b(q_2)\le 12g_0+4g_2.$$

Consequently neither adjacent pair nor the two endpoints can both have smaller
colour probability below $1/64$. Choose the two good indices **before** choosing
$f$. Conditional on $f$ at width bound $2(N+i)$, the next $L+i-n$ free bits are
all black with probability $2^{-(L+i-n)}\ge2^{-(3n+3)}$. On that event the
transfer above gives exactly the $X_i$ check. Multiplying by $1/64$ proves the claim.

This bound is independent of the added width and weakens exponentially with the
prescribed history length. It concerns the first check at each new width. The
added physical cells may include black cells. It gives no contraction conditional
on passing successive post-support checks at one fixed width.
