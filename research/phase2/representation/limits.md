# Can the 101 terms be absorbed into a few registers?

R193–R200 · [Signed rows](signed.md) · [K143](README.md) · 16 December 2026
All deductions here are **PROOF-SKETCH** unless otherwise stated.

Three questions have different answers. A sequence of marks can encode an entire
row. An ordinary fixed-dimensional polynomial system cannot generate the packed
rows, even with hidden registers. A formula for a single selected bit is still possible.

## 1. Recovering an unknown row by signed arithmetic

Take any right-bounded row, possibly infinite to the left, with its reference edge
fixed. Work modulo $2^m$ using just the first $m$ signed digits. The boundary term
in [Signed.lean](Signed.lean), `partial_sum`, is a multiple of $2^m$.

1. Choose $r≥1$ with $P=2^r$ a period of that prefix. A uniform choice is the
   kit's $r=\max(1,B(m))$ by
   [GateClocks.prefixExp_le_B](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateClocks.lean).
   Here $B(m)=\lceil m/2\rceil+O(\log^*m)$ is a period **bound**.
2. Observe the 101 masks alone for $P$ ticks and set $C=\sum_{s<P}3^{P-1-s}B_s$
   using the signed mask integers. The signed update gives
   $(3^P-1)X_0\equiv2C\pmod{2^m}$.
3. For $m>r+2$, divide both sides by $2^{r+2}$. This is legal because
   $v_2(3^P-1)=r+2$, by squaring from 9. The odd quotient can be inverted, giving

$$X_0\equiv (C/2^{r+1})\left((3^P-1)/2^{r+2}\right)^{-1}\pmod{2^{m-r-2}}.$$

Thus a cycle's worth of marks recovers nearly half the bits in the worst-case
bound. Letting $m$ grow recovers *every* bit. This is an injectivity statement on
right-bounded rows with a common coordinate system. The uniform period used here
costs exponentially many readings in $m$. [The vertical decoder](signed.md#4-the-marks-are-a-code-for-the-cells)
instead needs a terminal state and a sliding window of six masks.

## 2. A fixed polynomial machine cannot generate the packed rows

Suppose a machine has finitely many integer registers. One tick applies a fixed
vector of integer polynomials to them, with arbitrary hidden registers allowed.
The output is any fixed integer polynomial of the registers. A clock register
allows polynomial dependence on the time as well.

**Claim.** Such a machine cannot generate the single-seed whole-row integers
in binary or base −2, or their signed 101 masks, even on an eventual tail.
This holds for every base divisible by two with absolute value at least two for
the whole rows. We allow a fixed finite control and branches selected by residues
modulo a fixed modulus. Division by two, operations on all bits, growing moduli,
and reading a digit at an increasing position are outside this assertion.

### Fast returns in the low digits

1. Call an integer sequence $x$ here subject to the return condition if for all
   large $r$, uniformly in $t$,
   $$x_{t+2^r}\equiv x_t\pmod{2^{\lfloor3r/2\rfloor}}.$$
   The same congruence holds for any positive multiple of the time increment.
   [Rule30RightPeriods.per_upper](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)
   gives it for the packed rows. Each of the first $\lfloor3r/2\rfloor$ bits
   is periodic with period dividing $2^r$. The signed masks inherit the same
   property since they only look towards smaller indices. Each arithmetic
   subsequence of the output inherits it too.
2. The rows are all different since the occupied width grows, and finite
   digit strings are unique in these bases. The signed mask sequence cannot
   be eventually periodic either. Otherwise a periodic integer generator
   for the masks and $X_{t+1}=3X_t-2B_t$ would give a polynomial machine for
   the signed rows (initialize at the start of the periodic tail).

### Why a hidden state cannot fix this

The following argument proves that **any** output satisfying the return condition
from this machine must be eventually periodic. It uses a finite-difference idea
related to [Poonen, Theorem 1 and its proof](https://arxiv.org/pdf/1307.5887).
We allow singular derivatives by taking differences after a delay.

1. First remove any residue-controlled branching by sampling once per eventual
   cycle of the finite control and the residue vector. Every phase now has a fixed
   polynomial update $F$ and polynomial output $g$. It suffices to handle each phase.
2. Past the transient modulo 16 choose a phase and write $z$ for the state there.
   Some power $F^p$ fixes $z$ modulo 16. Its derivative matrix at $z$ modulo four
   has an idempotent positive power, since powers of a matrix over a finite ring
   eventually cycle. Choose that power $k$ and put $h=pk$. The chain rule gives
   $D(F^h)(z)^2=D(F^h)(z)$ modulo four.
3. In coordinates $z+4y$ the polynomial $H(y)=(F^h(z+4y)-z)/4$ is integral.
   Its constant and all degree-two and higher coefficients vanish modulo four.
   Its linear part is idempotent there. Thus $H\circ H-H$ vanishes **coefficientwise**
   modulo four. Pullback $Uf=f\circ H$ on integer polynomials satisfies
   $(U^2-U)^j f\in4^j\mathbb Z[y]$ by repeated application.
4. Set $u_n=g(F^{hn}(z))$ and $\Delta u_n=u_{n+1}-u_n$. Applying the last
   divisibility to $g(z+4y)$ and evaluating at zero gives $4^j\mid\Delta^j u_n$
   for $n≥j$ because $U^2-U=U(U-I)$. For any earlier $n$, replace it by
   $n+2^r$ with $r$ large. The return condition transfers the divisibility back.
5. If $\Delta u_n≠0$ at some $n$, take the **largest** $j≥1$ minimizing
   $v_2(\Delta^j u_n)-j$, with $v_2(0)=\infty$. A minimum exists since the
   preceding bound is at least $2j$ before subtracting $j$. Write
   $v=v_2(\Delta^j u_n)$. Expand the displacement of $\Delta^{j-1}u_n$ over
   $2^r$ steps using $(1+\Delta)^{2^r}-1$. The first term has valuation $r+v$.
   For $l≥2$ the valuation is at least
   $r-v_2(l)+v+l>r+v$, by the binomial identity
   $l\binom{2^r}{l}=2^r\binom{2^r-1}{l-1}$ and maximality of $j$.
   There can be no cancellation of the first term. This contradicts the return
   bound for large $r$.
6. Consequently each sampled output is constant. Use a common multiple for the
   idempotent powers of the finitely many phases modulo 16. It works for *every*
   sufficiently late starting state because the derivatives depend only on its
   residue. Thus the full output is eventually periodic, a contradiction.

### Even linear recurrences with polynomial coefficients fail

Suppose $\sum_i p_i(t)x_{t+i}=0$ on a tail with rational polynomials, cleared
to integers. Subtract from the identity at $t+2^r$, using the return condition,
and divide by $2^r$. Modulo $2^{\lfloor3r/2\rfloor-r}$ this gives
$\sum_i p'_i(t)x_{t+i}=0$ for large $r$. Since the integer is fixed, it vanishes.
Repeat until a nonzero constant-coefficient relation remains.

A rational linear recurrence also fails even when it divides by an even integer.
On the rational span of the consecutive state vectors $v_t=(x_t,\ldots,x_{t+d-1})$
from a late tail, let $T$ be the companion update. Choose a basis from those
vectors. The minimum entry valuation of $A_r=T^{2^r}-I$ is at least
$\lfloor3r/2\rfloor-C$ by the return condition and the fixed change of basis.
If nonzero with minimum valuation $m≥2$, then $A_{r+1}=2A_r+A_r^2$ has minimum
valuation exactly $m+1$. This cannot sustain the bound. Hence a power is the
identity on the span, forcing periodicity. This argument concerns the sequence
of **whole integers**. For the centre bits that last conclusion would already
require a proof of Problem 1.

## 3. What about local recodings of every initial row?

**Second read of K143 §§3–4.** The even-tail equivalence holds directly since
$\{x/2\}<1/2$ iff $\lfloor x\rfloor$ is even. This checks the reduction only.
The fixed-point argument is valid for an invertible shift-commuting recoding
onto a group shift. A fixed affine coset of size three gives a shift-invariant
subgroup of size three inside some finite spatial-period group of size $2^n$,
which is impossible. Neither argument rules out a formula tailored to the seed.

There is a stronger restriction on finite local encoders. Suppose a binary row
is encoded locally into a closed subgroup of $G^{\mathbb Z}$ for a finite group $G$.
Allow a continuous affine map depending on the time, followed by an arbitrary
decoder reading at most $b$ group elements. Even a nonlinear local encoder
and decoder of this kind cannot give the centre for **all** rows and times.

1. For fixed time $n$, compactness and continuity make the decoded bit depend on
   finitely many source cells. Pad outside with zeros, including the full Rule 30
   cone in the finite sample. Scan fair input bits left to right. Each new bit
   changes the encoded row by right multiplication by a group element determined
   by that bit and at most $w$ previous bits, where $w$ is twice the encoding
   radius. Indeed compare the two zero-padded prefixes and cancel everything
   outside the changed encoding window.
2. For $A(y)=c\alpha(y)$ this updates the observed output by right multiplication
   by the corresponding projection of $\alpha$ of the change. Track two products
   in parallel for the ordinary input and the one with its easternmost cone bit
   flipped. Keep the last $w$ ordinary bits. The second register's input history
   is determined from those bits and scan position.
3. The resulting transitions on at most $S=2^w|G|^{2b}$ states are doubly stochastic.
   Each next register has two predecessor choices counting the fresh bit,
   and multiplication by a specified group element is bijective. Starting from
   one state, the support cannot shrink. If it stays the same size, every incoming
   edge into the next support comes from the old support, so minimum positive
   mass cannot decrease. If it grows, minimum positive mass drops at worst by
   a factor two. Thus any positive final event has probability at least $2^{1-S}$.
4. The kit's [eastern extremity influence](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ConeNoiseStability.lean#L963)
   is exactly $2^{-n}$ for the two apex bits to differ. This contradicts the
   bound at large $n$.

The fixed register result above concerns **one** orbit. This last argument needs
every initial row, even though it needs only one output site.

## 4. Exactly when does the backwards code allow automatic indexing?

**PROOF-SKETCH using the certified decoder.** A finite-alphabet sequence is
2-automatic if a finite machine can produce its $n$-th symbol from the bits of
$n$. Equivalently its kernel, the family of sequences
$n\mapsto f(2^r n+i)$ with $0≤i<2^r$, is finite. See the kit's
[TwoKernelCartier](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30TwoKernelCartier.lean)
for Boolean sequences. A finite tuple is handled coordinate by coordinate.

**The 13 mask streams are jointly 2-automatic if and only if the sequence of
terminal states is 2-automatic.** In particular, if the marks around the centre
were all indexable by such machines, the actual centre would be too.

1. The state determines all 13 indicators. For the last triple the hidden final
   bit matters only if the penultimate bit is zero, when their OR reveals it.
2. In the other direction let $S_t=f_t(S_{t+1})$. The decoder supplies a
   function $f_t$ from the six masks ending at $t$. Extend each partial function
   arbitrarily on invalid inputs, and take constants for the first five ticks.
   The sequence of functions has finite kernel. Indeed fixed delays of a
   finite-kernel sequence still have finite kernel, since each sampled sequence
   is another kernel member shifted by one of finitely many indices, up to a
   bounded initial prefix. Tuples, letter maps and finite alterations preserve this.
3. Consider the composition across any fixed subinterval of the aligned blocks
   $[2^r n,2^r(n+1))$, with endpoints specified as offsets within a block.
   As a function of $n$, this composition sequence has only finitely many
   possibilities over **all** ranks and offsets. Each constituent is chosen
   from the fixed finite kernel of $f$. The resulting map depends only on the
   tuple of all kernel values at $n$, a finite alphabet, and takes values in
   the finite set of state transformations.
4. For any one sequence of whole-block maps, the backwards equation on
   $S_{2^r n}$ admits at most 24,576 infinite solutions. More distinct solutions
   would have distinct finite prefixes of a common length, yet each prefix
   follows from its final state. Thus there are finitely many aligned state
   sequences. Composing a suffix of a block with the next aligned state
   handles every $S_{2^r n+i}$. This proves the finite-kernel assertion.

This deduction is qualitative. It supplies neither a finite kernel for the
actual marks nor a construction of the correct endpoint from a finite prefix.
An aperiodic mask by itself need not be difficult to index.
