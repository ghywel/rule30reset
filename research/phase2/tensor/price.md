# What three observers can recover from Rule 30

**A working derivation from the two supplied papers.** The bounds below are for algebraic representations of observation tables. They are conditional on the papers' tensor theorems and have not been formalised or independently refereed. The observations come from the ordinary single black seed. All logarithms are base 2.

## A result in one paragraph

Let two observers know the starting age of a recording, and let a third see only a word from the centre column. Put them at the corners of an abstract equilateral triangle of side one. The extra wire cost of including the third observer is exactly half the order-2/3 Rényi entropy of the observed words for exact reconstruction, and half the Shannon entropy under the arithmetic paper's two permitted errors. Here “cost” means the optimal asymptotic rate in the precise model below. Both quantities test balance for a one-tick word, and both detect eventual periodicity when the words grow. They measure how much the centre tells the third observer about the age. They do not time an algorithm for a single digit.

## 1. The age comes from the row

Write $a_j(s)$ for the bit in column $j$ at tick $s$ and $c_s=a_0(s)$. Take $N$ possible recording starts $0\le t<N$.

| Observer | Record starting at $t$ |
|---|---|
| A | The $L$ centre bits $w_t=c_t\ldots c_{t+L-1}$ |
| B | Columns 1 and 2 for $N+1$ ticks |
| C | Columns 3 and 4 for $N+3$ ticks |

The square spacetime grid and the triangle used to price the records serve different purposes. The triangle specifies who holds which data and what a wire costs.

Rule 30 gives the inverse step

$$a_{j-1}(s)=a_j(s+1)\mathbin{\mathrm{XOR}}(a_j(s)\mathbin{\mathrm{OR}}a_{j+1}(s)).$$

Each step to the west costs one tick of the recording. Starting with columns $p,p+1$ and $N+p$ ticks gives the row at time $t$ down through position $1-N$. The leftmost black is at $-t$ because the exterior is white and the left edge advances once per tick. Thus **either eastern pair alone identifies $t$**. This does not require an assumption about the centre. There is no uncertain extrapolation in these age labels.

Use one basis vector for each possible record. In the joint table put a 1 at each observed triple and 0 elsewhere. Relabel the two eastern records by the ages they determine. On the observed coordinates this gives

$$T_{N,L}=\sum_{t=0}^{N-1} e_{w_t}\otimes e_t\otimes e_t.$$

Unused coordinates can be projected away and restored with zero entries. Both operations are local. Projection preserves entrywise divisibility and cannot increase Euclidean error. The table has $N$ ones, so its Frobenius norm is $\sqrt N$.

## 2. What the cost measures

Use the unit equilateral placement. A wire supplies the same $d$-valued index at its two ends and costs $\log d$. Each site can perform arbitrary local complex linear maps for free. The maps may act on all of that site's incident indices jointly. A representation is a sum of these locally transformed wire products. Charge the **largest total wire cost of any one summand**. We use the three vertices as sites. This model allows cancellations and puts no time charge on local decoding.

For fixed $N,L$, take $r$ independent copies of the table. These are independent choices of recording age from the same orbit. They are not $r$ extra ticks. Allow $2^{o(r)}$ summands. The rate is the infimum over these schemes of the limsup of the charged cost divided by $r$. Use either exact equality or

$$T_{N,L}^{\otimes r}=Z_r+G_r+E_r,$$

where $Z_r$ is the represented tensor, $Z_r$ has entries in $2^{-b_r}\mathbb Z$, $G_r$ has entries in $2^{q_r}\mathbb Z$, $b_r\ge0$, $q_r\ge1$ are integers, $b_r/q_r\to0$, and $\|E_r\|_F/\|T_{N,L}^{\otimes r}\|_F\to0$. An integral table correct modulo two is included by taking $b_r=0$, $q_r=1$, $E_r=0$. This error model does not mean that a fixed percentage of bits may be wrong in a simulated trajectory.

Write $m_w$ for the number of starts giving word $w$ and $p_w=m_w/N$. Use only observed words. The two rates are

$$R_{\rm exact}=\tfrac32\log\sum_w m_w^{2/3}
=\log N+\tfrac12 H_{2/3}(p),\qquad
R_{\rm mixed}=\log N+\tfrac12 H_1(p),$$

where $H_{2/3}(p)=3\log\sum_w p_w^{2/3}$ and $H_1(p)=-\sum_w p_w\log p_w$.

**Exact lower bound.** In the first paper's Theorem 1.1, the price of a common three-way label with $d$ values is $\tfrac32\log d$. For the associated spectral point $F$, price is $\tfrac32\log F$. A wire of dimension $m$ costs $\log m$, so $F=m^{2/3}$. Our table is a direct sum over words at all three sites. Each word fixes the first site and leaves a wire of dimension $m_w$ between the other two. Additivity gives $F(T)=\sum_w m_w^{2/3}$. Prices add across copies. A sum of $M$ alternatives increases the largest price by at most $\tfrac32\log M$, which is $o(r)$ here. This proves the lower bound. The same expression is the exact spectral price of the single table.

**What happens under errors.** Group $r$ copies by the counts $k_w$ of each word, called their type. The type is readable at every site. At B and C the word is a function of the age. Local coordinate selection of a type, followed by relabelling, gives the product of a shared three-way label and a B–C wire of dimensions

$$D_k=\frac{r!}{\prod_w k_w!},\qquad J_k=\prod_w m_w^{k_w}.$$

The first index specifies the ordered word sequence. For each such sequence, the second specifies which occurrence of each word was used. Its size is the same for every sequence of that type.

The fraction of squared norm in that type is $D_kJ_k/N^r$, the multinomial probability with probabilities $p$. Types with $|k_w/r-p_w|\le r^{-1/4}$ for all $w$ have combined mass tending to one by the variance bound. The type projections use disjoint coordinate blocks. By averaging, some such type has relative error tending to zero after projection, and the denominator and divisible-error conditions survive. Apply the arithmetic paper's Theorem 1.1, inequality (1.1), to this product of labels. Its full coordinate count is $D_k^3 J_k^2$, with logarithm $O(r)$ for fixed $N,L$. Both error coefficients tend to zero. The sum bound then forces a term costing at least

$$\tfrac32\log D_k+\log J_k-o(r)
=r\left(\log N+\tfrac12H_1(p)\right)-o(r).$$

Here $r^{-1}\log D_k\to H_1(p)$ by the factorial estimate, and $r^{-1}\log J_k\to\sum_w p_w\log m_w=\log N-H_1(p)$. The use of the arithmetic result is on a product of shared labels **after** type selection. The full table need not itself be such a product.

**Why exact parity makes a difference.** If $E_r=0$ is required, even allowing divisible errors and $b_r/q_r\to0$ gives the **exact rate**. Select the type maximising $D_k J_k^{2/3}$, irrespective of probability. Its value is at least $(\sum_w m_w^{2/3})^r$ divided by the number of types, which is polynomial in $r$. There is no small-norm term to amplify by selecting a rare type. Inequality (1.1) on that type gives the exact rate as a lower bound. For integral entries congruent modulo two, Theorem 8.1 gives the type's full lower bound even before taking limits. So using integer lifts and taking parity at the end does not save wire cost in this model. It is the permitted loss of small total norm that changes the entropy.

**Achievability.** The next paragraph constructs a three-way diagonal of size $D$ from wires of total cost $\tfrac32\log D+o(\log D)$ as $D$ grows. Add the B–C wire and use one summand per type. There are at most $(r+1)^{\#\{w\}}$ types. For exact recovery keep all of them. The multinomial expansion gives $D_k J_k^{2/3}\le(\sum_w m_w^{2/3})^r$ for every type, attaining the exact rate up to $o(1)$ per copy. For mixed recovery keep just the typical types. Their costs per copy converge uniformly to the mixed rate, and the omitted mass has vanishing relative norm. These constructions are integral, with $G_r=0$. A type of bounded diagonal size costs only bounded overhead.

**Triangle construction.** Here is a self-contained use of [Behrend's progression-free construction](https://arxiv.org/abs/0801.4310). For large $u$ take $u$ digits in base $2u$, each digit from $0$ to $u-1$. Keep vectors of one common squared length, choosing a most frequent length. Their integers form a set $S$ of size at least $u^u/(1+u(u-1)^2)$ below $M=(2u)^u$. If $a+b=2c$ in $S$, no carries occur and the digit vectors satisfy the same equation. Equal norms force equality. Put dimension $3M$ on each triangle edge with labels $i,j,k$ in $[0,3M)$. At the three vertices retain pairs satisfying $j-i\in S$, $k-j\in S$, $k-i\in\{2s:s\in S\}$, respectively. The three conditions force equal successive differences. Each local pair therefore determines the full triple. There are at least $M|S|$ triples by taking $i<M$, and these can be trimmed to any smaller diagonal. Choosing the first $u$ whose stated lower bound on the number of triples reaches $D$ gives $3\log(3M)=(3/2+o(1))\log D$ because successive logarithmic scales have ratio tending to one.

## 3. Consequences for the prize questions

**Problem 1.** Take $L=N-1$ for $N\ge2$. Each of the two rates reaches $\tfrac32\log N$ exactly when all $N$ records at A differ. By [Bugeaud and Kim, Theorem 2.3, p. 4](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=4), an infinite word is eventually periodic exactly when, for every sufficiently large $n$, a length-$n$ word repeats in its first $2n$ letters. Those are precisely the $N=n+1$ starts here. Thus **Problem 1 holds exactly when the maximum is hit for infinitely many $N$**. Equivalently one can take $L=N$, since lengthening distinct words preserves distinctness and a periodic tail eventually forces a collision.

There is a second statement without taking copies. For one table per $N$, allow $N^{o(1)}$ summands and the same two error conditions with limits in $N$. Problem 1 is equivalent to every such scheme having limsup of maximum term cost divided by $\log N$ at least $3/2$. At the distinct scales the projected table is a three-way diagonal of size $N$, so (1.1) applies with $N^3$ coordinates. Conversely, with preperiod $T$ and period $P$, there are at most $T+P$ word blocks. One exact wire per block in separate summands costs at most $\log N$ in the largest term. This is the sharp high threshold because the triangle construction for the age label followed by a local map to $w_t$ always costs at most $(3/2+o(1))\log N$.

**Problem 2.** Take $L=1$. The excess above $\log N$ is half the entropy of the empirical pair (white fraction, black fraction), using the appropriate entropy in each model. It tends to $1/2$ exactly when the black fraction tends to $1/2$. Alternating bits attain that maximum at every even sample size. Thus this test measures balance without implying aperiodicity or normality. With $L$ fixed above one, attaining the limiting excess $L/2$ tests uniform frequencies for *all* words of that length.

**A useful control.** A record that is white except at tick 31 has 32 different length-31 windows at starts 0 through 31. One misses the black tick entirely and the other 31 place it at different offsets. Its price at this scale is maximal even though the sequence is eventually constant. This is why the phrase “infinitely many” cannot be dropped.

**An unconditional neighbour bound.** With $L=N$, the centre and column $+1$ together decode the age by the same inverse argument with $p=0$. Their two word entropies therefore sum to at least $\log N$ by Shannon subadditivity. At least one column has mixed rate at least $\tfrac54\log N$ when tested separately with the same age labels. To keep the readers disjoint for either test, use eastern pairs (2,3) and (4,5) for $N+2$ and $N+4$ ticks. The winning column may depend on $N$. This is the point where a neighbour result still falls short of the centre.

**Problem 3.** The input is a time index and the task is one centre bit. In the table model the eastern records recover an age using $O(N)$ observations and the local maps are free. Even a very easy injective label can have full geometric price. No running-time lower bound follows. See the [prize statement](https://www.rule30prize.org/).

## 4. What the test misses in R243

After a fixed prefix let $m$ further XY/YX choices be free. Each choice flips its own reconstructed probe at depth $128k+78$ when the earlier choices are fixed. The $m$ probe bits therefore form a triangular permutation of the $2^m$ continuation words. Each of the two time records sampled at offsets 78 and 82 separately identifies the word. The joint table of those two time records and the spatial probe record is a three-way diagonal up to basis permutations, with exact price $3m/2$.

Forcing all new probes white picks a **single** word. Its table has price zero. Removing that word from the full table changes relative Frobenius norm by $2^{-m/2}$ and leaves exact price $\tfrac32\log(2^m-1)$ for $m\ge1$. The arithmetic lower bound survives the omission. The remaining 127 positions are exactly the data one would need to constrain the exceptional word. The all-history lower bound cannot decide its fate.

## Sources and scope

- [OpenAI, Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), Theorem 1.1 and §1.1. [OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), Theorem 1.1, Corollary 1.2 and Theorem 8.1. The Rule 30 construction and rate derivation above are applications, not claims attributed to the papers.
- Changing binary to negabinary is a local relabelling when it encodes the same finite record injectively. Both 2 and −2 are rational and have the same 2-adic valuation. That change alone does not furnish the separate approximations at number-field places required by §16 of the arithmetic paper.
- The entropy calculation works for any record function with two readers each able to recover the age. Rule 30 supplies those readers in its own spacetime diagram. A prize advance would need a bound on which repeated centre records its local dynamics actually allow.
