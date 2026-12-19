# Which right-edge clocks can be lost?

**PROOF-SKETCH.** On the actual singleton, a recording tied to the moving right edge can tell the age modulo $2^n$ from $n$ binary samples. Even losing every other clock costs no extra samples if the losses are known and the highest clock survives. A different schedule corrects a prescribed number of arbitrary errors on whole clocks. The two guarantees count sampled cells. The arithmetic tensor statement below measures a different cost, the wire length of an algebraic representation of the records.

The camera moves with the edge. Its output contains only the sampled colours. The absolute coordinates and age are hidden. We allow a known calibration table, read locations specified relative to the recording start, and arbitrary local processing. Adaptive queries may revisit a saved strip out of chronological order. No guarantee here bounds the work of finding the cameras, computing the calibration or predicting the centre.

## Input from the kit

Write $R_d(t)$ for the cell at time $t$ and site $t-d$. For each level $m\ge0$, choose a depth $d_m\le 2^{m+1}$ where the least period doubles from $2^m$ at the preceding depth. Put $f_m(t)=R_{d_m}(t)$. Then

$$ f_m(t+2^m)=1-f_m(t). \tag{1} $$

These are actual rays, periodic from tick zero. Take the recording start sufficiently late if every sample must lie strictly east of the centre. The supporting results at kit e03ad56 are [Rule30Diagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30Diagonals.lean), [Rule30RightPeriods.leastExp_antiperiod](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean) and [Rule30LateDiagonalRank.jumpBase_spec](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30LateDiagonalRank.lean). The kit already uses these complementing shifts for triangular observations of XOR mixtures and for [Newton orders of masks](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30RightRecordMaskOrder.lean). [Rule30InversePhases](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30InversePhases.lean) reads a spatial phase on certain late strips. Here the hidden variable is time on a specified set of moving rays.

Except for the adjacent-ray repair below, the sampling arguments work for arbitrary calibrated Boolean functions satisfying (1). This permits adversarial controls without assuming those controls arise on Rule 30. Read $n\ge1$ throughout.

## A surviving ray can substitute for any lower clock

For $0\le j\le m$, set

$$V^m_j(t)=\bigoplus_{a=0}^{2^{m-j}-1} f_m(t+a2^j).$$

Shifting by $2^j$ cancels all interior terms in the XOR. The endpoints differ by (1), so $V^m_j(t+2^j)=1-V^m_j(t)$. Knowing $u=t\bmod 2^j$, the next bit of $t$ is precisely $V^m_j(t)\oplus V^m_j(u)$. The second term is calibration. One shifted parity supplies one age bit.

In particular the map from the age modulo $2^n$ to the $n$ direct readings $f_0(t),\ldots,f_{n-1}(t)$ is a permutation. Uniform starting phases give exactly fair independent readings on every subset of these levels. This samples a full clock cycle with the levels fixed.

This baseline is already implicit in [AIOvernight’s Rule30ConeCube](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30ConeCube.lean). Its `cube_injective` and `cube_surjective` give the version with a separate fixed delay $d_m$ on every clock, so the input is a column number and the direct reads are in that one column. Any fixed shift on each ray preserves (1). Applying our sampling with those delays reads a translated family of cells. Staggered samples can then use more than one column.

### An adjacent-ray repair specific to Rule 30

Suppose failed rays are known before reading, and for each failed record its neighbour one step deeper survives. Allow a choice of sample times conditional on earlier answers. Then **$n$ reads suffice**, except that one additional read may be needed when the last requested ray fails and its replacement immediately doubles again.

Decode from low to high. Consider a missing record at $d=d_j$ with the lower $j$ bits known. If $d=1$, use $R_2=R_1$ since both start at zero and toggle every tick. For $d\ge2$, the guard $R_{d-1}$ has period $2^j$ and hence is known from these low bits. Choose $0\le i\le\lceil(d-1)/2\rceil$ with $R_{d-1}(t+i)=0$. Such an offset exists by [Cappallo’s Rule30DiagonalRuns.const_le](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30DiagonalRuns.lean). The kit's `R_step` now gives

$$ R_{d+1}(t+i)\oplus R_{d+1}(t+i+1)=R_d(t+i). $$

This separates age bit $j$. There are two cases by `Rule30RightPeriods.leastExp_succ_cases`.

1. If $R_{d+1}$ keeps the period $2^{j+1}$, the two candidate pairs of readings are calibrated from the known low bits and the two possibilities for bit $j$. Their XORs differ, so a single one of the two positions, selected from the calibration, separates the candidates.
2. If the period doubles again, $R_{d+1}$ itself is the next record. Read both positions. Their XOR gives bit $j$ after removing the calibrated offset. The first reading then gives bit $j+1$ by (1), so the two readings pay for two bits. Only the final bit can waste a read.

For the last-bit exception, if cameras are confined to depths through $d+1$ and the age may have arbitrary higher bits, the extra read really is necessary. An adaptive tree of depth $n$ with $2^n$ outputs would have exactly one leaf per phase. All shallower available rays have period dividing $2^{n-1}$, so at least one path must query $d+1$. On its first such query, shifting the starting age by $2^n$ preserves all earlier answers yet complements this answer. That splits one residue between two leaves, impossible. This necessity argument is only for that depth budget.

### Gaps known before recording

Suppose the only retained levels in $0,\ldots,n-1$ are

$$-1=m_0<m_1<\cdots <m_r=n-1,$$

with $m_0$ an artificial endpoint. Write $g_i=m_i-m_{i-1}$. At level $m_i$ sample offsets $a2^{m_{i-1}+1}$ for $0\le a<2^{g_i-1}$. This one list contains all the subsets for the parities $V_j^{m_i}$ with $m_{i-1}<j\le m_i$. Decode upward from bit zero.

**The exact worst-case number of fixed reads is**

$$ \sum_{i=1}^r 2^{g_i-1}. \tag{2} $$

Here the worst case ranges over all families (1). The read offsets may be chosen using the calibration, but before the answers. For gaps 1 and 2 the cost is the number of bits, so even the actual singleton cannot improve it. With only levels 1, 3 and 5, for example, take the two readings at offsets 0 and 1 on level 1, 0 and 4 on level 3, and 0 and 16 on level 5. Six colours distinguish all 64 phases.

**Sharpness control.** Take square waves $f_m(t)=\lfloor t/2^m\rfloor\bmod 2$. Traverse the phases modulo $2^n$ cyclically in steps of $2^{m_{i-1}+1}$ starting at zero. All retained levels below $m_i$ are frozen. Each shifted read at level $m_k$ for $k\ge i$ changes exactly $2^{n-m_k}$ times on this tour. Consecutive phases must differ in the output. Thus the read counts $\ell_k$ obey

$$ \sum_{k\ge i}2^{m_i-m_k}\ell_k\ge L_i,\qquad L_i=2^{g_i-1}. $$

Let $b_k=\ell_k-L_k$ and $D_i=\sum_{k\ge i}b_k$. Prove $D_i\ge0$ by descending induction. The later baseline terms sum to $\sum_{k>i}2^{m_i-m_{k-1}-1}<1$. By summation by parts the later $b_k$ terms with weights $2^{m_i-m_k}$ sum to at most $D_{i+1}/2$, since the weights decrease and the later $D_k$ are nonnegative. If $D_i<0$, integrality gives $b_i\le-1-D_{i+1}$. This violates the displayed inequality. Taking $i=1$ proves (2).

## Unknown failures, including whole channels giving false answers

Budget $h$ known erasures and $e$ unflagged errors on entire channels, $k=h+2e$. A channel is all the sampled times on a single selected ray. Use levels $m=0,\ldots,n+k-1$, sampling

$$t+a2^{\max(0,m-k)},\qquad 0\le a<2^{\min(k,m)}.$$

This takes $(n+1)2^k-1$ cells. For bit $j<n$ each level from $j$ through $j+k$ supplies a vote via $V^m_j$. Given that earlier bits decoded correctly, all honest votes are correct. Even if all $e$ crooked channels coordinate their answers, a strict majority of the unerased votes is correct. Induction decodes the age modulo $2^n$. This works for every starting age, including ages with unknown higher bits.

### Why that many reads for a schedule which must work before calibration

Fix one nonadaptive schedule which must work for every family (1), with the decoder allowed to know the family. Then $(n+1)2^k-1$ is **optimal** in this model. Consider ages 0 and $2^j$, $j<n$. Levels below $j$ agree. For a level $m\ge j$, an arbitrary half-period of $2^m$ bits fixes the whole function. Requiring equality at the two ages gives an equation on each sampled edge $s\to s+2^j$ modulo $2^m$. The two bits must agree unless the addition wraps, in which case they must disagree. Offsets differing by $2^m$ impose the same equation. Every cycle has $2^{m-j}$ edges and one wrap. All equations can be satisfied unless an entire cycle is sampled. This also covers a loop at $m=j$.

Consequently if the number of reads $\ell_m<2^{m-j}$ on a level, its profile can be chosen to give identical answers. Profiles are chosen independently. At least $k+1$ levels must therefore meet $\ell_m\ge2^{m-j}$ for each $j$. Otherwise two age records differ in at most $k$ channels. Erasing at most $h$ of them and splitting the remaining differences between the two error patterns makes the records indistinguishable. The same obstruction applies arbitrarily late by adding a common multiple of all the sampled periods to both ages.

To sum these nested requirements without paying twice, put $J_m=\min(m,n-1)$. For threshold $j=J_m$ charge $2^{m-j}$ if met. For each lower $j$ charge only the increment $2^{m-j-1}$ if met. Total charges at level $m$ are at most $\ell_m$. At $j=n-1$ the cheapest $k+1$ charges sum to $1+2+\cdots+2^k=2^{k+1}-1$. At each lower $j$ they sum to $1+1+2+\cdots+2^{k-1}=2^k$, with sum 1 for $k=0$. The total matches the construction.

If offsets can depend on the profiles, the preceding adversary no longer applies. The square-wave control still gives a lower bound $n2^{k-1}$. For each $j<n$ ignore levels $j$ through $j+k-1$. Any two ages distinct modulo $2^n$ must remain distinguishable, by the same erasure/error argument. Traverse multiples of $2^j$ cyclically over a common period $2^M$, $M\ge n$ larger than every sampled level. Counting changes as in (2) gives $\sum_{m\ge j+k}2^{j+k-m}\ell_m\ge2^k$. Sum over $j<n$. Each read has total weight less than 2.

## Choosing the next reading after seeing the earlier colours

Return to known gaps and honest readings. Suppose $b$ low age bits have been decoded and the next available ray has level $b+g-1$. The remaining phase on this ray lives on a cycle of size $M=2^g$. In fact $u=t\bmod 2^b$ is known, and $F(x)=f_{b+g-1}(u+2^b x)$ complements after $M/2$. Reading at offset $2^b y$ gives $F(x+y)$ for the hidden $x=\lfloor t/2^b\rfloor\bmod M$. The least period of $F$ is $M$, since every proper divisor divides $M/2$. We pay for raw answers only. Computing a decision tree or scanning the calibration table is free in this model.

### Exactly one read per bit through gaps of four

Gaps 1 and 2 are covered by (2). For $g\ge3$ set $D=M/8$. Read $a=F(x)$ and $b'=F(x+2D)$. On the four multiples of $2D$ from the hidden phase the colours are now known as

$$ C=(a,b',1-a,1-b'). $$

Use a third reading at offset $D$ if $a\ne b'$, and $3D$ otherwise. Two phases with the same three answers must differ modulo $D$ unless they are the same phase. Indeed, nonzero even multiples of $D$ already rotate $C$ nontrivially. For two phases differing by $(2q+1)D$ with the same initial pair, the two answers at offset $D$ are $C_{q+1}$ and $C_{-q}$, indices modulo 4. They differ exactly when $a\ne b'$. At offset $3D$ they are $C_{q+2}$ and $C_{1-q}$, which differ exactly when $a=b'$.

This leaves at most $D$ candidates. If $g=3$ the answer is unique. If $g=4$ and two candidates remain, choose any shift separating them, which exists by the least period. Thus when all gaps are at most 4, **exactly $n$ adaptive binary answers suffice**. The lower bound is the number of leaves needed to distinguish $2^n$ phases. A single gap $g\ge3$ costs at most $2+2^{g-3}$ by eliminating one candidate per additional read.

### A quadratic bound for arbitrarily large gaps

Here is another way around the exponential cost of fixed locations. It uses only the complementing half-period. Given any current set $S$ of at least two candidate phases in $\mathbb Z/M$, let $\epsilon$ be the largest minority fraction among the answers over $S$ to any one shifted reading. Let $c=1-H_2(1/4)>0$, with $H_2$ binary Shannon entropy. Then

$$ \epsilon>\frac{c}{8g}. \tag{3} $$

To prove it, take independent uniform elements $X_i$ of $S$ and let $Y_k=X_1+\dots+X_k$ modulo $M$, $Y_0=0$. For any fixed offset $v$, replace the $k$ elements one at a time by independent copies. Conditional on all other entries at a step, the chance of changing $F(v+Y_k)$ is at most $2\epsilon$. The initial and final colours are independent draws from the same distribution, so that distribution has minority at most $2k\epsilon$ by a union bound and $2p(1-p)\ge p$ for $p\le1/2$.

For $0\le k\le\lfloor1/(8\epsilon)\rfloor$, the majority colour $G_k(v)$ is therefore defined with error at most $1/4$. It too complements after $M/2$, so it has no smaller period. Thus for any distinct $u,w$ there is an offset $v$ where $G_k(v+u)\ne G_k(v+w)$. With a fair choice between $u,w$, one can distinguish $Y_k+u$ from $Y_k+w$ with error at most $1/4$ by reading $F$ at offset $v$.

Reveal an unordered pair consisting of $X_{k+1}$ and a uniformly chosen other member of $S$. Conditional on the pair, the hidden choice is fair and $Y_k$ remains independent. Given $Y_{k+1}$ and this pair, uncertainty in that choice is at most $H_2(1/4)$ bits, since the decision plus its binary error indicator recovers the choice. Hence

$$ H(Y_{k+1})-H(Y_k)=I(X_{k+1};Y_{k+1})\ge c. $$

Indeed conditioning on the disclosed pair leaves the conditional noise entropy $H(Y_k)$ unchanged and can only reduce $H(Y_{k+1})$. Summing the increments gives $g\ge c(1+\lfloor1/(8\epsilon)\rfloor)>c/(8\epsilon)$, proving (3). Here $\epsilon>0$ follows from least period.

At each query choose a shift achieving the largest minority. It reduces the candidate count by a factor at most $1-c/(8g)$ in either outcome. Thus $\lceil8(\ln 2)g^2/c\rceil$ queries suffice, with the earlier small-gap bounds available instead whenever cheaper. This is a worst-case adaptive guarantee, with no assumption that the sequence looks random. For many gaps, sum these per-gap bounds. In particular a single level $n-1$ permits $O(n^2)$ adaptive reads for the full phase, compared with $2^{n-1}$ fixed reads for the square-wave control.

## What the arithmetic bound can see

Take the fixed noise-tolerant schedule with $k=h+2e$, and $P=2^{n+k}$. Run three copies at offsets 0, $P$, $2P$ on the same singleton. The raw time ranges are disjoint, and (1) guarantees that every copy recovers the same age modulo $2^n$. Choose a sufficiently late multiple $T$ of $P$ and one start $T+t$ per phase $0\le t<2^n$. Even allowing each observer a different admissible error pattern for each phase, no two phases have the same observed record at any one site. Choose one such record per phase per site.

Place the three records at the vertices of a unit equilateral triangle, and put a 1 at each observed triple in the joint table. At each site project onto those records and locally relabel by phase. The resulting tensor is the three-way diagonal of size $2^n$. All three projections are coordinate selections with permutations. They preserve the target norm and entrywise divisibility, and cannot increase the Euclidean norm of an approximation error.

Consequently, by [Arithmetic tensor geometry, Corollary 1.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), one summand of any $2^{o(n)}$-term sum of locally transformed wire products must cost at least $3n/2-o(n)$ in weighted wire length. This allows a dyadic represented table of denominator exponent $b_n$, an additive error divisible entrywise by $2^{q_n}$ with $q_n\ge1$ and $b_n/q_n\to0$, and another additive error of Frobenius norm $o(2^{n/2})$. Those are errors in representing the table. The adversarial channels above are separate errors in the observations used to define the table.

A price of $3n/2$ already arises on square waves with the same clock structure. Neither that price nor the sampling bounds imply a lower bound on computing the centre. The missing transfer is from a moving-edge phase to a fixed column, without supplying the age via the observing position.

## A single bit for the centre

There is a precise test for the missing transfer. It is an equivalence, so using Problem 1 to construct the predictors cannot give independent evidence for Problem 1. Here aperiodic means not eventually periodic. Choose $N=2^n$, $m=\lfloor n/2\rfloor$ and a uniform age $0\le t<N$. Give the observer the centre word $w_t$ of length $2N$ starting at $t$. The observer guesses just $f_m(t)$, with a separate arbitrary Boolean lookup $g_n$ allowed for each $n$. The target is exactly fair by (1). No tick number is supplied to the lookup.

* **If the centre is aperiodic**, the best success probability is 1 for infinitely many $n$. [Bugeaud and Kim, Theorem 2.3, p. 4](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=4) gives arbitrarily large $L$ for which the first $L+1$ length-$L$ words of the centre are distinct. Round $L+1$ down to $N=2^n$ and extend the recordings to length $2N$. All $N$ words are distinct.
* **If the centre has period $P$ from $T$**, write $P=2^a p$ with $p$ odd. For $m\ge a$, $h=2^mp$ is a multiple of $P$ that complements $f_m$. Any two ages $t,t+h$ from $T$ on give identical centre words of any common length and opposite targets. Pair consecutive blocks of $h$ ages, matching equal offsets, and pair as many as possible in the last partial pair. At most $T+h$ ages are unmatched. Every lookup has success within $(T+h)/(2N)$ of $1/2$.

Even a fixed positive advantage infinitely often would therefore imply Problem 1. In fact in the periodic case the advantage multiplied by $2^{n-m}$ stays bounded by $(T+p)/2$. Any choice of $m=m(n)$ with $m$ and $n-m$ tending to infinity gives the same test. One may substitute any parity $V^r_m$ with $r\ge m$, or any target that complements under $2^m$.

**One XOR is sufficient in the forward implication.** By [the kit’s Kronecker criterion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/equivalents/Rule30Equivalents/LinearRelations.lean), `problem1_iff_hankel_det_zmod_two`, the leading binary Hankel matrices of the centre have unbounded nonsingular sizes under Problem 1. Here is a direct argument in this case. The $1\times1$ matrix works because $c_0=1$. Given nonsingular size $r$, solve

$$ c_{t+r}=\bigoplus_{i<r} a_i c_{t+i} $$

for the coefficients on $0\le t<r$, and let $s\ge r$ be the first failure. Such a failure exists since a recurrence on a finite binary state space forces eventual periodicity. In the size-$(s+1)$ Hankel matrix replace columns $C_j$ by $C_j\oplus\bigoplus_{i<r} a_i C_{j-r+i}$ for $j=s,s-1,\ldots,r$ in descending order. The upper right block vanishes and the lower right block has ones on the antidiagonal and zeros above it. Thus the larger matrix is nonsingular too.

Round each such size $r$ down to $N=2^n$. The first $N$ rows on the first $2N$ columns still have full row rank. Any length-$N$ target vector, including the right-ray bit, is an XOR of a subset of at most $N$ columns. The same mask predicts it from each centre recording at this scale. Thus the advantage criterion holds even for a single parity mask per scale. This is a finite linear representation with no bound on the work of finding the mask.

### A surprise from random parity masks

The parity test can use **arbitrarily slowly growing numbers of sampled centre cells** if we ask for a small enough advantage. This is an existence proof by averaging, with no numerical experiment. Take any integers $1\le k_n\le N/2$ tending to infinity, for example $k_n=n$. Set $m=\lfloor(\log_2 k_n)/4\rfloor$. Let $A_n$ be the best success probability minus $1/2$ for an XOR of at most $k_n$ chosen offsets among the $2N$ centre ticks, with an optional final inversion. Then

$$\text{Problem 1}\quad\Longleftrightarrow\quad
\sup_n \frac{N A_n}{2^m}=\infty.$$

The periodic bound above gives one direction. For the other take a full-row-rank scale and write $k=k_n$. Pick at most $k$ columns of the binary Hankel rectangle, grouping its $N$ rows by their values on these columns. We can obtain **at least $k$ groups of odd size**. Start with no columns. Whenever an even nonempty group exists, its rows have nonzero XOR since the rows are independent. A previously unused column therefore splits that group into two odd groups. Every old odd group keeps one odd descendant. If all groups are odd and fewer than $k$, split a nonsingleton group with a differing column. This preserves the odd count and creates a nonempty even group. The initial group is even, so at least every second step gains two odd groups until the goal is reached.

Now choose an XOR mask by including each selected column independently with probability $1/2$. Write $y_t=(-1)^{f_m(t)}$, and $Z_t$ for the sign of the parity from row $t$. Distinct projected rows give $\mathbb E[Z_tZ_s]=0$ because one selected column differs. Within a group the product is 1. Thus

$$\mathbb E\left(\sum_{t<N} y_t Z_t\right)^2
=\sum_{\text{groups }G}\left(\sum_{t\in G} y_t\right)^2\ge k.$$

Every odd group contributes at least one. Some mask, complemented if needed, therefore gives $A_n\ge\sqrt{k}/(2N)$. The scaled advantage is at least $k^{1/4}/2$ at infinitely many scales. The argument at full rank works for every target vector. An unbounded **absolute** signed correlation at a fixed $m$ already excludes eventual periods dividing an odd multiple of $2^m$, in particular period two when $m=1$.

In fact the fixed-$m$ exclusion is an equivalence when $k_n\to\infty$. If the centre is aperiodic, the full-rank argument gives unbounded absolute correlation. If it has a least eventual period $P$ divisible by $2^{m+1}$, the $P$ successive words of length $P$ on the periodic tail are distinct, and the target is also $P$-periodic. Average over all masks of these $P$ coordinates. The same identity gives a mean square of $P$ over one period. A mask with nonzero correlation repeats that contribution each period. The initial transient changes the sum by a bounded amount, and the mask eventually fits the budget. This covers both alternatives to an eventual period of the form $2^a p$ with $a\le m$ and $p$ odd. For $m=1$ the target is simply the repeating word $0011$, from $R_1=R_2$ toggling and $R_3$ toggling only on odd ticks.

This argument says that a sparse mask exists. Its guaranteed fractional advantage can be vanishingly small, so it cannot replace the perfect predictor in the tensor argument below. The existence proof uses full-rank rectangles, themselves equivalent to Problem 1 at unbounded scales. A new proof via the masks would need an independent source of signed correlation on the actual orbit.

### Why the number of sampled cells must be allowed to grow

For each fixed $m$, bounded signed correlations with **every mask of bounded weight** can coexist with aperiodicity. This holds uniformly over the offsets, even if they are chosen afresh at every scale. Here is a control outside Rule 30. Put ones precisely at

$$p_j=4^{j+1}+j,\qquad j=0,1,\ldots.$$

This word has infinitely many ones with gaps tending to infinity. Let $L=2^{m+1}$ and $y_t=(-1)^{f_m(t)}$. Every full period of $y$ sums to zero. At a single offset $s$, the signed sum over $0\le t<N$ with $t+s=p_j$ is bounded by $m+L$. Indeed the indices $j$ in range are consecutive, and for $j\ge m$ one has $p_j-s\equiv j-s\pmod L$.

Two distinct offsets can hit ones simultaneously at most once. All positive differences $p_j-p_i$ for $i<j$ are distinct since $p_j>2p_{j-1}$ separates the ranges belonging to different larger endpoints. For $k$ offsets write $r_t$ for the number hitting ones at age $t$. The mask sign is $1-2(r_t\bmod 2)$ and $0\le r_t-(r_t\bmod 2)\le 2\binom{r_t}{2}$. Thus

$$ \left|\sum_{t<N} y_t(-1)^{r_t}\right|
\le L+2k(m+L)+4\binom{k}{2}. $$

Even an arbitrary Boolean lookup on these $k$ cells only changes the last constant from 4 to 6. Indeed, write its output sign as its value on all zeros plus the sum of the individual changes for each hit. This formula is exact when $r_t\le1$. Its error for $r_t\ge2$ is at most $2+2r_t\le6\binom{r_t}{2}$. A decision tree reading at most $k$ cells adaptively uses at most $2^k-1$ distinct offsets across all branches, so the same argument applies with that larger bound.

For every fixed read budget, division by $2^m$ gives a bound independent of $N$, the offsets **and even the clock level $m$**. In contrast any budget $k_n\to\infty$ yields unbounded scaled correlations for this same word at the levels in the sparse-mask test. To see that the Hankel proof applies even though this word starts with zeros, start it at size $p_0+1$. That matrix has ones on the antidiagonal and zeros above it.

### A fixed tensor shape with a robust price gap

Return to $m=\lfloor n/2\rfloor$ and allow unrestricted masks. Two sites read the target bit and the third records the guess. Form the $2\times2\times2$ table

$$ M_n=\frac{2}{N}\sum_{t<N}e_{g_n(w_t)}\otimes e_{f_m(t)}\otimes e_{f_m(t)}. $$

Take $n$ independent copies of that same table on the unit equilateral triangle. Use the arithmetic error model above with norm error $o(\|M_n^{\otimes n}\|_F)$, $b_n/q_n\to0$ and $2^{o(n)}$ summands. Count the largest wire cost among summands divided by $n$.

Under Problem 1 choose the best parity masks. At every perfect scale $M_n$ is exactly the binary three-way diagonal. Corollary 1.2 of the arithmetic paper, restricted to that subsequence, forces limsup cost per copy at least $3/2$. Equivalently apply its inequality (1.1) directly on those scales.

Under eventual periodicity **every** sequence of lookups admits a representation of cost 1 per copy with vanishing error. Indeed let $v_n$ be the two empirical guess probabilities, and $Q_n=v_n\otimes D_{BC}(2)$ with $D_{BC}(2)$ the shared binary label between the target readers. Pairing ages as above shows that each of the four possible nonzero entries of $M_n-Q_n$ has absolute value at most $\delta=(T+h)/N$. Thus $\|M_n-Q_n\|_F\le2\delta$ and $\|M_n\|_F\ge1$ by the sum of its four entries. The relative error on $n$ copies is at most $2n\delta(1+2\delta)^{n-1}$ by telescoping, which tends to zero. Use the single wire of dimension $2^n$ for $Q_n^{\otimes n}$, with a local factor $v_n^{\otimes n}$. Its entries are dyadic with denominator exponent at most $n^2$. Take $q_n=n^3$ and zero divisible error.

This gap relies on allowing vanishing norm error. A tiny dependence can survive exact rank tests. The test changes what must be shown about the centre to an advantage in guessing a prescribed, perfectly balanced right-edge bit. Establishing that advantage from the dynamics remains open.
