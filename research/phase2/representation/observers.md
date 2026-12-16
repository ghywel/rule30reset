# Two ways to read the same pyramid

R193–R200 · 16 December 2026 · [Signed rows](signed.md) · [K143's comparison](README.md#2-what-stonehams-proof-needs-besides-a-simple-representation)

**PROOF-SKETCH.** Both readers take one genuine single-seed cell each tick.
The first stays on each right diagonal for many cycles and fails binary normality.
The second interleaves diagonals and produces a normal, transcendental real with
digit access in time polynomial in the length of the index. Neither is the centre.

## 1. Dwelling has a cost

Write $R_j(t)$ for the cell at right depth $j$, hence at site $t-j$. The rule says
it flips exactly when $R_{j-1}$ or $R_{j-2}$ is black. Write $p_j,s_j,h_j$ for its
black frequency, flip frequency and frequency of the spatial 101 with *left* end
at that depth. Take means over a common period of the relevant diagonals.

1. For $a,b,c=R_j,R_{j-1},R_{j-2}$ and $a'$ the next value of $a$, direct
   substitution gives
   $$2(a\lor b)+(b\lor c)=a'+a+2b+2a(1-b)c.$$
   Averaging gives the exact identity
   $$2s_{j+1}+s_j=2p_j+2p_{j-1}+2h_j.$$
2. On the path $j(t)=\lfloor\log_2(t+1)\rfloor$ each epoch lasts $2^j$ ticks.
   That's a whole number of periods. If the trace were normal, black frequency
   and flip frequency would both tend to one half. Subtract consecutive prefix
   counts at the epoch endpoints. Because each epoch is comparable to its entire
   past, $p_j,s_j$ would both tend to one half. The identity would force
   $h_j\to-1/4$, impossible.
3. Simple balance on this path is equivalent to $p_j\to1/2$. For sufficiency
   even an incomplete epoch has at most one leftover cycle, of length
   $2^{\lfloor(2j+1)/3\rfloor}=o(2^j)$ or less by the kit. Any limiting
   frequency must be one half, since at every new doubling depth the second
   half of the cycle complements the first. Convergence itself remains open here.

There is an even broader obstruction. The kit's
[DiagonalWords](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30DiagonalWords.lean)
excludes 00100 and 11011 on any fixed right diagonal. If the number of changes of
depth is $o(N)$, at most four five-bit windows per change can contain either word.
Their frequencies vanish. A normal path would require a joint frequency of $1/16$.
This applies even to dwell schedules without clean cycle boundaries. The centre
changes depth every tick, so neither obstruction decides Problem 2.

## 2. Interleaving real cells gives a normal number

Define $d(j)$ as the first positive depth with a black cell on row $2^j$.
The kit's [ConeCube.fresh_digit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30ConeCube.lean)
says that $R_{d(j)}(t+2^j)=1-R_{d(j)}(t)$. It follows that

$$R_{d(j)}(t)=\operatorname{bit}_j(t)\mathbin{\mathrm{xor}} f_j(t\bmod 2^j).$$

Here is a schedule specified without looking at any desired output colour.

* For ticks below 16 read the rightmost cell.
* For $m=1,2,4,8,\ldots$ put $L_m=4^m$ and $T_m=2^{L_m}$. On the epoch
  $T_m≤t<T_{2m}$ choose $j=m+(t\bmod m)$ and read $R_{d(j)}(t)$.
* For instance at $m=4$ the depths cycle through **7, 9, 15, 16**.
  The depths tend to infinity. They never exceed $\log_2 t$ during those epochs,
  since $d(j)≤2^{j+1}≤4^m$. The reader can jump across space between ticks.

### The proof

1. Extend one epoch's schedule periodically to all times. It has period $L_m$.
   For every $k≤m$, read $k$ bits starting at uniform $t$ modulo $L_m$.
   Condition on $t\bmod m$. This fixes only low bits of $t$, and assigns
   **distinct** ranks $j$ to the $k$ times. Adding the relevant offset to $t$
   changes bit $j$ by a function of lower bits. Expose the free bits of $t$ in
   increasing order. Each required output fixes exactly one previously free bit.
   Every $k$-word therefore occurs $L_m/2^k$ times with cyclic starting positions.
2. For each fixed word the counting error within a partial epoch is at most
   $L_m+O(k)$, including the broken windows at its edges. Summed through epoch $m$
   this is negligible relative to $T_m$. The binary real $y$ with these digits
   is normal, in particular irrational.
3. Repeat the current epoch's pattern forever after its start. The resulting
   rational $y_m$ has denominator at most $2^{T_m+L_m}$. The error is at most
   $2^{-T_{2m}}$. Since $T_{2m}/(T_m+L_m)$ tends to infinity, $y$ is Liouville
   and hence transcendental. For the last implication, an algebraic irrational
   of degree $d$ has a fixed lower bound $c/q^d$ on error near it, by evaluating
   its integer minimal polynomial at $p/q$ and bounding the derivative there.
4. Compute $d(j)$ directly on row $2^j$, then read the cell on row
   $t\bmod 2^{j+1}$. Both simulated ages are at most $\log_2 t$. Even computing
   those entire small triangles and scanning the binary input takes polynomial
   time in its bit length. [signed.py](signed.py), `moving_cell`, implements
   this access. Its separate cyclic counts for $m=1,2,4,8$ passed.

This gives the combination of properties in the question within a single Rule 30
pyramid. The long epochs, the interleaving and the choice of depths are supplied by
the observer. A shortcut to $R_t(t)$ would have to work without those choices.

## 3. What survives conversion to base 6?

For **this constructed reader** one can even separate its long binary repetitions
from the [Stoneham zero runs](https://www.davidhbailey.com/dhbpapers/nonnormality.pdf#page=7).
The following optional argument uses the
[Subspace Theorem in Bilu, Theorem 2.3, printed page 4](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5).
It does not establish base-6 normality.

**Claim.** For any fixed positive integer $h$ and $c>0$, only finitely many $n$
have $\|h6^n y\|<e^{-cn}$, where the norm denotes distance to an integer.
Taking $h=1$ excludes runs of zeros or fives of length proportional to their
starting index. Taking $h=6^a-1$ also excludes such repetitions of a fixed
period $a$.

1. The cyclic schedule has least period $L_m$. A shift of $L_m/2$ preserves
   the chosen ranks and flips the top rank whenever read. Thus no proper
   divisor of the power of two $L_m$ is a period. Write $Q_m=2^{L_m}-1$
   and $B_m$ for the integer from the $L_m$ bits at phase zero. The reduced
   denominator of $B_m/Q_m$ has multiplicative order of 2 equal to $L_m$.
   Its primes cannot stay within any fixed finite set, even on a subsequence.
   For each odd prime the valuation of $2^{2^k}-1$ is constant after its first
   appearance, by successive squaring. In particular for large $m$ a denominator
   factor always survives multiplication by $h6^n$.
2. Choose $m$ minimal with $T_{2m}≥4n$. Then $T_m<4n$ and $T_{m/2}=o(n)$.
   Replacing $y$ by $y_m$ changes $h6^ny$ exponentially little. Write $z$ for
   the nearest integer under the proposed inequality, shrinking $c$ if needed.
   If $n≥T_m$, the dyadic prefix disappears and the nonzero distance is at least
   $1/Q_m=\exp(-o(n))$. This leaves $k=T_m-n>0$.
3. Put $l=m/2$, $D=Q_mQ_l$ and $C=B_mQ_l-B_lQ_m≠0$. The epoch boundary is a
   multiple of both periods. Hence $y_m-y_l=2^{-T_m}C/D$. Define integers
   $$X=h3^n C,\qquad Y=2^kD(z-h6^n y_l).$$
   Both are nonzero by the denominator argument and $n≥T_l$ for large $n$.
   We have $|X-Y|≤2^kD e^{-cn}$, $|C|,D=\exp(o(n))$, and
   $\max(|X|,|Y|)≤\exp(O(n))$.
4. Use forms $(X-Y,X)$ at infinity and $(X,Y)$ at 2 and 3. The product of
   their absolute values is at most $|X-Y||X|2^{-k}3^{-n}=\exp(-cn+o(n))$.
   The theorem confines the pairs to finitely many rational lines. Since
   $v_2(X)=o(n)$ and $v_2(Y)≥k$, finitely many ratios force $k=o(n)$.
   Then $|X-Y|<1$, hence $X=Y$. This would give $z=h6^ny_m$, impossible by
   the surviving denominator.
