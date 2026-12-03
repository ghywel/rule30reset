# Least common denominator for the singleton's temporal damage

Let $c_t$ be the singleton centre bit and $D_t=c_t\mathbin{\mathrm{xor}}c_{t+1}$. The measured prefixes start at $t=0$, including $D_0=0$. For each prefix the table gives a rational $a/b$ that lies in its real interval and its 2-adic residue class simultaneously. Here $b$ is the **least possible odd denominator**. Two direct bit-set evolutions of the initial rows $\{0,1\}$ and $\{-1,0,1\}$ reproduced $c_t$ and $c_{t+1}$ individually through all 96 comparisons. [Fixed-orbit readout](../DamageReadout.lean) · [Exact reproduction](height.py)

| Prefix length | Numerator $a$ | Least odd denominator $b$ | Smaller even denominator inside the transformed interval |
|---:|---:|---:|---:|
| 16 | 3,266 | 7,279 | none |
| 24 | 263,290 | 586,579 | none |
| 32 | 37,789,334 | 84,187,557 | 82,578,370 |
| 48 | 123,066,804,530 | 274,169,748,407 | none |
| 64 | 880,888,205,615,990 | 1,962,453,635,371,573 | none |
| 96 | 50,855,703,652,569,206,744,346 | 113,296,965,355,013,466,391,555 | none |

## Verifying the minima

Write $S=\sum_{i<n}D_i2^i3^{n-1-i}$, $r=(3^n)^{-1}S\bmod 2^n$ and $K=(S-3^n r)/2^n$, an integer. A reduced $z=a/b$ of odd denominator meets both finite conditions exactly when $u=(z-r)/2^n$ has odd denominator and lies in the closed interval $[K/3^n,(K+1)/3^n]$. The reduced denominator of $z=r+2^nu$ then equals that of $u$. The code additionally checks $0\le 3^na-bS\le2^nb$ and $2^n\mid3^na-bS$ for every listed witness.

The search walks between consecutive Stern–Brocot parents enclosing this interval, skipping repeated turns by integer division. The first mediant inside has minimum denominator among all rationals there. If its denominator is even, its Farey parents have odd denominators. On either side, repeat mediants toward the even fraction until the first one enters the interval. Its denominator is odd and minimal on that side, by the determinant-one parent bound. The smaller of the two available denominators wins.

A separate verifier takes $Q=b-1$. Python's continued-fraction approximation finds a closest fraction of denominator at most $Q$ to the lower endpoint. That fraction or its next Farey neighbor is the first such fraction in or above the interval. For an input $p/q$, its next neighbor $c/d$ has $qc-pd=1$ and the greatest $d\le Q$ in that residue class. For five prefixes the first fraction is already above the upper endpoint. At length 32 the first is the even-denominator fraction reported in the table, and its next Farey neighbor is above the upper endpoint. Hence there is no smaller odd candidate. Direct odd-denominator enumeration also reproduced the 16- and 24-tick minima.

These are finite height certificates. Arbitrarily large minima on this fixed orbit require a further argument. The previous arithmetic notes use Mahler's two evaluations for parity words, and S19/S27 use Farey endpoints for rotation words. This calculation instead intersects the two evaluations on the singleton's temporal damage prefix. [Earlier arithmetic work](../../borrowed/arithmetic-transfer.md)
