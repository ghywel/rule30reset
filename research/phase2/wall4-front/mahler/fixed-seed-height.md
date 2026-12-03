# One Mahler denominator for the actual prize signal

Let $b_t$ be the centre damage between the fixed finite rows $\{0,1\}$ and $\{-1,0,1\}$. This is the singleton's change of colour between $t$ and $t+1$. **Problem 1 is equivalent to the minimum odd denominator consistent with the first $n$ observations tending to infinity.** The denominator is defined below by integer operations alone. A certificate eliminates candidates even if the centre changes very infrequently.

## Why the same rational matters

Read one series in two fields,

$$
z_{\mathbb R}=\sum_{i\ge0}\frac{b_i2^i}{3^{i+1}},\qquad
z_2=\sum_{i\ge0}\frac{b_i2^i}{3^{i+1}}\quad\text{in }\mathbb Z_2.
$$

The real sum converges to a number in $[0,1]$. In the second sum the $i$-th term vanishes modulo $2^i$. With the sign convention of [the Mahler note](bridge.md), its 2-adic coordinate is $g=-z_2$. The following applies to **every binary word**. The two sums represent one and the same ordinary rational if and only if the word is eventually periodic.

A periodic tail gives the same geometric-series rational in both fields. For the converse let the common rational be $a/d$ in lowest terms. Its denominator is odd. At every time the common rational suffix has numerator $m_t$ over that same denominator, with

$$
0\le m_t\le d,\qquad 3m_t=2m_{t+1}+d\,b_t.
$$

Indeed the 2-adic reading gives $b_t=m_t\bmod2$ and hence an integer next numerator. The real suffix gives the bounds. The numerator therefore evolves deterministically on $d+1$ states. A repeat forces the entire subsequent digit word to repeat. Conversely, for preperiod $T$ and period $P$, $3^T(3^P-2^P)$ is an explicit admissible denominator. Bounded numerators on one odd grid and their application to this fixed physical pair are both formalized. [Integer theorem](BoundedOrbit.lean) · [Prize equivalence](PrizeHeight.lean)

## A finite exclusion test

Given the first $n$ damaged ticks, compute

$$
S_n=\sum_{i<n}b_i\,2^i3^{n-1-i}.
$$

A prefix candidate is a reduced fraction $a/d$ in $[0,1]$ with odd $d>0$ satisfying

$$
0\le 3^n a-dS_n\le 2^n d,\qquad 2^n\mid(3^n a-dS_n).
$$

The inequalities give the real interval left after retaining an arbitrary real tail in $[0,1]$. The congruence fixes the first $n$ 2-adic digits. A finite candidate can fail on a later tick. These candidate sets are nested. The real interval for the next digit sits inside the current one, and its congruence reduces to the previous congruence. Each set contains $S_n/3^n$ in reduced form. Let $H_n$ be its least denominator. Then $H_n$ is nondecreasing. Bounded height leaves only finitely many rationals to choose from, and nesting leaves one that survives every prefix. The shrinking real intervals and increasing powers of two then identify the same rational in both fields. By the previous argument,

$$
\text{Problem 1}\quad\Longleftrightarrow\quad H_n\longrightarrow\infty .
$$

There is an extra restriction on **changes** of height. For distinct surviving reduced fractions with denominators $d,e$, their cross-multiplied numerator difference is a nonzero multiple of $2^n$. The real interval has length $(2/3)^n$. Hence $2^n/(de)\le(2/3)^n$, or **$de\ge3^n$**. At a strict increase both the old and new minimizers satisfy the old prefix. Consequently $H_nH_{n+1}\ge3^n$ at every such step. Infinitely many increases are equivalent to $\limsup H_n^{1/n}\ge\sqrt3$. The heights can stay constant between increases.

For the actual seed $H_{16}=7,279$ and $H_{96}=113,296,965,355,013,466,391,555$. The surviving numerator at 96 ticks is $50,855,703,652,569,206,744,346$. Two different Rule 30 evolutions were checked against the temporal difference. The minimality checks use exact integer arithmetic and Farey neighbours. A large finite height excludes every smaller shared rational. Even a prefix with enormous height can be followed by an eventually periodic tail. [Six exact certificates](height-results.md) · [Reproduction](height.py)

## Which denominators can survive forever?

Suppose $a/d$ is an actual common rational in lowest terms. The next signed numerator on denominator $d$ is $(3a-d b_0)/2$. Its gcd with $d$ is exactly $\gcd(3,d)$, since $d$ is odd and coprime to $a$. Write $d=3^v q$, with $q$ coprime to six. The reduced denominator loses one factor of three per tick until it reaches $q$. When $q>1$, the reduced numerator thereafter is always in $1,\ldots,q-1$ and advances by multiplication by $3/2$ modulo $q$. A return occurs exactly at multiples of the multiplicative order of $3/2$ modulo $q$. Equal infinite digit tails give equal real suffix values, so this is the **least** period of the digit tail. The preperiod is exactly $v$, since none of the earlier, different reduced denominators can recur. When $q=1$, the last tail value is zero or one, and its digits are constant.

There is an exact finite test at $q$. Take the whole orbit of the numerator under multiplication by $3/2\bmod q$, using representatives $1,\ldots,q-1$. It gives a bounded rational tail precisely when it avoids **odd numerators below $q/3$** and **even numerators above $2q/3$**. At an odd numerator the next numerator is $(3a-q)/2$. At an even one it is $3a/2$. These are exactly the two ways to leave $[0,q]$.

This excludes a whole arithmetic family already. **No reduced denominator $3^v7^k$, $k\ge1$, can survive forever**, for any digit word. At denominator $q=7^k$ the multiplier visits every unit, including numerator 1. Its odd digit would force the next numerator to be $(3-q)/2<0$. To see the orbit assertion, $3/2\equiv5\pmod7$ has order six, and $3^6-2^6=665$ has exactly one factor of seven. Raising a 7-adic unit of the form $1+7^r u$, $7\nmid u$, to the seventh power increases the valuation of its difference from one from $r$ to $r+1$, by the binomial expansion. The order modulo $7^k$ is therefore $6\cdot7^{k-1}$, the number of units. This deduction can prune infinite candidates. A finite prefix can still admit a denominator in this family.

## What would advance this route?

To rule out a **specified** candidate, run its deterministic finite numerator recurrence against the physical damage. At a black damage tick, persistence is decided by the left damage bit and one bit immediately east in the white-centred copy. A proof that this gate eventually contradicts the prescribed numerator digits for every denominator would settle Problem 1. Growing $n$ in the height calculation alone provides a finite lower bound. A first narrower target is an infinite family of numerator cycles for which the eastern input forces a mismatch whatever the starting age. Any claim restricted to the actual bounded window must also control its transient.

The kit already gives real binary irrationality, binary 2-adic complexity, and the temporal XOR-derivative equivalence. Rational-base digit systems, bounded carries and simultaneous local embeddings have an established literature. The statement here concerns one damage experiment, a shared rational in the real and 2-adic $2/3$ series, and the gap between successive candidates. The classical positive Z-number problem instead requires a positive integer coordinate and a strict half-interval condition on every real suffix. A solution transfer between the two open problems would have to connect these restrictions. [Kit 2-adic equivalences](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a3cb8ca/equivalents/Rule30Equivalents/TwoAdic.lean) · [Frougny and Klouda](https://doi.org/10.1051/ita/2011114) · [Rossi and Thuswaldner](https://doi.org/10.1080/00029890.2022.2061281)
