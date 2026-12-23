# Which Jacobsthal factors can recur?

R406 · [The founders](README.md) · [Checked recurrence and gcd](Jacobsthal.lean) · [Seed tests](check.py) · [Western certificate](west.py)

Write Jₙ=(2ⁿ−(−1)ⁿ)/3, Yₙ(t)=Fᵗ(Jₙ) for n≥2, and x=Y₂(t) for the singleton row as an ordinary binary integer. The questions below are about divisibility of entire row integers. The index n varies across founders. It is not a time coordinate.

## The prime role is in the spacing

By the [spacing identity](README.md), at the same tick,

    gcd(Yₙ, Yₙ₊ₖ) = gcd(Yₙ,Jₖ).

Thus at gaps one and two every pair is coprime. At any gap k≥3 for which Jₖ is prime, the only possible common divisors are 1 and Jₖ. In contrast, at gap six the first children of J₄ and J₁₀ are 27 and 1,707. Their gcd is 3, a proper factor of J₆=21.

At a fixed tick, if any indices satisfy Jₖ ∣ Yₙ they form **one complete residue class modulo k** among n≥2. Adding k preserves divisibility by the spacing identity, in both directions since Jₖ is odd. Two different classes would force Jₖ to divide Jᵣ for some 0<r<k, impossible since 0<Jᵣ<Jₖ. The one-class statement applies to composite Jₖ too. Primality means that it also captures every nontrivial common factor at gap k.

| Gap k | Prime Jₖ | First positive tick with a multiple anywhere | All qualifying n on that tick | A pair of founder indices |
|---:|---:|---:|---|---|
| 3 | 3 | 1 | 1 mod 3 | 4, 7 |
| 4 | 5 | 2 | 2 mod 4 | 2, 6 |
| 5 | 11 | 3 | 1 mod 5 | 6, 11 |
| 7 | 43 | 11 | 2 mod 7 | 2, 9 |
| 11 | 683 | 92 | 2 mod 11 | 2, 13 |

These are **COMPUTED** by direct evolution of a whole period of indices at each tick. For example, from founders 1 and 171 the tick-11 integers are 7,287,855 and 932,845,397. Their gcd is 43. The table concerns a return **somewhere in the family**, not necessarily on the row descended from the named prime.

## A ruler for the whole family

Put e=(−1)^t and a=(x−e)/4. The singleton ends in 001 or 111 on even or odd ticks respectively, so a is an even nonnegative integer and is positive for t>0. Using the spacing formula from index 2 and Jₙ−Jₙ₋₂=2ⁿ⁻² gives

    Yₙ(t) = 2ⁿ a + e Jₙ.
    gcd(Yₙ(t), Jₙ) = gcd(a,Jₙ).

A prime founder divides its own later row precisely when it divides a. At tick one a=2, so **every** founder is coprime to its own first child.

**Three is exceptional.** Since (−2)ⁿ=(1−3)ⁿ≡1−3n modulo 9 we have Jₙ≡(−1)ⁿ⁺¹n modulo 3. Thus 3 divides Yₙ if and only if

    n ≡ e a ≡ e x − 1   (mod 3).

At every tick exactly one of any three consecutive founder indices gives a multiple of three. That promise fails for every larger Jacobsthal number already at tick one.

## A test using only the singleton

There is a stronger reason to care about primes. Set

    b = (1 + 3e x)/4 = 1 + 3e a.

For every prime p=Jₖ, one test on x decides whether **anywhere in the infinite family** there is a pair k places apart sharing p at tick t.

    Such a pair exists   iff   bᵏ ≡ 1   (mod p).

To see it, rewrite the formula for Yₙ in base −2.

    1 + 3e (−1)ⁿ Yₙ = (−2)ⁿ b.

Suppose p>3. Then p divides Yₙ exactly when (−2)ⁿ b≡1 modulo p. The k powers of −2 from exponent 0 through k−1 are distinct modulo p. A repetition at distance d<k would make p divide J_d, which is smaller and positive. Also (−2)ᵏ≡1. These k powers account for **all** the roots of zᵏ−1 in the field modulo p, since a degree k polynomial over a field has at most k roots. Thus the test suffices. If b≡(−2)ʳ, the indices are precisely n≡−r mod k. At p=5 this includes all nonzero residues for b. For p=3, b≡1 always and the previous paragraph supplies the class without cancelling 3.

More generally, take any prime p>3 and the *least* positive d with (−2)ᵈ≡1 modulo p. The same proof gives a class modulo d if bᵈ≡1, and no multiples otherwise. A pair can share p precisely when the class exists and d divides the gap. If p=Jₖ then d=k.

**Why primality makes a difference.** At tick two x=25 and b=19. With k=8 the composite J₈=85 passes 19⁸≡1 modulo 85, yet no founder gives a multiple of 85. The factor 5 occurs at n≡2 mod 4, while 17 occurs at n≡3 mod 8. Each picks out a different part of the same family. Indeed Y₂=25, Y₃=51. The two classes cannot meet. Compare gap seven at tick 11, when b≡11≡(−2)⁵ modulo 43. The whole prime occurs at n≡2 mod 7.

This is a test **across founders at a given time**. Computing the input x remains a separate problem. The field argument is a proof on paper. [check.py](check.py) also compares the test with direct evolution at all ten prime gaps through 31 for ticks 0…128.

## When large factors are impossible

Here and below k≥3. Choose 0≤r<k with n+r a multiple of k. By the geometric sum Jₖ divides Jₙ₊ᵣ. Since 2ⁿ⁺ʳ≡(−1)ⁿ⁺ʳ modulo Jₖ, multiplying Yₙ by 2ʳ and using Jₙ₊ᵣ=2ʳJₙ+(−1)ⁿJᵣ proves

    Jₖ ∣ Yₙ   iff   a ≡ e (−1)ʳ Jᵣ   (mod Jₖ).                    (1)

This avoids dividing by three in a congruence. The early exclusion is **PROOF-SKETCH**. For every n the possible indices k have the following bounds, conditional only on Jₖ dividing Yₙ(t).

| t | Necessary bound |
|---|---|
| 1, 2, 3 | k≤3, 4, 5 respectively |
| t≥4 | k≤2t−2 |
| t≥32 | k≤2t−56 |
| t≥131,072 | k≤2t−87,836 |

The last two are deductions from finite western-prefix certificates. They bound the **index of a factor**, with no upper bound on the initial founder n. For prime Jₖ these bounds also rule out any shared factor between descendants k places apart. The bounds leave the return question open at smaller k.

### Short proof using five western bits

For 0<a<Jₖ, parity in (1) forces a=Jₖ−Jᵣ with r>0 and r+t odd. Thus a≥Jₖ−Jₖ₋₁=2Jₖ₋₂. At t=1 and 2 the values of a are 2 and 6. At k=4 and 5 respectively equality would require r=k−1 with the wrong sign. Larger k are excluded by size.

For t≥3 let M=4ᵗ. The five leading binary digits of x alternate between 11011 at odd t and 11001 at even t. Check tick 3 and the autonomous update on these five positions. In particular 3M/8 ≤ a ≤ 7M/16. For k≥2t+2 the minimum difference 2Jₖ₋₂ exceeds a. For k=2t+1 the value a lies strictly between the two smallest positive differences (M+2)/3 and M/2.

For k=2t we have Jₖ<a<2Jₖ, so a−Jₖ is odd and (1) requires a=Jₖ+Jᵣ with r≡t mod 2. The three relevant sums at r=k−3,k−2,k−1 are 3M/8, (5M−8)/12 and M/2. At odd t the lower bound 3M/8 is strict, and the only possible r is even. At even t the prefix gives a<13M/32<(5M−8)/12. The only possible r is odd. Both signs fail.

For k=2t−1 and t≥4, 2Jₖ<a<3Jₖ, hence parity requires a=3Jₖ−Jᵣ. Already 3Jₖ−Jₖ₋₂=11M/24+2/3 is too large. This leaves r=k−1 even, requiring t odd. But for t≥5 odd, a≥27M/64>5M/12+4/3=3Jₖ−Jₖ₋₁.

### Western wheels exclude a wider range

Set q=3a+e=(3x+e)/4. Equation (1) is equivalent over the integers to

    q = D(2ᵏ−(−1)ᵏ) + e(−2)ʳ

for some integer D. Take k=2t−c with 0≤c≤L and write x=P·2^(2t+1−L)+u, where P is the first L western bits and 0≤u<2^(2t+1−L). Put j=L+1−c. Multiplying the displayed equation by 2^(L+1−2t) gives

    3P = D·2ʲ ± 2^(j+r−k) + error,
    |error| < 3 + (|D|+1/4)·2^(L+1−2t).

Indeed the discarded tail contributes less than 3. From 0<q<2·4ᵗ and r<k we have |D|≤2^(c+2) for k≥3. Both tests below have 2t≥L+c+5, so the error is strictly below 4. Thus the low j bits of 3P must lie very near zero or a signed power of two on a circle of size 2ʲ. The power can be fractional, in which case it is at most 1/2.

* For L=64, the prefix returns after eight ticks from tick 91. For c=0…55, j=10…65. The minimum circular distance to zero or any signed integer power of two is **6** over all eight phases and all 56 choices. The earlier ticks 32…90 are checked by (1) directly. The bound is sharp at tick 32, where J₈=85 divides the row from J₆=21 (index class 6 mod 8).
* For L=87,868, the prefix through the first period-32 position returns after 32 ticks from tick 131,072. For c=0…87,835 we have j≥34. Read the highest 32 of the low j bits of 3P. Scaling by 2^(32−j) reduces the error below one. Rounding down and allowing fractional powers makes a distance of at most two from zero or a signed power necessary in that 32-bit circle. **None of the 2,810,752 windows qualify.**

The prefix returns are exact equality checks of autonomous states. [west.py](west.py) generates both strips from the singleton and checks all the inequalities used in the finite searches. [Verified outputs](verified.txt). No probability assumption and no use of the live population archive.
