# An unavoidable new prime order at every scale

We take prime factors of the denominator of a **repeated reading**. No primality of a tick number or whole row is implied. These are hand arguments. [Scale.lean](Scale.lean) also verifies the mixed-block guarantee and parity deadline.

Take the ordinary single seed. Write C,W,E for the centre and its immediate western and eastern neighbours. Set Y=C OR E and C⁺(a)=C(a+1). Rule 30 says

    C⁺ = W XOR Y.

For a stream X take M=2^n readings, n ≥ 1, at dates a,a+h,…,a+(M−1)h, with any positive stride h. Write P_X(a) for their parity (XOR). The parities of C⁺, W and Y therefore have only four possible outcomes.

| C⁺ | W | Y | Outcome |
|---:|---:|---:|---|
| 0 | 0 | 0 | No odd count |
| 1 | 1 | 0 | Centre and west |
| 1 | 0 | 1 | Centre and effective east |
| 0 | 1 | 1 | West and effective east |

These are aggregate parities. Even counts can conceal actual discrepancies. A 1 in C⁺ implies some discrepancy between next centre readings separated by Mh/2, since equal halves give even parity. It does not require equal joint histories before those two dates.

## The arithmetic of an odd count

Take a binary word of length M as an integer B, oldest bit first. Reading it on repeat gives the rational B/(2^M−1). If the word has an odd count of ones, its two halves are unequal. Write B=A·2^(M/2)+D. Then B is congruent to D−A modulo F=2^(M/2)+1. The difference is nonzero and strictly smaller than F in absolute value. Thus

    F / gcd(B,F) > 1

divides the reduced denominator. Each of its prime divisors q has 2^(M/2) = −1 modulo q, hence the multiplicative order of 2 modulo q is exactly M. In particular q ≡ 1 modulo M, and q could not divide the denominator of **any** word of length 2^j with j<n. Nothing assumes the Fermat number F itself is prime. The two odd streams need not carry the same q in general.

This is the same order mechanism as the [moving reader](../../representation/observers.md) in the representation block. There the inputs came from right-edge clocks using Rule30ConeCube.fresh_digit. Here they come from three fixed neighbouring column readings, including the masked eastern input.

## An unconditional deadline on the seed

Put H=Mh. For any cutoff S ≥ 0, some start in

    S ≤ a ≤ 2S+H+h+1

has exactly two odd counts. Therefore at least two streams carry a prime of the new order on the **same** sample. The conclusion applies after every cutoff, for every n and h.

**Proof.** Removing the first reading from a sample and adding the next gives

    P_X(a) XOR P_X(a+h) = X(a) XOR X(a+H).

If every parity vanished throughout the displayed range, C⁺ and Y would each repeat at lag H for a=S,…,2S+H+1. Put t=S+1 and u=t+H. Then C agrees from these two starts through offset u, and Y agrees through offset u−1. This contradicts [Rule30MaskedJen.window_jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean), since their western triangles would identify the black left edge of row u with a white cell of row t. Some parity is 1 and the XOR law makes exactly two 1. This is where the stipulated seed enters.

## One finite test per scale, no nominated period

Set h_n to the largest prefix least common multiple lcm(1,…,j) no larger than n. This starts 1,2,2,2,2,6,… . The stride grows slowly, h_n ≤ n, h_n divides h_(n+1) and every fixed positive integer divides every sufficiently late stride. Let H_n=2^n h_n and use the following finite set of starts at scale n.

    n ≤ a ≤ n+H_(n+1)+h_n.

It contains the deadline above with S=n because H_(n+1) ≥ 2H_n and H_n ≥ n+1. The last centre reading needed is at tick n+1+H_n+H_(n+1), at most n+1+(3n+2)2^n.

**Exact criterion.** Problem 1 holds if and only if infinitely many scales contain an odd C⁺ count in that finite test. Equivalently, infinitely many scales contain a C⁺ sample whose reduced denominator carries a prime of order 2^n. The two tests can differ at an individual scale.

* With an eventual centre period p from T, all samples of C⁺ are constant for large n because p divides h_n and n ≥ T. Their parities vanish and their reduced denominators are 1.
* If every sufficiently late scale lacks odd C⁺ counts, subtract successive windows as above. The centre has period H_n on the closed interval

      I_n = [n+1, n+1+H_n+H_(n+1)].

  Successive intervals overlap in H_n+H_(n+1) positions. Since H_n divides H_(n+1), the first periodic pattern propagates through the next interval. Indeed the overlap contains a full H_(n+1) block. Its repetition continues the H_n-periodic pattern. Induct on n to obtain one periodic tail. This proves the converse. Failure to carry a prime of the specified order also forces even parity, so the prime version follows.

Any divisibility chain of positive strides eventually divisible by every p works in this argument, including n! or lcm(1,…,n). The capped choice makes the observation horizon much shorter. The cap n can be replaced by any nondecreasing unbounded integer function ≥1, however slow. In [Rule30LeftUnbounded](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LeftUnbounded.lean) the similar name lcmAll denotes the product 1·2⋯n, which suffices for a common multiple.

## Precisely where a clock can hide

Under a centre clock and for every sufficiently large n, all the mandatory nonzero outcomes are W and Y together. On each such sample C must be white at every date, since an all-black phase forces Y constant. C⁺ is constant too. Hence W and E coincide word for word or are complements. **Their entire reduced denominators agree.** Each carries the same new-order prime. Even this strong prime synchronization would be compatible with a periodic centre.

This identifies a concrete additional obstruction. A sample with an odd western count at a black starting centre, or a sample starting white with W and E reduced denominators unequal, rules out any clock already covering that sample whose period divides its stride. Either discrepancy at infinitely many scales would prove Problem 1. The unconditional theorem forces the new order, but does not force it into the centre.

Prime **lags** by themselves are unsuitable. An alternating word differs at all odd prime lags while remaining periodic. With an unfiltered stride of 1, the repeating word 001 has odd samples for every dyadic size by the same sliding identity, since 3 divides no power of two. This is why the common multiples are needed. The short-period criterion [Rule30WesternPhaseReturns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30WesternPhaseReturns.lean) concerns the gcd of western return lags under primitive periods 2 through 8. It does not supply a prime-valued event on the centre.

## Reproduction

Run `python3 -B primes.py` with assertions enabled and compare [primes.txt](primes.txt). The code uses packed ordinary rows, independently tests the sliding identity on 90 windows and checks the period-three control. It reports the four outcome counts and the earliest start for each nonzero outcome. Through n=6 it prints an actual trial-divided prime for each odd stream at the earliest nonzero outcome. At larger sizes it verifies the nontrivial factor above without factoring it. At n=5 the earliest forced pair is W,Y and both denominators carry 65537. The centre already carries that order at another start at the same scale. At n=6 the first centre pair carries 641. No asymptotic inference is based on these counts.

## A literal chain of primes on the centre, and why it is too easy

There is also a direct answer for **consecutive** centre readings. At a prime date p≥5, take exactly p centre bits from date p through 2p−1. Repeat that binary block as a rational number in [0,1]. Its reduced denominator is greater than one, and **every prime factor q of that denominator has multiplicative order of 2 exactly p**. In particular q≥2p+1. Replacing p by any such q gives a strictly increasing chain that never runs out.

Indeed, [Rule30CenterRuns.exists_black'](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean) guarantees black in that interval. If p≥7 and all p bits were black, [Rule30BlackRunErosion.black_run_le_erosion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30BlackRunErosion.lean) would give p+2⌊(p−1)/5⌋ ≤ p, impossible. At p=5 the block is 10011. Thus its integer B satisfies 0<B<2^p−1. Any prime q of the reduced denominator divides 2^p−1, so ord_q(2) divides p and cannot be 1. Because p is prime, the order is p. Therefore p divides q−1 and 2p divides q−1 since q,p are odd. Distinct input primes have disjoint output prime sets. The exceptional p=3 gives 111.

The first steps from 5 are 5 → 31 → 2147483647. The denominator comes from the prescribed finite block repeated by the reader. There is no assertion that the block repeats in the seed, or that an entire row is a prime. An alternating stream also gives the same endless prime mechanism, since all these blocks are mixed. This is why the dyadic-order test above uses strides eventually divisible by every clock.

## What is actually specific to the bits?

The starting prime by itself restricts which factors are available. The centre decides which survive reduction. Examples with the oldest bit first are

| p | Centre word | Repeated rational | Cancelled factor |
|---:|---|---|---:|
| 11 | 00101100100 | 356/2047 = 4/23 | 89 |
| 23 | 11010111001110101011000 | 7052632/8388607 = 150056/178481 | 47 |

Thus another chain starts 11 → 23 → 178481. Both surviving denominators are prime, checked by trial division in the script.

**A clock eventually forbids all such cancellations.** Suppose the centre has period P from T. Let p>P be prime and take any nonconstant p-bit block B starting at or after T. Rotate it left by P positions to obtain B′. The first p−P bits still agree, so |B′−B|<2^P. The difference is nonzero since a rotation through P visits every position modulo p and the block is nonconstant. As B′ is congruent to 2^P B modulo 2^p−1, the cancellation gcd(B,2^p−1) divides this nonzero difference. But every prime factor of 2^p−1 for odd p is at least 2p+1. For 2p+1≥2^P the cancellation gcd must therefore be 1.

A related test avoids the requirement that infinitely many prime exponents give composite Mersenne numbers. Take p² consecutive bits starting at p for an odd prime p, and check whether the corresponding integer B is a multiple of 2^p−1. The modulus always divides 2^(p²)−1. The same rotation proof works whenever p>P and 2p+1≥2^P, since P and p² are coprime and the block is mixed already in its first p bits. Thus an eventual period would forbid even a nontrivial common divisor with this smaller modulus for all sufficiently large p. No unbounded supply of either kind of cancellation has been shown. A chain of new primes and a chain of genuine cancellations pose different questions.

## Independent scales even under cancellation

Write T for the forward shift and Q_n(T) for 1+T^(h_n)+…+T^((2^n−1)h_n), with addition modulo two. The pair streams (Q_n W, Q_n Y) are linearly independent over the two-element field even modulo eventually periodic streams. Any nonempty finite sum of these polynomials has a unique highest degree, hence is nonzero. If both outputs of that sum were eventually periodic, multiply by 1+T^p for a common period p. The result is a nonzero recurrence for W and Y on a tail. Each recurrence fixes the next bit given finitely many previous bits, forcing eventual periodicity. This would also make C periodic by the local rule, contradicting Jen's theorem for adjacent columns. Under the hypothesized centre clock every sufficiently high pair stream could still be of the form (U,U). Independence of the pairs alone would not prevent that.
