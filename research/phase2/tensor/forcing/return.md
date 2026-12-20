# Make a return certain, then ask where it lands

Use the single seed and read the oldest bit first. At a prime p ≥ 5 begin
at tick p. Cut the centre into consecutive blocks of p bits. Add their
integer values modulo M = 2^p−1, starting the running sum at zero. One
can also reduce modulo any divisor q>1 of M, for instance a new prime
from the [prime chain](primes.md).

**A return is guaranteed.** Among the first q+1 sums, including the empty
one, two coincide. Take the first repeat at index j and its earlier index
i. The intervening (j−i)p bits give an integer divisible by q, because
2^p = 1 modulo q. This avoids asking a particular long word to come back,
or asking for a rare divisibility event at a prescribed length. The
guaranteed horizon can be enormous.

## A clock predicts the very first collision

Suppose a tail of least period P starts by tick p, with P < p. For the
full modulus M the answer must be

    i = 0,     j = P,     the jp bits are p copies of the same j-bit word.

Over P blocks, the starting phases advance by p modulo P and exhaust
all phases. Down each column of the block array the P bits have the same
sum. Adding the rows thus gives that common sum times M.

Conversely suppose indices i and i+k coincide. The intervening kp-bit
integer B is divisible by M. Rotate its fixed-width word left by P
places. The new B′ is congruent to 2^P B modulo M and hence divisible by
M too. The first kp−P positions agree by periodicity. Therefore

    |B′−B| < 2^P < M.

So B′=B. The block agrees with the P-cycle across the seam as well.
In detail, for r=0,…,P−1 compare position r with kp−P+r. Their equality
makes the underlying cycle invariant by shift kp. Minimality forces
P to divide kp, hence P divides k. This proves the prediction. For
a divisor q the argument works unchanged when q ≥ 2^P. Every prime
factor of M is at least 2p+1, so this eventually holds for every fixed P.

At p=11 the seed block leaves prime 23 in the reduced denominator. The
running sums modulo 23 first repeat at i=1, j=14. The sums modulo 2047
first repeat at i=36, j=54. Even one collision away from zero contradicts
the corresponding short clock hypothesis when it is the first collision.

## One finite test at each prime, with a fixed pass condition

Use M, or choose one divisor q>1 at each p. Stop after floor(p/3)
blocks. Pass precisely if a first collision occurred, it returned to
zero and the jp bits are p copies of a j-bit word. All other outcomes
fail. The budget is quadratic in p even if the guaranteed collision lies
much farther out.

**The single-seed centre is eventually periodic exactly when all sufficiently
large primes pass.** One direction was just proved. For the other, the
[mixed block lemma](Scale.lean) rules out j=1. A pass supplies an ordinary
period j ≤ p/3 throughout at least [p,3p). The next prime r is less than
2p by [Bertrand’s postulate](https://mathworld.wolfram.com/BertrandsPostulate.html).
Its passing interval overlaps the first in more than p positions. The two
periods j and k sum to at most p.

To see why they glue, extend each periodic pattern to all integer positions.
In the overlap, k consecutive comparisons at distance j agree. By k-periodicity
of the second pattern, it has period j everywhere. A full common j-block
then makes the two extensions identical. Thus all the intervals eventually
give a single tail. This step uses the whole list of primes. A sparse
successor chain by itself can leave gaps.

The same proof works if we stop the word check after the first 2p symbols.
Checking the whole returned word makes the test easier to describe.
For a fixed p the divisibility test may only eliminate clocks satisfying
the modulus bound. With M, failure excludes every P ≤ floor(p/3) already
running at p.

## Controls and limitation

[return.py](return.py) checks 3,432 primitive clock and prime-length
combinations and prints the [seed results](return.txt). With the full
modulus there was no collision within the short budget at any of 270
prime lengths from 5 through 1747. A greater-than sign means the recorded
data ended without that collision. The short-budget test does not depend
on finding the full first repeat.

This gives a fixed observable and guarantees a collision if allowed to
run long enough. It does not force infinitely many failures. There is a
particularly direct reason for caution. For the full modulus and this
budget, passing is equivalent to having the indicated short exact power
beginning at p. If such a power occurs with length j per copy, take the
least cyclic period of that word. The first-collision proof fits entirely
inside the observed power and gives a pass. The arithmetic usefully predicts
the location and the type of the return. It does not make sustained powers
easier to exclude without a separate dynamical estimate.
