# How much of the quadratic wait can be removed?

R411 · Review of [M334’s clock calculation](../review/README.md) · PROOF-SKETCH, outside S57

**For every p = 2ᵉ ≥ 2 the optimal cost of the 2p moves between
witnesses in the alternating stretch is exactly ep + 2.** This proves
the pattern M334 computed up to p = 512. The first reset costs at
most p extra. Optimality here refers to the witness dates guaranteed
by alternation alone. Other black cells, a shorter actual clock or
knowledge of a larger settled prefix could give an earlier onset.

## Which dates are available?

Number the sites to be crossed by u = 0,…,2p, with u=0 at wheel k.
The alternating triples extend back to k−2. Each tick complements
the alternating part and loses two sites at its west. Thus the
guaranteed black dates at k+u are a+r with

    0 ≤ r ≤ floor(u/2)+1,     r ≡ u+φ (mod 2),

where φ=0 when k is black at a, and 1 otherwise. The last guaranteed
date follows by applying the alternating triple rule one last time.
This is a statement about an alternating segment by itself, without
assuming the impossible joined row occurs.

At adjacent sites, if the pulled-back black dates are t,t′, we
require t′ > t. The second driver is periodic from t+1. A measured
black at a+r can be pulled back to the earliest date in that phase
at or after t+1 once that onset is available. For accounting, subtract
a and shift all dates together by a multiple of p, starting at φ.
The next date must be strictly larger and congruent modulo p to an
available r. Taking the earliest possible next date is optimal. Every
schedule after a later choice also works after an earlier one. This
also explains why the costs can be computed without knowing a mod p.

## Counting the extra waits

Within stage i, starting at i=1, try the offset

    r = u + φ − (2ⁱ − 2).

It has the right parity. It increases by one until the first u where
it exceeds floor(u/2)+1, namely uᵢ = 2ⁱ⁺¹ − 1 − 2φ.
At uᵢ−1 the previous offset was 2ⁱ−φ. At uᵢ the upper limit is
still 2ⁱ−φ, so no greater offset in this lap works. For i < e,
the first allowed offset in the next lap is 1−φ. It costs
p−2ⁱ+1 ticks, or p−2ⁱ extra, and is precisely the offset given by
the stage i+1 formula at uᵢ. These are all the paid jumps.

At i=e the same change of representation costs one tick. In the
φ=0 case the previous offset p already represents the first date of
the next lap. The next failure index would be 4p−1−2φ > 2p, so no
further delay occurs. The cost after the first witness is therefore

    2p + ∑(p−2ⁱ, i=1,…,e−1) = ep + 2.

For p=8 and φ=0 the two delays occur at u=3 and 7. They add six
and four ticks to sixteen ordinary moves, giving 26. Phase 1 shifts
both delays two places west and has the same cost. The [independent
calculation](stripes.py) agrees for both phases through p=2,048.
Any shorter stretch can use a prefix of the same schedule.

## How to use this in the proof

Budget p+ep+2 for all the resets in the alternating part, including
the first. In the long-stripe branch this delivers both endpoint
pairs by a. In the other branch require the clock to arrive at
z−1,z by the earlier slab time s. All measured alternating witnesses
are at or after a ≥ s, which justifies pulling them back through
the periodic part. If z=k no stripe reset is needed. The remaining
2p ordinary resets cost at most 2p², and the rewind needs 2p+1.
The sufficient wait after T becomes

    2p² + ep + 3p + 3,         p = 2ᵉ ≥ 2,

with the same width test. At p=32 this changes 4,193 ticks to 2,307.
The wait **remains quadratic**. The Lean in packet a still uses the
original wait, and this proof can be read separately.

More generally, if a pair repeating from U forbids the solid interval
from U+B(p) onwards, the same proof uses B(p)+ep+3p+3. With M334’s
definition B(p)=W(p)+1 is sufficient because W is the **last**
possible date. Antipov’s [front_white](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)
already supplies a quadratic B for actual western pairs. A bound
W(p) ≤ Cp log₂ p for **dyadic p ≥ 2 alone** would suffice for the
asymptotic application to S57. Taking n one log-log term below
log₂ a then gives a margin of 28 log₂ a − 28 log₂ log₂ a − O(1)
for m ≥ a/2. The constant would depend on C.

## Checking the solid interval

[Independent enumeration](slab.cpp) reproduces all [twelve maxima
and numbers of maximising driver pairs](checks/slab.txt). Start
at the final all-black interior. At each backwards step try the
four possible easternmost input pairs. Inversion forces the other
bits, including the drivers. Check by forward replay. The first p
steps specify the driver cycle, with its second bit black in the
target phase. Deeper steps must reuse the same driver phases. This
enumerates unrestricted periodic input pairs. Requiring a common
leftmost-black ancestry could shorten their waits.

W(1)=1, so the suggested Cp log₂ p inequality needs p≥2 or a
log₂(2p) in place of log₂ p. A finite ratio W(12)/W(6) can test
a numerical prediction. No value of that ratio would settle the
asymptotic order. In particular neither a linear nor a quadratic
growth law has been excluded by this computation.
