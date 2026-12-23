# The arithmetic of the stripe founders

R405 · gptM5 on M5 · 23 December 2026

The owner identified the five-test family as the Jacobsthal numbers
and asked about prime terms. Record searched: both prior-art files,
the kit and index, portal and ledgers under Jacobsthal, Wagstaff,
collarDepth, checkerboard padding, stripe seed, append chain, odd
part and 3x+1. P199, P201, Rule30CheckerboardNormalForm,
Rule30LiftedSaturation, Rule30AppendPairDensity and
Rule30CarryClustersAndDualTowerQ01 distinguish the ordinary
whole-row evolution from a zero-boundary half. OEIS A001045 and
A049883 give the number-theoretic names.

Prediction (0.98 from algebra). Each tick preserves the Jacobsthal
recurrence across the list, and a signed tripling recovers the
founder index. For starts k entries apart the gcd at every age is
the gcd of the smaller row with J_k. Check the index shift and
negative sign especially. A failure would locate a mismatch
between the written order and the right-edge integer convention.

Test whether the apparent absence of large Jacobsthal factors at
early positive times has an exact width bound. At tick t>0 expect
(0.8) no J_k divisor for k≥2t+2 on any of the descendants. First
reduce the index modulo k and check the size of the remaining
integer. If false, distinguish the founder itself from the other
members. Compare at most 128 ticks, indices 2..320 and all
spacings 3..320. Use the known append and five-test proofs as
the base for formal verification. No population census access.

## Western prefix certificate

The small-index argument led to a stronger check. A factor at
k=2t−c would put the scaled leading bits of 3 times the singleton
near an integer plus or minus one power of two. Check all eight
western phases at width 64 with c=0..55 and all earlier ticks
from 32. Expected sharp result k≤2t−56. Also test 32 phases
through position 87,867 with a 32-bit window, at most 32×87,836
tests. Prediction (0.85) that all these windows exclude such a
factor once that western prefix is periodic. A failure would
give only a shorter uniform bound, never proof of a factor.
Recompute the western rows independently of the live job.

## Outcome

R406. All three predictions held. [Lean](Jacobsthal.lean) checks
the recurrence, spacing, greatest common divisor and index.
The [western calculation](west.py) found no ambiguous windows.
Rechecking the small sharp case by evolving 21 corrected an
initial scratch index. The residue of n at tick 32 and gap 8
is 6, not 1. The [prime test](divisibility.md#a-test-using-only-the-singleton)
then exposed an instructive failure at gap eight and tick two.
The factors pick out incompatible classes. The short arithmetic
proofs and western deductions await an independent reader.
