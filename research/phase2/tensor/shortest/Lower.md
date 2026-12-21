# Why every fixed black prefix must eventually fail

**PROVED in Lean.** Write K for any sufficient black prefix at radius j. With natural
subtraction and the kit’s right-edge exponent B,

    K + 2 floor((j−1)/2) < 2^B(K+7).

In particular, each fixed K fails at **every** radius j ≥ 2^B(K+7) + 2. Both statements
are in [Lower.lean](Lower.lean), as `period_barrier` and `unbounded`. This rules out
even a very long plateau continuing forever. It does not establish a linear growth rate.

**What makes the lower bound work.** Make one initial row with a checkerboard all the
way to the left, a small defect in the middle, and all white to the right. One theorem
says exactly how far its defect must have travelled if it comes back. A second gives a
time when everything near its moving right edge must come back. If a short black prefix
were sufficient at a great enough radius, the checkerboard and the returning edge would
meet, forcing two incompatible speeds for the same defect.

## Proof

1. Use the fixed checkerboard with black on odd sites left of site 0. From site 0
   rightwards take `10001111` followed by zeros. Its first ten differences from the
   checkerboard are `1101101001`, the lock with free bit zero in
   [Rule30CheckerboardLock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean#L309-L321).
   Site −1 stays black because the checkerboard to its left keeps it black whatever
   its eastern neighbour does. The checkerboard on all negative sites persists.

2. At tick t read from site t+7 leftwards, indexing from zero. The update in this
   moving frame is bit i XOR the OR of the two preceding bits, with missing bits
   white. This is the OR case of [Rule30GateClocks.prefixExp_le_B](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30GateClocks.lean#L473-L479).
   At t = 2^B(K+7) the first K+7 bits return, so the entire row from site t−K+1
   rightwards equals the initial row shifted t sites east. The time t is even and
   at least K+7, since B(n) ≥ ⌈n/2⌉ and 2^a ≥ 2a for natural a.

3. Suppose t ≤ K + 2 floor((j−1)/2). Put r = floor((t−K)/2). Then r ≥ 1 and
   2r < j. The [necessary deadline](Deadline.lean) at 2r gives r+1 pairs by tick
   K+2r, which also hold at tick t by `wall_later`. Apply this at the black site
   −1. The checkerboard now extends through site 2r+1. Since 2r+1 ≥ t−K,
   it meets the returning segment. Also K ≥ 8, so the part supplied by the
   checkerboard lies within the shifted row’s initial negative half.

4. The entire row at t is therefore the initial row shifted t places to the right.
   Since t is even, the lock now sits at t. By [Rule30CheckerboardLock.front_exact](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean#L435-L446)
   a lock at t after t ticks forces a checkerboard mismatch initially at site
   t−4t = −3t. The initial checkerboard there is exact. Contradiction.

## Size of the bound

The following asymptotic interpretation is by hand. For j ≥ 1 sufficiency gives
K ≥ 8, so the left hand side is at least j. By
[Rule30RecordCharge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30RecordCharge.lean#L21-L29),
B(n) = ⌈n/2⌉ + Q(⌊n/2⌋), where Q(d) is the least q with d < T(q),
T(0) = 1 and T(q+1) = T(q) + 2^(T(q)+q). It follows that

    K > 2 log₂ j − 8 − 2 Q(⌊(K+7)/2⌋).

Taking K to be [the least prefix](Shortest.lean) and using S50’s linear upper bound,
the tower growth of T yields K ≥ 2 log₂ j − O(log* j), where log* counts repeated
base-two logarithms until the value is at most one. The large gap to the observed
growth remains. The argument concerns unrestricted initial rows in the forcing
problem and makes no claim about typical rows or the single seed.

## One fixed row defeats every fixed time allowance

**Proved in Lean.** For every fixed d ≥ 0, all sufficiently large k have a
checkerboard mismatch somewhere before site 2k at tick 2k+d, on the **same**
initial row from step 1. This is `eventually_unclear`. Since a universal wall of
k pairs would include this row, `excess_unbounded` gives

    for every d, eventually H(k) > 2k + d.

This holds for the individual build times, even before taking the running
maximum used for the shortest prefix.

Suppose a tick 2k+d succeeds. Its left side is then determined through site
2k−1 and its far right is white beyond 2k+d+7. Only the d+8 sites between
them remain. In the moving frame those digits repeat with period P = 2^B(d+8).
Two successful ticks in the same residue modulo P would therefore agree on
their whole rows after shifting the earlier row east by the time difference u.
The checkerboards align because u is even.

This equality can be taken back one tick. Start in the white right tail and
work west. The child bit and the two known eastern parents determine the western
parent by XOR. Repeating the argument to time zero gives the initial row
translated by u at tick u, contradicting step 4. Hence each time residue can
succeed at most once (`clear_residue`). All candidate times have the same
parity, so at most P/2 values of k can succeed. This finite count bounds the
number of exceptions and leaves their last location unspecified.
