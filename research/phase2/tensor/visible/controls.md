# Two aperiodic centres, opposite parity outcomes

These are ordinary full-line Rule 30 orbits. All three controls below have a
black centre at birth and an empty strict east. The **initial west is free**
and may be infinite. This is the missing single-seed condition. The examples
separate logical implications in the larger class and make no claim that the
single seed behaves like either one.

An observer of depth D ≥ 1 reads E(t) and x(t+1−j,−j) for j=1,…,D.
Here C(t)=x(t,0), E(t)=x(t,1). At a white centre, a report date is compulsory
with memory m if a different eastern launch at time t−m can first change
the centre at t+1. A persistent opposite pair is two fixed complementary
records that occur compulsorily arbitrarily late on a common phase of every
modulus. The dates may depend on the modulus and cutoff.

## Why these are genuine orbits

Start with the chosen east. Use any prescribed sequence C to drive its updates.
Recover the west, one *whole column* at a time, by

    x(s,j−1) = x(s+1,j) XOR (x(s,j) OR x(s,j+1)),    j ≤ 0.

Every local update now holds by construction. Reading off the initial row gives
an ordinary autonomous orbit. The first h+1 centre bits suffice to determine its
first h western sites. This is the usual western reconstruction from the kit's
[Rule30Realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Realization.lean).
It leaves no right to choose the west again afterwards.

## Aperiodic with the same opposite pair at every depth

First a steering fact. From any given eastern state, n consecutive centre bits
can prescribe an arbitrary string on sites +1 through +n at the end of those
n updates. To see the triangular dependence, site +j at the end depends by
XOR on the centre bit at offset n−j. The other inputs are the original east
and centre bits at earlier offsets. Later centre bits cannot reach that site.
Thus set the centre bits in chronological order, starting at the first one
and prescribing sites +n, +(n−1), …, +1 in turn.

Append two blocks at stage k=1,2,…, one for each b in 0,1. If s centre bits
have already been written, take a multiple t of k! at least 3(s+2). Put
m=⌊t/3⌋, n=m+1. Fill with ones up to, but excluding, tick u=t−2m−1.
There is at least one such one. Use ticks u through t−m−1 to steer the
eastern prefix to m zeros followed by b. Set C=0 from t−m through t+1 inclusive.

The first eastern site stays white from t−m through t−1, then equals b at t.
In fact the leftmost 1 in a white corridor advances one site per tick.
Consequently site −1 is zero from t−m through t−1 and equals b at t.
The reconstruction above now gives, for j=1,…,m+1,

    x(s',−j) = 0 for t−m ≤ s' ≤ t−j,     x(t+1−j,−j) = b.

Induct on j. The last bit comes from the next tick of the preceding column,
with two zero inputs to the OR. Hence **the entire record is b** at every
depth D ≤ m+1. Flipping only site +(m+1) at t−m changes E(t) for the first
time at t and flips C(t+1). This proves compulsion. The same alternative
restarted later proves compulsion at every smaller lookback by keeping its
then-current eastern cone and the unchanged west.

Thus the all-zero and all-one records persist, even on phase **zero** for
every modulus. For any fixed D the result holds for every memory rule between
D−1 and ⌊t/3⌋ at sufficiently late dates, including the four-logarithm regime.
One can replace 1/3 by any fixed α below 1/2 by increasing t until
t−2⌊αt⌋−1 > s. This construction gives no edit back at birth. The centre is
aperiodic since there are arbitrarily long white runs and infinitely many
black dates.

## Aperiodic with no opposite pair

Begin with C(0)=1, so E(1)=1. Insert white runs of lengths k or k+1,
separated by two black dates, for k=1,2,… . While C=0 and E=1 the next E
is 1. After k white dates inspect sites 2 and 3. If both are zero, wait
one extra white date. Site 2 then becomes 1. Start the black doublet when
at least one of sites 2 and 3 is black. After its first update E and site 2
are both zero, and after the second E is 1 again.

This centre is aperiodic for the same run-length reason. At **every** white
date E=1, so no two white-centre records can be complements, irrespective
of depth, memory or phase. In fact reporting E itself gives a constant
filling by writing 1 on all black dates as well.

Both aperiodic controls can extend any finite initial centre word with
any fixed initial east. For the second, first secure E=1 at the next tick
by choosing C=1 XOR (E OR x₂). A finite preliminary segment cannot affect
persistence. In particular both constructions can match any prescribed
finite neighbourhood of the seed by copying its centre long enough.

## Periodic comparison

Take C=(1100) repeated from birth and an empty east. E reads 0 then 1 at
the two white phases, indefinitely. Here is a finite invariant check.
Start at the all-zero 21-site prefix on a phase-zero date. At each reachable
prefix try all 16 assignments of sites 22 to 25, run four updates and retain
the next 21-site prefix. No further site can affect that prefix. The closure
reaches 723 prefixes. All 11,568 transitions have the stated two readings.
Thus at modulus four E is fixed on each white phase and no persistent
opposite pair can occur. The centre is periodic and the west is unconstrained.
This agrees with the period-four analysis in the kit's
[Rule30CoupledEmptyRight](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30CoupledEmptyRight.lean).
No inference about alternating control is needed.

## Reproduction

Run [controls.py](controls.py) with `python3 -B controls.py`. The script
reconstructs a single initial row per control, truncates outside the verified
cone and independently runs the ordinary forward update. For the first
control the date pairs are (6,30), (102,318), (966,2910), with lookbacks
2, 10, 34, 106, 322, 970. It checks every aligned bit and replays each
one-site alternative. The second control checks 2,775 white dates.
The periodic check is exhaustive on the stated prefix graph. The two
aperiodic arguments are proofs by hand, with finite forward checks.

## A direct construction on the western initial bits

The [leftmost input lemma](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30LightCone.lean)
gives a shorter construction and two useful extensions. A prescribed cell at
date s and position j requires exactly one choice of initial bit j−s once the
initial sites strictly farther east are fixed. The other bits of the row have
no effect. Thus finitely many sites with distinct such pivots can be prescribed
simultaneously, setting their pivots from east to west.

At t−m prescribe the interval [−m−1,+m+1] to be zero except for arbitrary
bits l,r at its respective ends. The pivots range from −t−1 to 2m+1−t.
All these sites are fresh if t−2m is sufficiently large. The inward signals
cross only white cells until they reach the two neighbours at t. The centre
stays white throughout t−m,…,t. Its next value is l XOR r. At depth D ≤ m+1
the record is r followed by D copies of l. Inverting the right endpoint changes
the centre first at t+1. In particular 00 and 11 give opposite records with
the same next centre 0, while 01 and 10 do so with the same next centre 1.

Cycle through all four choices at multiples of k! at stage k, increasing t
enough each time to make all pivots fresh. Take m=⌊t/3⌋, for example.
This yields a *single* row with every one of these four outcomes on every
modulus arbitrarily late. Its centre is aperiodic due to the long white runs
and infinitely many black arrivals. The construction works inside any
prescribed finite initial neighbourhood, with the whole initial east fixed.

## A fair initial west only has to pay for one fast path

Fix the initial east and centre arbitrarily and choose independent fair
initial bits strictly west. Prescribing k cells with distinct strictly negative
pivots costs exactly k bits, even conditional on all initial sites strictly
east of the easternmost pivot. This follows by the same sequential exposure.
In particular the centre after tick zero consists of independent fair bits,
so is almost surely aperiodic. These statements concern a distribution over
**initial rows**, not randomness generated from the single seed.

Fix D, endpoint bits l,r, a modulus p, a phase and a memory m=m(t) ≥ D−1
with t−2m growing to infinity. Put a=t−D+1. Prescribe

* the interval [−D,+D] at a to be zero except for l,r at its ends, and
* x(q,t−q)=0 for q=t−m,…,a−1, with the list empty when m=D−1.

A flip at site m+1 on date t−m advances left at light speed. At each step
its next target is white by the second prescription and no earlier signal can
reach that target. This delivers a difference to +D at a. The first
prescription lets that difference cross the rest of the way through white
targets until it reaches the centre at t+1. Hence the terminal date is
compulsory at memory m. As above its record is r followed by D copies of l.
Here only the last D centre dates are required to be white.

The interval costs the pivots [−t−1,2D−t−1]. The fast path costs every other
pivot from 2D−t up to 2m−t when nonempty. These sets are disjoint. The exact
probability at t is therefore

    2^−(m+D+2).

Take m(t)=⌊log₂ t⌋+A for any fixed nonnegative integer A. Select t in the
chosen phase with disjoint pivot ranges by taking, for example, the first
eligible phase at or above 8j log₂(j+2) for successive integers j, discarding
a finite prefix. The gaps eventually exceed 2m(t)+3. The events are
independent by conditional exposure and their probabilities sum to infinity
by comparison with 1/(j log j). The probability of avoiding every trial after
any cutoff is at most the exponential of minus the corresponding sum, hence
zero. Intersecting the countably many probability-one statements gives every
fixed D, A, pair of endpoints, modulus and phase simultaneously. Smaller
lookbacks still suffice to keep the readings compulsory. In particular the
persistent opposite pair occurs almost surely at this logarithmic scale.
This measure argument is by hand. It does not cover four times the logarithm.

In fact there is an exact threshold for this **particular certificate**.
For any deterministic memory as above and any prescribed infinite set of
trial dates, its almost-sure infinite recurrence is equivalent to divergence
of the sum of 2^−m(t) over those dates. Convergence is immediate by a union
bound on the tail. For divergence, take s<t. The event at s is known from
initial bits at and east of −s−1. If the pivots at t all lie farther west
the events are independent. Otherwise at least ⌊(t−s)/2⌋ pivots at t lie
strictly farther west, since the pivot list starts at −t−1 with no gap
larger than two. Thus the covariance is at most the probability at s times
2^−⌊(t−s)/2⌋. Summing over gaps bounds the variance of the count on any
finite interval by a constant times its expectation. On any fixed tail,
the expectation grows without bound, so the probability of no occurrence
tends to zero by Chebyshev's inequality. This even allows adding
⌊log₂ log₂ t⌋ to the logarithmic budget on each arithmetic progression.
Absence of this fast path would not exclude other forms of ambiguity.
