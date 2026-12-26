# What an isolated bias would require

26 December 2026 · R449–R450 · companion to [the construction](README.md)

## Sharper wedges by counting runs

**PROOF-SKETCH.** Work on ticks 0 through N−1 of any whole-line orbit. Cₓ is the spin
sum on |x|≤t<N. Write M=|C₀|, and R for the number of runs of the majority colour
at the centre. In particular 2R+1 ≤ N−M+3. Consider M>0.

**Black majority.** A black run [a,b) forces column −k to the black-at-even checkerboard
at t in [a,b−k). This is the familiar black triangle, by solving west and using that
adjacent opposite bits have OR one. Over all runs we lose at most kR dates, then at
most k more by deleting the initial dates t<k. There are N−k dates in the observed
column. Thus

    (−1)^k C_{−k} ≥ M − (2R+1)k.

This is the western part of the kit's [checkerboard window law](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30CheckerboardDensity.lean).
For p=2 or 4 write Aₚ=Σ_{|x|<N}|Cₓ|ᵖ. Summing the positive part to power p, then
integrating the decreasing function from zero to its first zero, gives

    Aₚ ≥ M^(p+1) / ((p+1)(2R+1)).

**White majority.** During [a,b) of white centre, +1 can only increase. Let J
be its first black date, or b if absent. On [a,b−k) for k≥1, the states at −k
are zero before J+1−k, black at J+1−k, and k mod 2 afterwards. At k=1 this
follows by inversion. For the induction the odd sites are steps and the even
sites pulses. A step XOR its one-date advance is a pulse. For a pulse, OR with
the preceding step fills every date from the pulse onwards, and the advanced
pulse moves the step one date earlier. Empty or clipped intervals cost no
additional dates. Site zero itself is white throughout.

At even k≥2 this loses at most k+1 dates per white run, plus k initial dates.
The same lower bound is automatic at zero. Hence

    −C_{−2m} ≥ M − 2R − 2m(2R+1),
    Aₚ ≥ max(0,M−2R)^(p+1) / (2(p+1)(2R+1)).

The coefficient for a white majority can use the actual number of even-site
pulses instead of R. In both estimates one can replace kR by Σ_runs min(k,length).
Using R≤(N−M)/2+1 recovers the supplied bounds, including the positive-part
restriction on the white side.

**The east also counts.** The [nine-black shield](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean)
gives the correct black-majority checkerboard at +2m and +(2m−1) on [a+9m,b)
for each black run. In particular C_{2m} ≥ M−(18R−2)m, m≥1. For white runs,
before J the pair 0,+1 is white, forcing +2m white except possibly the last 2m−1
dates by propagating the adjacent whites to the right. From J onwards +1 is black,
forcing +2m white after 9m ticks. Accounting also for the initial 2m clipped dates
gives −C_{2m} ≥ M−(22R+2)m. Add any positive parts to the western sum, omitting
the centre to avoid double counting.

**Consequence.** For either sign, on any sequence with M≥δN for fixed δ>0 and
R=o(N), Q/N and Q₂ both tend to infinity. Here Q=A₄/N³ and Q₂=A₂/N².
The hypothesis is about runs, not just density. For example prescribe a centre
by successive blocks of 3j black and 2j white ticks for j=1,2,… . Its limiting
black share is 60%, R=O(√N), and A₄=Ω(N^(9/2)). This is a genuine trajectory
with the entire eastern initial half pinned to the seed. Choose the fresh bit
at −t to realise each centre reading after the first. So 60% alone decides
neither locality nor the amount of amplification. The construction makes no
claim about almost every Bernoulli-driven centre.

## Balanced neighbours impose stricter limits

**COMPUTED.** The graph for a strip of w sites has one vertex per row, bit zero
in the west. Append either outside bit at each end and take one tick. Every
full orbit projects to a path. A score f(s) bounded by V(next)−V(s) on every
edge has total over n dates at most max V−min V. [check_strips.py](check_strips.py)
reconstructs integer potentials from the coefficients in [strips.json](strips.json),
checks every edge, and verifies weighted cycle counts by exact fractions.
The four original scores have the stated spans 1, 8, 7 and 5.

Here is a short improvement. Write Bᵢ for black counts over **the same** n ticks.
On sites 0 through 4, the span-16 certificate gives

    −14B₀ − 3B₁ + 6B₂ + 4B₃ ≤ n + 16.

Hence if +1,+2,+3 are balanced the lower limit at 0 is at least 5/28.
On sites 0 through 5 the span-27 score gives

    −25B₀ − 6B₁ + 10B₂ + 6B₃ − B₄ ≤ 27.

This yields 9/50 with +1 through +4 balanced. In particular it costs only
eastern assumptions to exceed 1/6. Using different fixed starting dates changes
the inequalities by endpoint constants only.

| Strip, all other sites balanced | Minimum | Maximum |
|---|---:|---:|
| −3 to +3 | 1/6 | 5/7 |
| −4 to +4 | 5/28 | 5/7 |
| −5 to +5 | 151/829 | 5235/7376 |
| −6 to +6 | 601/3284 | 3095/4368 |
| −7 to +6 | 13463/73336 | 1213/1712 |

These are sharp for the **free strip**. To realise the cycle mixtures there,
fix any right boundary stream. In w steps the w incoming left bits control
the final row triangularly, so all vertices communicate. Visit the cycles
with the certified multiplicities multiplied by j in epoch j, with bounded
connecting paths. Epoch lengths grow linearly and the total grows quadratically.
Both connections and incomplete epochs have vanishing weight. This construction
does not oblige the outer streams to update by Rule 30. When shifting the
period-four example in R445, distinguish equality in the weighted inequality
from feasibility under all the neighbour constraints. Its 25% column at offset
−3 already violates the latter.

**What taking the limit really gives.** The nested symmetric-strip optima converge
to the extrema for *time-invariant probability laws* on whole-line rows with all
other site expectations 1/2. In one direction project such a law onto successive
rows. Conversely take the stationary row distributions of the optimising strip
flows, extend arbitrarily outside, and pass to a weakly converging subsequence
by a diagonal argument on finite cylinders. On any fixed finite window the
update eventually lies strictly inside the strip, so the limit is invariant.
A full trajectory with the desired densities would give such a law by the same
empirical-average argument. An invariant law need not come with a trajectory
whose time means equal its ensemble means. No ergodicity or gluing assumption
is used to turn these extrema into a full-orbit existence claim.

## Periodicity obstructs isolation

**PROOF-SKETCH.** A common temporal period p everywhere makes the whole plane
spatially periodic. With a,b the p-bit traces on adjacent columns, one step west
is the finite deterministic map

    (a,b) ↦ (advance(a) XOR (a OR b), a).

An infinite path with infinite past in a finite functional graph lies on a cycle.
No exceptional single column is possible there. Even an adjacent periodic pair
alone forces a periodic-in-space tail to the west. If every sufficiently western
column is balanced that spatial cycle must consist of balanced words.

**COMPUTED for short periods.** [periodic.cpp](periodic.cpp) checks every even
p through 28. Odd p cannot support a balanced periodic western tail. Rotate and
translate to place a smallest word at b. Require a≥b and on black dates of b
set a(t)=1−b(t+1). Enumerate all balanced fillings on the other dates and iterate
west. Leave the search when a word is unbalanced, smaller, or a different cycle
is reached. Up to repeats the only surviving temporal/spatial lengths are
8/4, 14/14 and 14/28. The checker then tests each phase against **arbitrary**
eastern inputs. Knowing two adjacent template columns forces the next column
at the near one's white dates. Track the next two bits and the time phase,
remove states with no infinite future, then advance the surviving set. Within
at most two ticks the next column agrees with the template forever. Repeat
one site at a time.

Consequently a full orbit with an isolated limiting bias has **no adjacent pair
anywhere with common eventual period ≤29**. The starting date may depend on the
pair. The same argument rules out an approximation by such a pair with o(N)
exceptions in intervals of length ≥εN inside the first N ticks along a subsequence.
Pass to a fixed pair of words. A finite number of inversions preserves a vanishing
error fraction. The resulting balanced western cycle propagates back east, since
on each error-free piece the finite state test costs at most 4p end dates for
future pruning and two initial dates per extension. Each fixed column has its
limiting density on all such intervals by subtraction of prefixes.

**An unrestricted necessary condition.** Let δ=|p₀−1/2|>0. For any 0≤j<k compare
the pair at j,j+1 to that at k,k+1 shifted by any fixed number of ticks. A pair
mismatch spoils at most j+1 reconstructed dates after j westward inversions.
Comparing the resulting columns 0 and k−j forces a lower limiting mismatch
fraction at least δ/(j+1). This is a separation condition on eastern records
of any proposed solution, regardless of its periods.

## An actual obstruction at the 64th site

**COMPUTED.** [wave2382.cpp](wave2382.cpp) generates the spatial word x from 24
starting bits by x[i+24]=x[i] XOR (x[i+1] OR x[i+2]). It returns after 2,382
bits, with exactly 1,191 ones. Thus x[i+23t] is a Rule 30 travelling wave
and every column balances, since 23 is coprime to 2,382.

Prescribe sites −1 and 0 of the wave. Try all continuations on sites 1 through
w with a free bit beyond. At width one require site 1 to agree whenever 0 is
white. Extend a row by one bit z, keeping the old transition selected by z.
Compute the new last bit with the old last bit, z, and a new outside choice.
After each extension remove sources and sinks repeatedly. Every bi-infinite
continuation survives. Conversely every surviving vertex has both an infinite
past and an infinite future in that strip.

- At width 63 the 5,531,473 surviving vertices include 75 discrepancies at
  site 1, all at time phase 1,728. A return in 2,382 steps verifies a repeating
  discrepancy. It replaces one black date by white.
- At width 64 there are again 5,531,473 vertices and **zero discrepancies**.
  All smaller widths admit a discrepancy by projection.

This is the exact test width for the next trace of this template with a free
outside bit. It is not an extremum under the balanced-neighbour constraints.
In an actual orbit a permanently matching pair eventually forces agreement
at the next site, because a vertex surviving arbitrarily far from the beginning
of an infinite path in a finite graph survives both trims. The same applies
successively to each fixed site farther east by translating time phase.
A finite strip can support a persistent discrepancy for a surprisingly long
distance before the missing eastern equations rule it out.
