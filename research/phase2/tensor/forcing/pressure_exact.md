# Where can a cancellation come from?

This is a conditional restriction for Rule 30, with a finite calculation checked by [pressure_exact.py](pressure_exact.py). It does not exclude any centre period on its own.

## A race measured from the next cancellation

Take two rows of actual Rule 30 histories. Write g and h for the distances from column 0 to their first strict western and eastern differences. They are positive integers when both differences exist. For two distinct ages of the single seed they exist because the later row has both outermost black cells farther out. Suppose the centre bits agree through tick g inclusive, counting the starting row as tick 0.

* For ticks 0 through g−1, the nearest western difference is exactly g−t. This uses the unmasked left input to the Rule 30 update. At any tick before the western difference reaches −1, having the same centre on the next tick requires the same masked east bit, C OR E. Thus the western difference at −(g−t) moves one step closer, even on the tick when it first reaches −1.
* At tick g−1 the western difference at −1 must be offset by an opposite change in C OR E. Hence the centre is white and the first eastern difference is at +1. The earlier eastern distances h(t) are finite, since an identical right half driven by identical centres cannot later split.
* In one step h can fall by at most one. The nonnegative cost 1+h(t+1)−h(t) is zero on an inward step, one on a stall and 1+k on a retreat of k sites. Its total over the g−1 steps before contact is exactly g−h. If the eastern distance exceeds the remaining western distance at any point, equal centres cannot survive through the deadline.

This identity is local to one race. A new race can have fresh budget. The kit's Rule30PeriodicBirthCounterexample 84-site torus at lag 2 has centre 010101 and the six rows give

| quantity | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| g | 1 | 2 | 1 | 4 | 3 | 2 |
| h | 1 | 1 | 1 | 2 | 2 | 1 |
| g−h | 0 | 1 | 0 | 2 | 1 | 1 |

The budget drains and refills forever. The verifier checks all 504 updates. Truncating the starting row well outside the backward cones retains any prescribed finite sample in a finite-support start. Neither control is a singleton history.

## A single stall forces a second path

This part requires no clock assumption. If g−h=1 then exactly one step stalls, say at tick s with eastern distance k. In the copy x where x_s(k)=0, also x_s(k+1)=0. Indeed if that eastern neighbour were black, both copies would have OR equal to 1 at k and the disagreement would disappear there.

Before the stall every step was inward. At the preceding tick we therefore have x_{s−1}(k)=0, if s>0. For x_s(k+1) to be white, Rule 30 now requires both x_{s−1}(k+1) and x_{s−1}(k+2) to be white. Repetition gives the same three whites one site farther out at each earlier tick. After the stall the disagreement advances inward at every step. Together these facts give

    x_t(g−1−t) = 0    for 0 ≤ t < g−1.

Thus a one-tick delay forces the very same all-white ray as a coincident race of distance g, in at least one of the two copies. This is also enough to **realize** a coincident race with that prescribed centre segment on some starting pair. Keep x unchanged and flip the other row only at sites ±g relative to x. The +g change advances on the white ray and the −g change advances by left permutivity. Both arrive together at the white centre gate at tick g−1, cancelling in its update. The argument does not preserve the single-seed origin of the pair.

## Reverse the race exactly

Suppose the common centre segment agrees with a periodic word. Orient the word so phase 0 is the white contact at tick g−1. Look back i steps from contact. Keep both full eastern words of length i+1. Their first difference is at position h_i, so the cumulative cost in those i steps is d=i+1−h_i. Start with the pair (0,1), choosing the order of the copies. To reverse one step from child length m, do the following.

1. For each child z try both choices of each of the easternmost parent bits x_m and x_{m+1}. Solve x_{j−1}=z_j XOR (x_j OR x_{j+1}) from j=m down to 1. Keep x₁ through x_{m+1} only if x₀ is the prescribed parent centre.
2. Pair the parent words of the two children. At a white parent centre require that their +1 bits agree, since the western difference has yet to reach −1.
3. Discard words whose cumulative cost exceeds the chosen cap. A reverse step can increase h_i by at most one, so a discarded pair can never return under the cap.

Every real race survives. Conversely, for each surviving pair the common centre and the eastern triangles determine the western triangles by the same XOR equation, starting at the centre. The first difference at −1 occurs at contact, and hence the nearest initial western difference is at −(i+1). Sites outside the initial radius i+1 may be set white. The script constructs these finite starts for each positive extremal length found, checks both distances, and replays ordinary Rule 30 through the cancellation. It separately compares the reverse transition with exhaustive forward evaluation through child length eight.

## Sharp finite result

The script runs each word to extinction. It fails if any state survives to depth 200. The primitive words starting at white include every possible white contact phase, even different rotations of a single orbit. The entries below are maxima of g−1 at each exact cost d over words of the specified least period. A dash means untested. [Output](pressure_exact.out).

| least period | phases | d=0 | d=1 | d=2 | d=3 | d=4 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 28 | 28 | 28 | 28 | 44 |
| 3 | 3 | 11 | 11 | 21 | 21 | 36 |
| 4 | 6 | 18 | 18 | 28 | 28 | 29 |
| 5 | 15 | 26 | 26 | — | — | — |
| 6 | 27 | 23 | 23 | — | — | — |
| 7 | 63 | 35 | 35 | — | — | — |
| 8 | 120 | 49 | 49 | — | — | — |
| 9 | 252 | 44 | 44 | — | — | — |
| 10 | 495 | 47 | 47 | — | — | — |
| 11 | 1023 | 46 | 46 | — | — | — |
| 12 | 2010 | 55 | 55 | — | — | — |

Thus when the prescribed nonconstant clock has least period 2–4, g≥30 forces g−h≥4 and g≥46 forces g−h≥5. Looking from the east, h≥30 suffices for g≥h+4 and h≥42 suffices for g≥h+5, since h=i+1−d. For least period 2–12, g≥57 or h≥57 suffices for g−h≥2. These thresholds are sharp for the finite-window conditions. For example, an alternating prescription admits g=h=29 and also g=45, h=41. The latter witness defeats any claim that all bounded delays reduce to a coincident race of the same length.

## What follows on the single seed

Assume the centre eventually has one of these periods. For each fixed r≥1 and every multiple Q of that period there are arbitrarily late pairs of ages in the same phase modulo Q agreeing at +1 through +(r−1) and differing at +r. Otherwise the state consisting of the Q phase and this prefix determines the next eastern bit on the tail. Rule 30 then updates this finite state deterministically, so +1 is eventually periodic as well (at r=1 it is given directly by the phase). That is impossible. Two late ages agreeing forever at 0 and +1 would agree forever at −1 by the reverse XOR equation and inductively at every western column, contradicting the later age's farther left edge.

For example, with a centre of least period 2–4, take r≥42. At every such pair, g≥r+5. So the pair agrees throughout −(r+4) to r−1 while differing at +r. **Every bit revealing +r given that entire inner interval must be aperiodic.** Otherwise include its period in Q. This applies to +r XOR any Boolean function of the interval and to the skew mirrors x(−r−j) XOR x(+r) for 0≤j≤4. With least period 2–12 the analogous statement holds for r≥57 and j≤1. For r≥30 and least period 2–4, indices 0≤j≤3 already work.

The kit already has the coincident white path (Rule30CoincidentForks), a second arrival calculation (Rule30SecondArrival), and the link between mirrors, a moving-edge deadline and synchronous gates, including the 011 special case (Rule30Orbit/Mirrors). The calculation here bounds several levels of delayed arrivals together under specified short clocks, and allows the observable to use a longer western interval.

## What an unbounded proof would require

Fix a periodic centre and a finite cost cap D. If arbitrarily long races of cost ≤D exist, a subsequence has a fixed contact phase. The reverse tree above is finitely branching. Arbitrarily long nodes imply an infinite branch by successively choosing a child with arbitrarily long descendants. Cost increases only by whole units and at most D in total. Hence from some depth i₀ onward every step has zero cost. On that tail the common prefix has length i−d for a fixed d≤D, the outside bit of each earlier common prefix is white, and the prefixes satisfy every Rule 30 equation in the resulting wedge.

In contact coordinates (time t=−i), the entire ray t+j=−d, t sufficiently negative, is white. The ray may stop at an arbitrarily large finite distance from the centre. The bound D applies only to its **intercept**. It is insufficient to check only rays whose last site is +1. Each nonzero reverse step can shift the next white stretch farther out, so a uniform proof would have to exclude infinite white tails behind every finite sequence of such steps. For a fixed D this can also be done by exhausting the zero-cost tree from each possible first loss location, then inducting over remaining cost. The finite computation instead exhausts whole pairs at each cost up to the cap.

Failure of every bounded-cost branch would imply g−h tends to infinity with h on same-phase pairs. A periodic centre would have to satisfy this condition. There is no contradiction yet. One would still need a singleton-specific reason for bounded-cost returns at unbounded distances, or a different way to violate the imposed widening. The torus explains why summing local costs across cancellations cannot supply that reason.
