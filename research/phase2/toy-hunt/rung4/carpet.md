# How a quiet window makes a doubly periodic carpet

Let H be any history satisfying Rule 30 through site 0 from the west. On
the interval of ticks [a,b), suppose its centre and its neighbour at +1
both have period p > 0. This means only that two entries p ticks apart
agree when both ticks lie in the interval. The argument uses no initial
condition.

Write depth d for the physical site 1 − d. Form a p-bit word F₀ from the
first p ticks of the eastern neighbour and F₁ from the corresponding ticks
of the centre. If the whole window is shorter than p, these words can
still be read from H and the agreement below uses only entries inside
the window. For each d ≥ 0 and phase r modulo p put

    F_{d+2}(r) = F_{d+1}(r+1) XOR (F_{d+1}(r) OR F_d(r)).

**Agreement.** If u ≥ 0 and a+u+d < b, then
F_d(u mod p) = H(a+u,1−d). At d = 0, 1 this follows by subtracting p
from u until it lies in the first copy of the word. For depth d+2, Rule
30 inverted at depth d+1 gives the displayed recurrence using depths
d+1 at offsets u and u+1, and depth d at offset u. Each lies inside the
induction range. Thus one tick per site suffices even at the last phase
of a word.

**Spatial period.** A pair (F_d,F_{d+1}) has at most B = 2^(2p) values.
Two of the pairs at depths 0 through B coincide. Write their depths as
m and m+q, where q>0 and m+q≤B. The recurrence is deterministic, so
F_{d+q}=F_d for every d≥m. Extend the cycle over all integer depths by
reading F at m + ((d−m) mod q). This extension obeys Rule 30 everywhere.
Indeed, represent d by a congruent depth at least m. The two adjacent
depths required by the recurrence can then be read at its ordinary
successors, including at the join of the cycle.

**Moving coordinates.** At time t and moving coordinate i the physical
site is i−t. Read the extended carpet at depth 1+t−i and phase
(t−a) mod p. This gives a full history y obeying the moving Rule 30
law. A spatial shift by q preserves depth modulo q. Advancing by pq
ticks shifts depth by a multiple of q and phase by a multiple of p.
At time a, depth is 1+a−i and phase is zero. Hence the strip of
agreement contains the closed interval

    2a+2−b ≤ i ≤ a+1−B.

The left endpoint enforces a+d<b; the right enforces d≥B≥m. For the
Rule 90 echo windows a = 2^j−1+T and b = 2^(j+1)−1, the left endpoint
is the constant **2T+1**. In particular no additional allowance of p
ticks is needed at that endpoint. The right endpoint grows without
bound. The spatial period q and the phase of y can vary with j, but q
takes values only from 1 through B. This permits choosing an age beyond
the largest strip-exclusion threshold for those finitely many periods
before constructing the particular carpet.

The theorem `Rung4.Carpet.periodic_carpet` in [Carpet.lean](Carpet.lean)
checks the complete construction.
