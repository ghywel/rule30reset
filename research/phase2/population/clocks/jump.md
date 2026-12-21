# Read through a constant spell

**PROOF-SKETCH.** The one-bit black case and the failure at eight
are [checked in Lean](After.lean). This note gives the longer word,
both colours and the exact length of the following spell.
[Implementation](jump.py) · [controls](check_jump.txt) · [independent audit](audit.txt).

Work at physical site 0, translating the coordinates if necessary.
Write x(j,t) for the bit at site j after t ticks. **L includes today**.
The centre has one colour for t = 0,…,L−1 and flips at L. Its first
post-flip bit means x(0,L+1). For a black start L is the original
extra count plus one. For white, use [the gap clock](../rain/clocks.md).

## A worked forecast without building the intervening rows

In the seed at tick 1,053, the centre is born. Reading west from
the centre through distance nine gives `1010101011`. The final
equal pair ends the alternation. The centre dies nine ticks later.
Read the next four bits, still going west on that **same** row.

| Where and when | Word |
|---|---|
| Sites −10, −11, −12, −13 at tick 1,053 | `1010` |
| Sites −1, −2, −3, −4 at death, tick 1,062 | `0100` |
| Centre at ticks 1,063 through 1,066 | `0011` |

[The sixteen possible inputs and outputs](contrasts.txt) give all
sixteen different four-bit continuations. All apply whatever the
eastern half looked like. Change the last input from 0 to 1 and
the continuation changes from `0011` to `0010`.

## A single fresh bit

For black L ≥ 9 the exact identity is

    x(0,L+1) = x(−L−1,0) XOR (ceil(L/2) mod 2).

Every second initial distance changes the sign. For L = 9,10 the
new bit is complemented. For L = 11,12 it is copied.

For **every** black L, the expression on the right gives x(−1,L).
Since x(0,L) is white, the next reading XORs this with x(1,L).
The kit's [nine-black theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean#L98-L108)
makes that eastern bit zero for L ≥ 9. For L = 8 take black sites
−6,−4,−2,0 with all other sites white. Adding blacks at 1,3,7
preserves the entire west and the death date but changes the next bit.
See [eight_not_enough](After.lean).

## One bit per tick beyond the flip

For any h ≥ 1 start with the h initial bits at distances L+1 through
L+h to the west, nearest first. Follow these sites one step east
each tick. At the flip they are exactly the h sites immediately west.
This moving strip is a **permutation** of the original h bits. Here
are the only five cases needed to compute it.

For white starts let m be the first date when site 1 is black, capped at
L. Equivalently, take the distance to the first eastern black minus
one, capped at L. While the centre stays white, a black at 1 stays
black. Put d = L−m. The four white cases mean a western arrival,
an eastern arrival, or two equal-distance arrivals with a shorter or
longer delay in the middle.

At time t < L put ℓ = L−t, a = x(−ℓ,t) and b = x(1−ℓ,t).
Let p be ℓ modulo 2 and !p its complement.

| Original spell | a | b | Number of toggles of the nearest moving bit |
|---|---|---|---:|
| Black | p | p | ceil(L/2) |
| White, d = 0 | 1 | 0 | L |
| White, d = 1 | 0 | 0 | 0 |
| White, d = 2 | !p | 1 except 0 on the last step | L−1 |
| White, d ≥ 3 | !p | !p | floor(L/2) |

**Proof of the boundary table.** Reapply the first-clock law on row
t with remaining wait ℓ. For black the alternating suffix breaks with
an equal pair at distances ℓ−1 and ℓ. If white, the remaining delay
parameter is min(d,ℓ). For zero the western black is at distance ℓ.
For one the eastern black wins and both western sites tested are white.

For a tie put n = max(0,m−t). The western anchor is at −n−1. The
positive or zero remaining count on the western slope after n steps
must equal min(d,ℓ)−2 by the middle-white formula. For even n this is
the anchor's count. The equal pair ending its alternating suffix is
exactly at −ℓ,1−ℓ and has value !p. For odd n and positive slope
count the anchor has zero extra ticks and the black immediately
west has count min(d,ℓ)−3. This again gives the same equal pair.
For odd n and zero slope count the anchor has positive life, so
the pair is 0,1. This happens only in the d = 2 line with ℓ odd
and ℓ ≥ 3. When ℓ reaches two the pair is 1,1 and at one it is 0,0.
This proves the table, including the last step.

Write Zᵢ(t) = x(−L+t−i,t), i = 1,…,h. Supply Z₀ = a and Z₋₁ = b.
The update for the strip is simply

    Zᵢ(t+1) = Zᵢ(t) XOR (Zᵢ₋₁(t) OR Zᵢ₋₂(t)).

The last column in the table counts steps with a OR b equal to one.
For a white start, the first bit after the birth is the complement
of x(−1,L), giving the corresponding four parity formulas.

Each output is its own old bit XOR a function of earlier bits. Solve
from i = 1 upwards to undo one step. The same triangular form survives
composition. No choices west of distance L can alter the first spell
or mode by ordinary propagation speed. Thus the entire strip is free.

**Skip.** Each two steps give a fixed triangular permutation, treating
the final step separately for d = 2. Any such permutation on h bits
has order dividing 2^h. Its first bit is fixed or complemented. By
induction the first h−1 bits return after 2^(h−1) steps and one
more repetition cancels the action on the last bit. Consequently use
only L modulo 2^(h+1) strip steps, or reduce L−1 and then do the last
step for d = 2. The boundary phase agrees because the removed length
is even.

There is a better bound. The kit's
[three-diagonal argument](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L610-L618)
has a short version for this strip. Start with any **even** common period
P for the known inputs, initially two. Each new bit either repeats or
complements after the preceding period, since it integrates a periodic
XOR increment. Three successive bits need at most period 4P. The only
case to check is when the first complements after P and the second
complements after 2P. Over 4P pair the OR increments of the third
at distance 2P. The first input agrees and the second complements,
so the pair XOR is one exactly where the first is zero. There are P
such zeros in 2P dates. That is even. The third therefore repeats
after 4P. This argument applies to all initial words.

Consequently [the code](jump.py) reduces the periodic portion modulo
**2^(1+ceil(2h/3))**. For h = 4 this is just 16, so the four-bit
table above works for every black L = 9+16n. A spell of
1,000,000,000,009 black ticks with the same four fresh bits gives
exactly the same answer. This gives work bounded independently of
L at fixed h, once the clock is supplied. The bound is sufficient.
It need not be a least period.

## Reading the entire next spell

At the flip, match the transported western bits Z₁,Z₂,… to a template.
**The index of the first mismatch is the length of the next spell.**
Comparing h bits either gives that length exactly or certifies it
exceeds h. Increase h until the first mismatch. A finite nonempty row
has finite waits by [the first clock](../rain/clocks.md).

* White changing to black uses `01010101…`. This is just the
  alternating suffix forecast at the new black site.
* Black changing to white, after L ≥ 9 black ticks, uses
  `011010101…`. The eastern pair at death is `01`. The western
  neighbour must be white to avoid immediate rebirth. Its western
  neighbour must be black to prevent arrival from the east alone.
  The middle of the resulting three-white gap waits for the western
  slope. To extend this wait the next bit west must be black again,
  followed by alternation.
* For a shorter black spell let the nearest eastern black at death
  be distance n+1. The general template is n zeros, a one, then
  **one at odd distances and zero at even distances**. If there is
  no eastern black in the tested range simply match zeros. A western
  black before distance n+1 wins outright. A missing black at n+1
  lets the east win. In a tie, for n even the western anchor's
  extra life is copied. For n odd a zero extra life of the anchor
  passes the life behind it plus one. These are exactly the two
  possible continuations of the stated template by the gap clock.

Thus the **whole duration** after a death preceded by at least nine
black ticks is independent of the initial east, however long the next
white spell may be. For a white start only the four-valued case is
needed beyond L. One can invert the strip on the target word to get
a spatial pattern in the *original* row. This also proves sharpness.
Every length q ≥ 1 for the following spell can be prescribed by q
fresh bits, matching q−1 and breaking at q. The last bit is necessary
in the worst case. These constructions permit arbitrary finite parents.

## Reading past further changes

For an arbitrary h-bit continuation we also need enough information
about the east. Two options are useful.

1. **Ignore it for a long black spell.** If L ≥ 7k+2, k ≥ 1,
   we can get the next 4k bits after death by pretending the eastern
   row at death continues `010101…` forever. This uses the kit's
   [pulse relay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30PulseRelay.lean#L642-L668)
   and [its earlier derivation](../../../black-run-transitions/white-pulse-relay.md).
   To justify replacement, keep the actual initial west and put that
   checkerboard on the initial east. It stays fixed through death.
   The two centre words first agree through death. If their first
   disagreement were s steps later, 1 ≤ s ≤ 4k, their identical
   previous drive would give equal eastern neighbours at step s−1
   by the finite-drive theorem finite_relay with common drive length s. The western halves also agree through s−1,
   excluding the disagreement. This is an output shortcut. It need
   not recover the true eastern strip at death.
2. **Recover the actual h eastern bits at the flip.** For black use
   the kit's [black shield](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean#L109-L126)
   when L ≥ 9 ceil(h/2). Otherwise use L ordinary steps with black
   boundary on the first L+h sites east. For white, if d ≥ 1 and
   d ≥ 9 ceil((h−1)/2), the eastern bits start with black and
   alternate. Indeed site 1 is black for the d preceding ticks
   and still black at the flip. Otherwise take the d+h initial bits
   starting at distance m+1. Everything between the centre and that
   start is white. Move the block west for m ticks with white exterior
   then run d ordinary steps with white boundary. In moving coordinates
   indexed from zero the first part updates by
   Vᵢ' = Vᵢ₋₂ XOR (Vᵢ₋₁ OR Vᵢ), with negative indices white.
   This is the ordinary left-edge recurrence. The head travels into a
   white gap, so no other bits can enter. A repeated block state skips
   a complete cycle. The block has at most 2^(d+h) states, with d
   bounded in terms of h whenever this branch is taken.

Evolve the radius-h block at the flip through h steps. Plain left
permutivity makes the centre continuation another triangular permutation
of the western block, for each fixed eastern half. Together with the
strip permutation, **all 2^h continuations occur once** as the h
fresh western bits vary. No later bit can be predicted from the
elapsed lifetime alone in this class of inputs.

There is a real skip for long specified waits and short requested
outputs. Finding a clock in an unindexed row may require a long scan.
The bounds grow exponentially in h. The method supplies no general
speedup down the seed's centre column.
