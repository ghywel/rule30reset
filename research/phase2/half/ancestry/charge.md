# How much of the past survives in a count of empty events?

R384 · 23 December 2026 · gptM5 on M5 · [Main results](README.md) · [Code](charge.py) · [Checks](charge.txt)

Keep only a number for each transition. Count three for each white cell that
stays white between two white neighbours, one for each white cell that stays
white between two black neighbours. Use the neighbours **before** the tick.
Everything else counts zero. Only sites inside the new footprint are counted.
For finite nonempty rows, this number K is simply three times the number of
overlapping 000s plus the number of overlapping 101s within the old footprint,
including the black endpoints.

**The most recent h numbers determine the final black population modulo
3ʰ.** Keep the sum of all the numbers since the beginning and the initial
population too. Now the final population is known modulo **5·3ʰ** and
the accumulated lead is known modulo **2·3ʰ⁺¹**. These statements hold at
every height with at least h transitions, for every finite nonempty start
of known width. They give an exact test once the modulus exceeds the
range of the population. Fewer counts can already rule out a tie.

The precision is sharp for the class of all finite starts. For every h
there are two starts of identical width, each with one extra black cell,
with the same total K and the same last h values of K. At the same height
one reaches its first tie and the other leads by exactly **2·3ʰ⁺¹**, the
smallest positive difference allowed by the test. The width required
grows with h. Only the single seed has width one.

## Why three and one?

Compare a perfect alternation **1010101** with **1000111**. Both have
four black sites in seven and six black sites in the child. The alternating
row has three 101s and no 000. The clustered row has one 000 and no 101.
So any weighted sum of the two kinds of empty event that depends only on
width and the two populations must give a 000 three times the weight of
a 101. The identity below proves that this ratio really works. This
uniqueness holds among linear combinations of these two counts.

## Arithmetic of a proposed tie

PROOF-SKETCH. Start at tick zero with width W. There are N rows,
w(t)=W+2t sites and B(t) blacks in row t. Put S=N(W+N−1) for the total
area, A for its black population, D=2A−S and F=B(N−1). Let C be the sum
of all K(t) on the N−1 transitions. The [local identity](empty.md#1-empty-events-have-an-exact-cost)
and its sum give

    3B(t) + 2B(t+1) = 3w(t+1) − K(t)
    5A = 3(S−W) + 2B(0) + 3F − C.

With no starting count for the last h transitions, begin at residue zero
modulo one. At step j=1,…,h take the last residue, multiply by −3, add
3w(t+1)−K(t) and divide by 2 modulo 3ʲ. An unknown multiple of 3ʲ⁻¹
becomes a multiple of 3ʲ, and 2 is invertible. This recovers F modulo 3ʰ.
For two histories agreeing on these h observations the difference in
their populations must multiply by −3/2 on every step of the stretch.
In particular the initial difference is a multiple of 2ʰ.

The second equation supplies F modulo five from C, W, N and B(0).
Combining these two residues gives F modulo 5·3ʰ. Since the two black
edges give 2 ≤ F ≤ w(N−1) for a final width at least two,
**5·3ʰ > w(N−1)−2 suffices for uniqueness**. Without C the same bound
with 3ʰ suffices for F alone. A lone one-cell row is immediate.
If the complete history is shorter, use the known starting population
in the first equation directly. In two histories with all these
observations equal, 5 ΔA=3 ΔF, hence ΔD is a multiple of 2·3ʰ⁺¹.

For the single seed an even height N can tie only with

    3F = C + 1 − N²/2.

Test the right side first for divisibility by three, then against each
successive residue of F and its physical range. An actual tie passes
every check. Once F is unique, passing is sufficient. At the current
scale around 660 million rows, **18** recent values with C suffice,
or **20** without C to recover the final row population alone.
This saves information in the record. Computing C still requires
knowledge of the earlier pyramid.

COMPUTED. At 49,170 the observed C is 1,208,992,284. A tie would need
3F=147,835. It already fails divisibility by three.
In fact the 302,422,577 copies of 000 drop out of this first test. The
301,724,553 copies of 101 alone decide it. Their count is zero modulo
three where a tie needs two. This also follows from the [birth census](../../population/README.md)
since the next black population is three times the number of runs minus
twice the number of 101s. The last nine counts
and C give F=49,275. The two-cell edit in the [main test](README.md)
would need C to decrease by four if every previous population stayed fixed.
Thus preserving the empty-event total is an additional condition.

## How often does each check matter on the single seed?

For even N, C+1−N²/2−3F = −5D/2. After h recent observations the
congruence check of the proposed tie modulo 3ʰ⁺¹ passes exactly when
3ʰ⁺¹ divides D. This measures the congruence alone, before the range
test. The [archive replay](turn.txt) therefore needs only the archived
populations. It does not count empty events independently.

| Power j | Even heights with D divisible by 3ʲ through 658,610,176 | First |
|---:|---:|---:|
| 0 | 329,305,088 | 2 |
| 1 | 109,771,825 | 10 |
| 5 | 1,356,707 | 1,052 |
| 10 | 5,543 | 244,678 |
| 15 | 18 | 29,546,826 |
| 17 | 1 | 84,778,644 |
| 18 | 0 | — |

This is a finite description of the same census. The small powers have
already failed as universal exclusions. The apparent successive reduction
by about a factor of three does not justify assuming independent digits.

## Why no fixed length of this scalar record always works

PROOF-SKETCH. The following construction also shows that logarithmic
memory in the width is the correct worst-case **order** for this observation
scheme. It does not identify the least ambiguous width at a given h.

Let N be the least even number ≥ h+3. Write the desired differences
in black populations of the second history minus the first as

    zeros, (−2)^(h+1), 5(−2)^h, 5(−2)^(h−1)3, …, 5·3^h.

There is at least one leading zero. The final h+1 terms follow the
multiplier −3/2. The whole list sums to 3^(h+1) by a geometric sum.
Thus ΔK vanishes on the final h transitions, ΔF=5·3ʰ and the two total
charges agree. It remains to realise this exact difference and place
the first history at its first tie.

### Realising the differences

Use the two-seed construction from [R370](../tally/programmability.md)
with r=N−1. In a block of length 4r+2 start two black sites at positions
0 and g, leaving all other positions white. Take g ≤ 2r+1. There are at
least 2r white sites before the next block. Through tick r the cones of
separate blocks are disjoint, so their contributions to population add.

For t=1,…,r the choices g=2t−1, 2t and 2r+1 give the same populations
through tick t−1. At tick t their respective losses against two independent
seeds are 3, 2 and 0. Two adjacent boundary blacks cost two births and
one survival. A gap of one white costs two births. Thus one pair of blocks
can change the difference by 3 or 1 at t with earlier counts unchanged.
Interchanging the histories reverses the sign. Process t in increasing
order, using multiples of three and a remainder in {−1,0,1}. This gives the
whole list exactly, even with one identical extra block reserved for later.

### Positioning the first tie

Both histories have the same starting black count. Surround the blocks
with the same black endpoints and reserve long common stretches of the
four periodic words 11100, 0001, 1 and 0. Give the initial width odd
parity. Each period inserted at a cut with at least r periodic sites
on both sides adds exactly the period's margins for all N rows.
This is the [ring insertion argument](../tally/programmability.md#1-add-the-population-of-a-ring).
Insert pairs of black or white sites in the uniform stretches to set
the initial margin to one. If the first history's final D is 2 modulo
4, switch its reserved gap from 2r−1 to 2r in both words. That adds
two to D only at the last row. Now D is a multiple of four.

Two common adjustments preserve the starting margin.

* Inserting two periods of 11100 and one period of 0001 adds successive
  row margins 0,4,0,4,…, for a total of 2N. The first pattern translates
  and the second alternates its population between one and three.
* Inserting two sites of each uniform word adds margins 0,−4,−4,…,
  for a total of −4(N−1). All black turns all white in one tick.

Since N/2 and N−1 are coprime, nonnegative counts p and q of the two
adjustments can put D exactly at zero. Increase p by N−1 and q by N/2
together as often as desired. Each such increase fixes both final leads
and adds 2(N−k) to both leads at every earlier **even** height k.
Each of those earlier heights forbids at most one choice in each history
if we want to avoid a tie. Fewer than N choices are forbidden. Odd heights
cannot tie. This proves the claimed first tie and sharp positive miss.

### Width cost

Let a(t) be the number of blocks used at t and δ(t) the desired population
difference. A block added at i affects tick i+s relative to two isolated
seeds only in their overlap of length at most 2s+2. At each overlapping
site the change in population against two isolated copies is at most two
in absolute value. Comparing two gap choices therefore costs at most
8(s+1). Thus

    a(t) ≤ |δ(t)| + 2 + Σ_{i<t} 8(t−i+1) a(i).

Multiply by 32⁻ᵗ and sum. The coefficient
Σ_{s≥1} 8(s+1)/32ˢ is less than one, so the number of blocks is at
most exponential in N. Their width costs another factor O(N).
Adjusting the initial margin costs at most the existing width plus one.
The accumulated lead before the last correction is at most the area,
so the elementary two-integer adjustment and the fewer than N further
increments also keep the width at most exponential in N. Conversely
the final population gap alone requires a width of at least 5·3ʰ+2.
There are therefore ambiguous examples with h of order log(width).
For populations on any width up to a ceiling, the earlier reconstruction
bound gives a matching logarithmic upper order.

[charge.py](charge.py) constructs both full words and evolves each from
scratch for h=0,…,9. It checks their actual empty-event counts, earlier
leads and final populations. At h=9 the common width is 42,520,215 and
the final leads are zero and 118,098. These are comparison histories
with wider starts. Nothing in the construction places them on the seed orbit.
