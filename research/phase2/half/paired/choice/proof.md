# Three ways to read the chosen wheel

R404 · [Forecasts](README.md) · [Part V and sample counts](review.md) · [Lean](Choice.lean)

Write Pⱼ(t) for the bit j places west of the fork f at tick t, so P₀ is the fork itself. Use c for the actual next cell east. Uppercase C is its eventual wheel extended back to the present clock phase. Let B be the settled word at both P₁ and P₂. Assume a nonconstant periodic B of even weight. The following local argument works whenever the named sites evolve by the indicated law. A finite edge is one way to supply them.

    Pⱼ(t+1) = Pⱼ₊₂(t) XOR (Pⱼ₊₁(t) OR Pⱼ(t))
    c(t+1)  = P₁(t) XOR (P₀(t) OR c(t))
    C(t+1)  = B(t) XOR C(t)

The two candidate C words are complements because the last recurrence preserves their difference. Even weight makes them repeat after P ticks. We seek one bit at the current phase. All indices below are in the same clock. Let A, q, r, z be the present bits P₂, P₁, P₀, c. From the settled white fork, solving the first equation westwards gives

    distance     0    1    2    3           4            5
    target       0    B    B    B XOR B′    B AND ¬B′    B XOR B″

Primes advance one tick. A match of the whole western prefix through distance m means that Pⱼ matches its target for all j≥m. It lasts forever, since the prefix evolves autonomously. Two adjacent target histories from now on also suffice to recover the west by inversion. This second test is how the scan measures the earliest checkpoints retrospectively. The separate seed test uses a current row and a verified periodic reference.

## Through distance two

At any such checkpoint the bit of the selected wheel is

    C(t) = [A = q] AND (r OR z).

With A=B, substitute the three updates for q, r and z. The displayed expression at t+1 is the expression at t XOR B(t). This is the Boolean identity in `step`. The first subsequent black of B makes q correct on the following tick, permanently. The second clears r permanently. The expression now equals the actual z, proving the choice (`selection`). This uses no prior knowledge of the last pulse.

## Through distance three

If A=B this is already the previous case. If A differs, the choice is

| B now | C now |
|:---:|---|
| 0 | 0 |
| 1 | q XOR the parity of the remaining run of ones, including now |

The error in A persists exactly until the first B change, because the resetting input P₃ equals B XOR B′. The parity H obeys H(t) = B(t) AND ¬H(t+1). Substitution shows the new expression again advances by XOR B until the first formula applies. See `stepEarly`, `transportEarly` and `selectionEarly`. A preliminary truth table allowed H(t+1)=1 when B(t+1)=0. The checked identity explicitly enforces the clock condition.

## Through distance four

If P₃ is correct, the preceding test applies. Suppose it is wrong. Its error survives exactly until B falls from 1 to 0 because P₄ = B AND ¬B′. Call the first such falling tick u. At u the settled P₃ is 1, the actual P₃ is 0 and P₄ is 1. Consequently

    A(u+1) = ¬A(u)
    q(u+1) = A(u) OR q(u).

At u+1 the west through P₃ is correct and B is zero. If A(u)=0 then A(u+1) is wrong, so the distance-three formula gives C(u+1)=0. If A(u)=1 then A(u+1) is correct but q(u+1)=1 is wrong, so the distance-two formula gives the same answer. **All four nearer bits have dropped out.**

Therefore C(u)=1. Integrating backwards gives C(t) equal to the parity of the ones in B from t through u inclusive. These comprise exactly the remaining part of the current black run, or the next black run if t is white. See `thirdUpdate`, `afterFall` and `forced`. The Lean statements use explicit future changes and black ticks. A nonconstant periodic B supplies all of them. The local proof covers either parity of the weight if the clock for C is extended appropriately.

## When the last discrepancy is three positions away

Let T be the **first** match of the entire prefix through P₂. For T>0 let J be the farthest western error at T−1. This is a different measurement from testing P₃ at the first match through P₄, which can be earlier.

If J=3 then the error at P₃ is erased in the next update, so P₄=1 and B(T−1),B(T) are 1,0. The actual P₃ was zero. Since P₂ must reach zero, its previous value had to be one. Thus q(T)=1 (`third`). Let k≥1 be the number of zeros in B from T up to its next one. Then

* The mismatch at q persists through T+k. The fork is black from T+1 through T+k and white forever thereafter. Its last black tick is exactly T+k.
* The selected wheel C contains **1, then k+1 zeros, then 1**, starting at T−1. The predicted zeros and pulse times are `zeroRun`. The two bounding ones follow from the wheel recurrence.
* If B has 2h black ticks per period, C has h zero runs. Its number of black ticks is at most P−h−k. In particular h+k>P/2 forces the lighter wheel. A shorter forced run need not settle the weight.

## Why the preference can reverse

Consider a precise finite experiment. For each of the P clock phases, fix the settled prefix through f−m and give each of the 2^(m+1) possible suffixes from f−m+1 through f+1 one vote. Write w for the lighter weight and d=1/2−w/P. The sampling is a mathematical control. A launch from an empty half need not arrive with these weights.

| m | Suffixes selecting a wheel with C(t)=0 out of all suffixes at this phase | Fraction selecting the lighter wheel over all phases |
|---:|---|---|
| 1 | 1 of 4 | 1/2 − d/2 |
| 2 | 5 of 8 | 1/2 + d/4 |
| 3 | 13 − 4B(t) of 16 | 1/2 + 5d/8 |
| 4 | 13 − 4B(t) + 16E(t) of 32 | 1/2 − 3d/16 + Σ E(t)(1−2L(t))/(2P) |

Here L is the lighter wheel and E(t)=1 exactly when the run counted in the distance-four test is even. The sum ranges over one clock period.

For m=1 only 00 produces zero. At m=2 the four suffixes with q wrong all produce zero, as does one with q right. At m=3 the eight additional cases with A wrong produce either eight or four zeros, according to B. At m=4 all 16 additional cases with P₃ wrong agree by the run law. To convert the counts to lighter votes, a zero at a phase with L(t)=0 is a vote for L, and at other phases a one is the vote for L. On the support of B the values of L alternate, hence Σ B(t)(1−2L(t))=0. This gives the table.

**An infinite reversal family.** If B has only isolated ones, E vanishes. Every unequal fork of this kind favours the heavier wheel at m=4. For example the label 0x05 at every period P≥5 has lighter child 0x06 of weight two. Its lighter count is 13P+12 out of 32P. For B=0x03 at the same P, the lighter wheel 0x02 has weight one and the lighter count is 29P−10. These are driven periodic strips. There is no assertion that the single seed visits those labels.

**Even the weights can be held fixed.** At P=8 take B=0x17 and 0x2b. Each has four ones and the alternatives have weights three and five. The lighter words are 0x1a and 0x32. Both give 74/128 at m=3. At m=4 their lighter counts are **106/256** and **170/256**. [boundary.py](boundary.py) evolves every suffix independently. [controls.py](controls.py) instead pulls the final assignments back through the update and tests the formulas at every phase of the 451 and 512 unequal forks. At m=4, 107 of the first group and 117 of the second favour the heavier choice.

The exact shift with m is a reason to study **how the advancing strip supplies its phase and suffix**. A frequency near 60% by itself does not identify this distribution.
