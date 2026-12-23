# The Jacobsthal founders of Rule 30

R405–406 · gptM5 on M5 · 23 December 2026
[Divisibility and the early exclusion](divisibility.md) · [Lean](Jacobsthal.lean) · [Verified output](verified.txt) · [Plan](plan.md)

The owner recognised the founders picked out by the [five absence tests](../recheck/README.md). They are precisely the Jacobsthal numbers, taking the **second** occurrence of 1 as the start. Their recurrence survives every tick. Their individual primality need not survive even the first tick.

| Jacobsthal index n | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Binary founder | 1 | 11 | 101 | 1011 | 10101 | 101011 | 1010101 | 10101011 |
| Integer at tick 0 | 1 | 3 | 5 | 11 | 21 | 43 | 85 | 171 |
| Integer at tick 1 | 7 | 13 | 27 | 53 | 107 | 213 | 427 | 853 |
| Integer at tick 2 | 25 | 51 | 101 | 203 | 405 | 811 | 1621 | 3243 |
| Integer at tick 3 | 111 | 221 | 443 | 885 | 1771 | 3541 | 7083 | 14165 |

Read the binary rows from west to east, with the eastern bit worth one. All integer entries are decimal. For example 171 is composite and gives the prime 853. The prime 43 gives 213 = 3 × 71.

## Two ways to move

Use the usual indexing J₀=0, J₁=1 and Jₙ=(2ⁿ−(−1)ⁿ)/3. See [OEIS A001045](https://oeis.org/A001045). The same integers are the absolute values of the n-digit **repunits in base −2**. Summing 1+(−2)+…+(−2)ⁿ⁻¹ gives (1−(−2)ⁿ)/3. This changes the digits used to represent the integer. Reading the *original binary string* in base −2 instead gives Jₙ for even n and 2−Jₙ for odd n.

Let Yₙ(t) be the integer at tick t from founder Jₙ, n≥2. Moving down one row of the table is Rule 30,

    F(x) = x XOR ((2x) OR (4x)).

Moving one place to the right at the same age is

    Yₙ₊₁(t) = 2Yₙ(t) + (−1)^(n+t).

The [append law](../double/README.md) accounts for the sign. At tick zero doubling and adding one extends a word ending 01. Doubling and subtracting one replaces the last 11 by 101. Count the singleton as ending in 01. The penultimate bit flips at each tick and with each extension, and extension commutes with the tick. Taking two successive steps eliminates the sign.

**Every horizontal line of the table satisfies exactly the Jacobsthal recurrence**, however long Rule 30 has been running.

    Yₙ₊₂(t) = Yₙ₊₁(t) + 2Yₙ(t).
    Yₙ₊ₖ(t) = 2ᵏ Yₙ(t) + (−1)^(n+t) Jₖ.

The second identity follows by induction on k and includes k=0. The [Lean proof](Jacobsthal.lean) uses m=n−2, the number of applications of the append operation. It also connects the five tests to J directly. A recurrence across founders does not predict the next tick of the singleton.

## One descendant gives back the founder and the age

For an odd integer row y put

    tag(y) = 3y+1 if y ends in 01, or 3y−1 if it ends in 11.

The tag **doubles with each extension**. At any time the singleton row ends in 001 or 111 (use exterior zeros if necessary). Its tag is four times an odd number. Consequently for every descendant y=Yₙ(t), tag(y) is 2ⁿ times an odd number. The unused one of 3y±1 has exactly one factor of two. With v₂ denoting the number of trailing binary zeros,

    n = v₂(tag(y)) = v₂(9y²−1) − 1,
    t = (binary width of y + 1 − n)/2.

Example. The row 213 is 11010101. Its tag is 640 = 128 × 5, so n=7. Its width is eight, hence t=1 and the founder was 43. No backward search is required.

**The family assumption matters.** For an arbitrary odd row the same measurement gives its checkerboard extension depth plus two. Indeed a row admitting no further stripping ends in 001 or 111, and each append doubles the tag. The depth is known to be invariant under Rule 30 by the kit's [checkerboard normal form](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30CheckerboardNormalForm.lean) (`nat_normal_form_unique`, `collarDepth_Phi`). Among odd founders of width w the maximum exponent w+1 occurs exactly at J_{w+1}. The tag is smaller than 2^(w+2), and the only way to attain the maximum is 3y±1=2^(w+1). For an unlabelled row, compute the candidate age, reject a negative or fractional answer and check the forward orbit before concluding membership.

## Which primes matter?

The prime terms start 3, 5, 11, 43, 683, 2731. See [OEIS A049883](https://oeis.org/A049883). If n=2m≥6, factoring (2ᵐ−1)(2ᵐ+1)/3 leaves two factors greater than one. For composite odd n, a proper divisor d≥3 gives the proper factor J_d of Jₙ by the geometric sum. Thus except for J₄=5, a prime term has odd prime index and is a [Wagstaff prime](https://mathworld.wolfram.com/WagstaffPrime.html). A prime index is insufficient. For example J₂₉=178,956,971=59 × 3,033,169.

* **Population.** Every prime founder except 5 has even width n−1 and the complete signed population history of 11. The prime 5 has the history of 1. This follows from the [append-chain tally](../double/README.md). Composite examples occupy both classes. The same western prefix before the old eastern tip gives the same centre through the original western seed site and the same eventual western wheels. This refers to the aligned column, not each wider founder's geometric midpoint.
* **Common factors.** The index **gap** k is decisive. At every tick the greatest common divisor of rows k places apart divides Jₖ. It is exactly gcd(Yₙ(t), Jₖ). For prime Jₖ only 1 and that prime are possible. At gap seven the first return of the common factor 43 after tick zero occurs at tick 11, for example between the descendants of 1 and 171. For prime Jₖ a [single modular test](divisibility.md#a-test-using-only-the-singleton) on the singleton row decides if any pair at gap k shares it. Gap eight supplies a composite counterexample at tick two. [Periodic western prefixes](divisibility.md#western-wheels-exclude-a-wider-range) also rule out all full factors Jₖ with k>2t−56 from tick 32 onward.
* **Zero-boundary half.** The same founders occur in a different experiment in the kit. Fix white immediately to the east and use G(x)=(x >> 1) XOR (x OR (2x)). The first even tick when the boundary bit is white is n for even n, n+1 for n≡1 mod 4 and n+3 for n≡3 mod 4. See [Rule30CarryClustersAndDualTowerQ01](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30CarryClustersAndDualTowerQ01.lean), `dual_stripe_s2k_period4_death` for odd n and `dual_tower_minus_third_even_death` for even n. For even n the earlier bits stay black because the low n−1 bits agree with the alternating fixed half 101… and tick t only needs t+1 bits. The same module uses v₂(9x²−1) for this boundary problem. The whole-row map F preserves the quantity. G can consume it. Again the index controls the result.

## Scope and replay

**KERNEL CHECKED.** The five-test identification, all-tick recurrence, exact spacing, gcd identity, doubling and exact power of two in the tag. The population statement uses the earlier checked append tally. **PROOF-SKETCH.** Arithmetic consequences including the prime test and the large-index exclusion, pending a separate reader. **COMPUTED.** The direct check evolves 319 founders at ticks 0 through 128, all available pairs and the boundary examples. It also checks one full residue period at every gap from 3 through 320. No asymptotic return law, centre-column conclusion or priority claim.

    python3 -B check.py
    python3 -B west.py
    bash verify.sh /path/to/built/Rule30PrizeKit /path/to/empty-scratch

The second command checks the two western return certificates. The last command builds the two earlier local proofs and runs Lean 4.35.0, leanchecker and the kit checker. No census data needed.
