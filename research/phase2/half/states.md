# What balance hides in Rule 30

[One half](README.md) · [The spacing study](../population/spacing/README.md) · [Checks](checks.md)

## The owner's sequence is an exact extremum

Consider any binary word of length N=2x−1, x≥2. Pick two different sites uniformly. Write B and W for the counts, M=B−W for the margin. The probability of different colours is

$$\frac{2BW}{N(N-1)}
=\frac{x}{2x-1}-\frac{M^2-1}{2N(N-1)}.$$

Since M is odd, **the unique maximum value is x/(2x−1)**. Every arrangement in which either colour wins by one attains it. The perfect alternating row is one such arrangement among many.

To see the same number geometrically, rotate a copy of the word by k places, count the differing sites Dₖ and average over all N−1 nonzero shifts. Each ordered pair of distinct sites is compared once. Thus the mean of Dₖ/N is exactly the probability above. Rotations are measurements. We specify separately when Rule 30 itself wraps around.

| Row | Numbers of differing cells at shifts 1 through 6 | Average fraction |
|---|---|---:|
| 1010101 | 6, 2, 4, 4, 2, 6 | 4/7 |
| 1100011 | 2, 4, 6, 6, 4, 2 | 4/7 |
| 1100101 | 4, 4, 4, 4, 4, 4 | 4/7 |

There is a sharp change if the same site may be sampled twice. The probability becomes 2BW/N², whose maximum on odd N is (1−1/N²)/2, just **below** half. Sampling without replacement places the maximum just **above** half. Both converge to the same answer.

Colouring with q colours gives (N²−Σnᵢ²)/(N(N−1)). Moving one site from a largest class to a smallest improves this until the sizes differ by at most one. The limit is 1−1/q. The graph joining unlike pairs is the complete multipartite example in [Mantel's and Turán's theorems](https://www.ias.edu/sites/default/files/LectureNotes_0.pdf#page=5).

### One more occurrence in the birth calculation

Take uniformly shuffled rows of width 2t+1 with t+1 black cells and black endpoints, t≥2. Their t successive gaps are uniformly distributed over ordered lists of nonnegative integers summing to t. For a particular gap g, reserving one white or two whites and counting the remaining possibilities gives

$$\Pr(g\ge1)=\frac{t}{2t-1},\qquad
\Pr(g\ge2)=\frac{t}{2(2t-1)}.$$

The next gain is 2 plus twice the number of gaps of length at least two, less the number of zero gaps. Its expectation is **2+t/(2t−1)**. No independence between gaps is needed. The same rational expression therefore describes both a drawing probability and the extra gain of a shuffled row above the gain of the alternating one. A new uniform shuffle at each width would be a different process from the seed orbit.

## Even every pair can miss the decisive information

These two words are periodic initial backgrounds. Read the last cell as adjoining the first.

```text
A    1001001010011110       8 black
B    1011011010000110       8 black

A′   1111111011110000      11 black
B′   1010010011001100       7 black
```

For every distance d around the ring the number of black pairs d apart is identical in A and B. Given the common population, this also fixes all the 01, 10 and 00 counts at each d. The whole list of mismatches at shifts 1 through 15 is shared.

    10  8  6  12  6  8  12  4  12  8  6  12  6  8  10

[TwoPoint.lean](TwoPoint.lean) verifies the initial populations, every black-pair count and the one-step result using the kit's actual rule. Equal pair correlations are known as homometry. The broader phenomenon occurs in reconstructing a structure from its diffraction data. [Grimm and Baake](https://arxiv.org/abs/0808.0094)

The missing information is concrete. Write C₁ and C₂ for counts of black pairs one and two sites apart and T for the count of 111. The population update is

$$B'=3B-3C_1-2C_2+2T.$$

Indeed there are B−C₁ black runs and C₂−T isolated whites, so this follows from the birth census. The formula also holds with a white exterior and the enlarged child footprint. Here T is two in A and zero in B.

**COMPUTED.** Under repeated ring updates A enters a cycle of length 6,016 after 11 ticks. Every column is black on 3,040 dates per cycle, giving 95/188. B enters a cycle of length 40 after 25 ticks. Every column is black on 20 dates per cycle, giving precisely 1/2. Two independent computations checked each orbit up to the first repeated state. These examples begin with equal spatial statistics and give different exact limiting temporal frequencies. Neither initial state is the single seed.

### The effect survives a white exterior

Drop the final zero of each word to form length-15 blocks. Make k copies separated by single zeros and use white space beyond the two black ends. Each parent has 8k black cells and 8k−1 white cells. For every ordinary distance, even without wrapping, the number of black pairs agrees.

For proof represent the black sites by a polynomial P with coefficient 1 at each black position, indexed from zero. Put Q=1+z²+z³+z⁴+z⁵+z⁶+z⁷+z⁸. The two blocks have polynomials Q(1−z²+z⁶) and Q(1−z⁴+z⁶). The factors in parentheses are reversals, so P(z)P(1/z) is the same. Its coefficients count pairs by displacement. Repetition multiplies both polynomials by 1+z¹⁶+…+z¹⁶⁽ᵏ⁻¹⁾.

The k copies have respectively 2k and zero triples 111. Both have C₁=3k and C₂=4k−1. The two child counts are therefore **11k+2 and 7k+2** out of 16k+1. The limiting shares, as the initial blocks get longer, are 11/16 and 7/16. This is a difference of one quarter after a single update. Black-pair counts on a finite line alone do not specify the endpoint corrections for arbitrary other pair types.

### A sharp bound for rings of length 4k

**PROOF-SKETCH.** Among two binary rings of length 4k with the same population and the same black-pair counts at every distance, the largest possible difference between the two child populations is **2k−2**.

In the two tables of eight parent triples all two-bit marginals agree. Subtract the tables. Summing over either value of any one bit gives zero at each fixed setting of the other two. Flipping any bit therefore negates an entry. The eight differences alternate between d and −d, with |d| the difference in T. Four entries of one table must be at least |d|, so |d|≤k.

Equality forces one table to be supported entirely on triples of one parity, with k of each. In a single cyclic string with fixed triple parity, subtracting the parities of adjacent triples gives xᵢ=xᵢ₊₃. A period dividing three cannot exhibit four different triples. Thus |d|≤k−1, and the population identity gives the bound.

For attainment take k zeros followed by k repeats of 011, and compare it with its colour complement. Both are balanced and have identical cyclic pair counts. There are k black runs in each, and respectively k−1 and zero isolated whites. Their child counts are k+2 and 3k. The gap in shares tends to half. This construction uses only comparison backgrounds.

## Half on an input ensemble

A deterministic question about one finite light cone has another strong constraint. Let each of its input bits be independent with probability p of black. For **any** Boolean function of a fixed positive number n of these bits, exact fairness of the output forces p=1/2 if p is rational.

For 0<p<1 let z=p/(1−p). Divide the signed output expectation by (1−p)ⁿ. The result is a polynomial in z with integer coefficients and constant and leading coefficients ±1, contributed by the two constant inputs. The rational root theorem allows just 1 as a positive rational root. Inputs p=0 or 1 are deterministic. An unbounded stopping rule evades this constraint. Read successive pairs until the first unequal pair and output its first bit. See the [fixed-length simulation problem](https://www.cut-the-knot.org/Probability/SimulatingProbabilities.shtml).

For Rule 30 there is a particularly useful irrational exception. The one-tick black probability is

$$f(p)=3p-5p^2+2p^3,\qquad 1-2f(p)=(1-2p)(2(1-p)^2-1).$$

At p=1−1/√2, about 29.29%, the OR of the two eastern inputs is fair. The output is exactly half black. Yet the probability of adjacent black children is 2p(1−p)²=p, greater than 1/4. The next tick has black probability √2−1, about 41.42%. The [direct cone check](check.py) uses exact arithmetic in the field generated by √2. One cannot iterate f as though the children were independent. The only product input parameter giving half at **both** first and second ticks is 1/2.

## Reading M332

The two requested arguments in [the displacement study](../population/displacements/README.md) hold with the following precision about the window and the conservation law.

**Correlation.** Work on the infinite line with independent fair initial bits. At time k the spin at site j is the initial spin at j−k multiplied by a sign determined by sites strictly east of j−k. It is uncorrelated with every single initial spin except that one. A fair product row remains a fair product row because any requested finite block can be solved from east to west, using a fresh fair western input for each site. In particular the variance of a sum of n spins is n at both dates.

Write c(k) for the correlation along the travelling western input. For finite sets I initially and J later the exact correlation between the two population counts is

$$\frac{|I\cap(J-k)|}{\sqrt{|I||J|}}c(k).$$

The overlap factor is 1 for matched windows moving east by k. It is max(0,1−k/n) for a fixed interval of width n. Thus for fixed k the wide-window statement is a limit. Differentiating the expectation under product spin weights at mean zero gives a sum of single-site correlations, leaving precisely c(k). Changing from spin mean to black density on both axes cancels the two conversion factors. This proves the response statement. See [Rule30WalshFourier](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30WalshFourier.lean) and [Rule30BiasContraction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30BiasContraction.lean).

**Wording correction.** The inherited term in E′=−E−K changes sign. The full excess can keep its sign. The one-extra-white dates t=1,799 and 1,800 have E=−1 both times. The one-tick response c(1)=−1/2 is exact in the fair ensemble. Its measured resemblance on part of the seed is important evidence, with no deduction of the seed limit.

## What can be conserved?

**Second reading of M332.** Suppose a fixed-width integer score summed over each cyclic row reverses sign at every tick for all rows. It is conserved by two steps. Each closed walk of overlapping input words is a periodic string read around the walk, so the hypothesis supplies precisely the cyclic conservation needed in [Rule30IterateConservation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30IterateConservation.lean). The kit's classification makes the score on a window a constant plus the difference of a function of its suffix and the same function of its prefix. Those differences cancel on the ring. Reversal forces the remaining constant to vanish. The local score may be nonzero even though its sum vanishes.

**Extension to finite rows in vacuum.** Require the all-white window to score zero. Sum over the entire line for each finitely supported configuration. Suppose this sum is conserved or sign-reversed after one fixed positive number S of steps for every finite initial row. In fact it suffices that for each fixed word w the error on k repeats of w, padded with white outside, is o(k).

The sum before and after evolution differs from k times the corresponding cyclic sum by a bounded amount. Only windows within the fixed interaction distance of the two ends can differ. Divide by k and let k grow. This gives the exact cyclic identity for w. As w was arbitrary, apply the kit classification at S, or at 2S in the reversal case. The all-white window sets the constant to zero. On the infinite line the two tails have the same all-white boundary value and cancel. The total charge vanishes identically.

This restriction applies to fixed-width additive scores tested on all these inputs. It does not exclude a law that holds only on the single seed, a nonlocal charge, or a charge associated with different boundary states.
