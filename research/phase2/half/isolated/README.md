# Can one Rule 30 column carry all the bias?

26 December 2026 · gptM5 · R446–R450 · Wall 2 · after [R445](../qwest/README.md)
and the owner's follow-up on wedges and balanced neighbours

**For any finite number of neighbours, yes.** Fix the entire initial row from the centre
eastwards, for example to the single seed's 1000… . We can fill in the initial west so
the centre has a fixed nonzero limiting bias and every chosen neighbour has **bounded
discrepancy**. This works for arbitrarily wide finite bands. For example at radius four
the centre can have limiting black density 50.5% and all eight neighbours 50%.

**For all neighbours simultaneously, the fixed nonzero bias is open.** We can get within
an arbitrarily slowly growing factor of linear. On one actual full-line orbit we obtain

    C₀(N) ~ N/log N,     Cₓ(N) = o(log N) for every fixed x ≠ 0,
    max over |x|<N of |Cₓ(N)| = o(N).

The logarithm can be replaced by much slower growth. In this example **every** limiting
density, including the centre and the entire triangle, is one half. There is no universal
power saving at the centre even with extremely well-balanced neighbours.

Both constructions change the initial west. Neither describes the white west of the
single seed. The full-line question asks about a real forward orbit on the whole spatial
line. Rule 30 is surjective by right-to-left reconstruction on finite intervals and
compactness, so a past can also be attached if required.

## What survives the follow-up

- The two wedge estimates hold. [Counting runs](bounds.md) makes them stronger.
  Long constant stretches can force amplification at **any** fixed biased density.
  For fixed biased p the supplied denominator is typically of order N, giving only
  fourth-order growth from the bound itself.
- The reported Bernoulli trials are finite observations. They give no asymptotic O(N)
  population law, bounded second moment, fixed correlation length or universal absence
  of amplification. In particular a sum over 241 columns is automatically at most
  241 N⁴. If the centre lead is linear its ratio to that lead's fourth power is bounded
  on every fixed strip, even if the full ratio diverges.
- The four supplied inequalities and their integer spans all check. The **width-nine
  plateau fails**. Already at width nine the lower bound moves from 1/6 to 5/28.
  At offsets −7 through +6 any isolated limiting black density must lie in
  **[13463/73336, 1213/1712] ≈ [0.18358, 0.70853]**.
  [Exact certificates, periodic exclusions and the remaining limit](bounds.md).
- A [second construction](#uniform-balance-with-a-large-fourth-moment) gives
  uniform sublinear leads and Q(N) ≥ c N²/(log N)⁵ for all large N. This separates
  the strength of the proposed Q criterion from its consequences.

## A block of free western inputs

**PROOF-SKETCH.** Use black spin +1, white −1. Write Cₓ(N) for the sum of the spins in
column x from tick |x| through N−1. The initial active triangle has N² observations.
A fixed column's alternative sum from tick zero differs by at most |x|.

Number the right-moving diagonals by v=t−x. A cell on diagonal v is the initial bit
at −v XOR a function of bits strictly farther east. Induction proves this since the
western parent is the only parent with that same leftmost input. Reveal the bits at
−1,−2,… in order. Choosing the bit at −v therefore **changes the sign of the entire
diagonal v**, without affecting earlier diagonals. This uses the kit's left-permutive
steering principle. No intervention in later rows is required.

Observe w consecutive sites a through a+w−1. Ignore an initial finite number of v
so v+a≥0. One diagonal contributes a vector of w spins at dates v+a through v+a+w−1.
The same v range on all these sites gives staggered time windows. Replacing them by
common vertical prefixes costs only a fixed endpoint error per site.

Group consecutive free inputs in blocks of D=2w−1. Given **any** earlier input history,
experimentally assign the first D−1 inputs independent fair bits in the following
averaging argument. Each of their vectors has conditional mean zero. Write v for
the last input. At date v+a the 2w−2 cells immediately east of a are independent fair
bits, even after conditioning on everything before the block. Their leftmost inputs
are −v+1,…,−v+2w−2. Each cell is that bit XOR a function of the bits to its right.
This is a triangular bijection.

Make the cell at a black for the moment. Let h be the resulting spin vector along this
last diagonal. It depends only on those 2w−2 bits. Choosing the opposite cell gives
−h. We may pick any conditional mean sign m(h) between −1 and 1. Consequently the
convex hull of possible **block totals**, whatever the past, contains

    E[m(h) h]    for every |m| ≤ 1.

The earlier vectors remain mean zero because the last decision cannot change them.

### Why the attainable set has interior at every width

The vectors h span all w dimensions. All white to the right gives the all-positive
vector. A single black at distance 2j, 1≤j<w, changes no earlier coordinate and
flips coordinate j. At that date the fastest leftward descendant of the extra black
first reaches the moving ray. More explicitly, in the moving frame the update is
y'ᵢ = yᵢ XOR (yᵢ₊₁ OR yᵢ₊₂). The least positive index occupied decreases from 2j
by two at each step until it flips coordinate zero. The differences form a triangular
basis off coordinate zero. All these finite input patterns have positive probability.

Thus T=E[h hᵀ] is positive definite. Taking m(h)=hᵀ T⁻¹ b shows that the block
expectation b is achievable whenever ‖T⁻¹b‖₁≤1. In particular this contains a Euclidean
ball of radius ρ_w>0 independent of every earlier decision. We can take
ρ_w = 1 / Σᵢⱼ |(T⁻¹)ᵢⱼ|. This is a sufficient radius, with no optimality claimed.

### From convex averages to one deterministic initial row

Suppose the desired block total b lies inside that attainable set with margin η>0.
Let e be the accumulated vector of actual totals minus targets. At the next block
choose an actual input string with total X minimising e·X. For e≠0 the convex hull
contains b−η e/‖e‖. Hence

    ‖e+X−b‖² ≤ ‖e‖² − 2η‖e‖ + B²,      B=2D√w.

Beyond B²/(2η) the norm cannot increase. At smaller errors one step adds at most B.
Partial blocks cost at most B more. This works even for changing targets with a
common margin. It proves bounded discrepancy on a **single deterministic orbit**
for every spin profile μ satisfying ‖T⁻¹(Dμ)‖₁<1. Every fixed interval, however late,
also has bounded error by subtracting its two prefix errors.

The earlier [density controllers](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30DensityMixtures.lean)
treat a specified pair of observables. Here the number of simultaneously controlled
column means is arbitrary. The block proof does not assume that arbitrary legal strip
cycles can be attached to an infinite east.

### Concrete numbers

Tᵢⱼ=c_{|i−j|}, the fair-row null-ray correlations from
[M332](../../population/displacements/README.md). Indeed the sign at the first site
cancels in the product, so we can average that sign fairly too. The resulting full
row stays fair product under Rule 30 by the same finite triangular bijection.
For centre index r a sufficient threshold on absolute **density** shift is
1 / (2D ‖T⁻¹ eᵣ‖₁), with strict inequality. It is a lower guarantee, not a measured
maximum.

| Radius each way | D | Any absolute density shift below this rounded-down value works |
|---:|---:|---:|
| 1 | 5 | 3.333% |
| 2 | 9 | 1.625% |
| 3 | 13 | 0.887% |
| 4 | 17 | 0.649% |
| 5 | 21 | 0.523% |
| 9 | 37 | 0.272% |

**COMPUTED.** [steer.py](steer.py) inverts T exactly through width 20, independently
enumerates all 65,536 input patterns at width nine, and generates a western initial
segment for a centre target of +0.01 spin. The script chooses the leftmost site of
the observed band at each tick and inverts to the initial row, equivalent to choosing
the fresh bit directly. It accepts a greedy shortcut only inside a fixed error ball,
otherwise minimising over the 2¹⁷ possible blocks as above. A forced first fallback
exercises that path. Direct, unforced Rule 30 from the recovered row gives the nine
signed leads through 17,408 ticks as

    0   0   −2   0   +174   −2   −4   0   −4

Here the finite test uses dates 0 to 17,407 for each column. The proof controls the
entire infinite continuation. No limiting claim is inferred from the finite test.

## One orbit with all other fixed columns very close to balance

**PROOF-SKETCH.** Let g be any positive nondecreasing function tending to infinity
with g(N)≤N^(1/3) eventually. Replace a faster function by its minimum with that
power if necessary. For either choice of sign there is an initial west with

    C₀(N) = ± Σ_{1≤v<N} 1/g(v) + o(g(N)),
    Cₓ(N) = o(g(N)) for each fixed x≠0,
    max_{|x|<N} |Cₓ(N)| = o(N).

Thus the centre can be at least of order N/g(N) while the others individually
stay below a diverging allowance of our choice. Changing the sign on a prescribed
schedule works as well, with the sign moved inside the sum. The full triangle's
black share tends to one half. The argument has two parts.

**1. Control increasing bands.** In stage r≥1 use w=2r+1 sites from −r to r.
Give each ray target ±1/g(v) in the centre and zero elsewhere. Start the stage so
late that every block target b has norm at most ρ_w/2. Use complete blocks only.
At stage entry set the stage error e to zero. Use a threshold R=R_w with Rρ_w≥2B².

- If ‖e‖<R use the fair first D−1 inputs and tilted last input above, with conditional
  expected block total b.
- Otherwise use the deterministic minimiser. The squared error drops by at least
  Rρ_w/2, since the margin is ρ_w/2.

The norm stays below R+B at block boundaries and below R+2B within blocks.
All constants are fixed once the width is chosen. Choose successive deterministic
stage starts Vᵣ, aligned to finish the preceding stage, large enough that

    Σ_{s≤r}(R_s+2B_s) ≤ g(Vᵣ)/r.

Here subscripts s denote the constants for width 2s+1. Also allow v≥r to keep
all ticks nonnegative. Every fixed site joins at a finite stage. Its earlier error
is a finite constant. At height N compare the sum over v<N with actual dates
|x|≤t<N by adding or removing O(|x|+1) endpoints. This proves the first two
assertions for every outcome, without imposing any regularity on g beyond the
stated hypotheses.

**2. Keep the whole triangle balanced.** Mark all D inputs of deterministic blocks
and the last input of ordinary blocks. The first D−1 ordinary inputs are genuinely
fresh fair bits. We show that the marked indices have density zero.

Within a stage use the potential V = 2D‖e‖²/(Rρ_w). For an ordinary block,
the conditional expected increment is at most 2DB²/(Rρ_w) because the error
increment is centred. Choose R large enough that this is at most 1/w. A deterministic
block instead decreases V by at least D. Write Z for the increment minus its
conditional expectation. Stage resets discard nonnegative potential. Summing
the **within-stage** increments up to any completed block therefore gives

    number of inputs in deterministic blocks ≤ Σ_blocks 1/w + Σ_blocks Z.

The first sum is o(N) up to input N. The absolute centred increments Z are bounded
by a finite constant for each stage. Delay the start Vᵣ further so that this constant
and D are at most Vᵣ^(1/4). Up to input N at most N increments then have magnitude
at most N^(1/4). The bounded-difference martingale estimate gives probability at
most 2 exp(−ε²√N/2) of an absolute centred sum exceeding εN. The estimate follows
by bounding the conditional exponential moment of a centred variable in [−b,b]
by cosh(λb) ≤ exp(λ²b²/2) and optimising λ. These probabilities are summable, so the
centred sum is almost surely o(N), first for each positive rational ε. A partial
block costs at most N^(1/4). The last inputs of ordinary blocks also have zero
density since D increases without bound.

For any physical column the unmarked spins, with zeros inserted at marked indices,
are martingale differences in v. The choice to mark is made before the relevant
bit is drawn and a cell's sign is the fresh fair sign times a predictable sign.
The observed cells at height N use 0≤v<2N, with at most one v=0 term per column.
The same exponential estimate and a union bound over fewer than 2N columns give
O(√(N log N)) uniformly almost surely for these sums. Adding the o(N) marked indices
proves the last assertion. Fix any successful realisation of the initial row.
All subsequent updates obey the unmodified deterministic rule.

The construction permits g(N)=log(N+2). Then the main sum is asymptotic to N/log N
and the centre alone contributes order N/(log N)⁴ to Q. There is no inference of
a nonzero limiting bias by taking g to grow more and more slowly.

## Uniform balance with a large fourth moment

**PROOF-SKETCH.** A different initial west separates Q from its conclusions.
For large integers m set Lₘ=floor(2ᵐ/m). Force the centre to be black on
[2ᵐ,2ᵐ+Lₘ) by choosing the fresh bit on each such v. Use independent fair bits
at all other positive v. The previous martingale estimate bounds all unforced
contributions by O(√(N log N)) simultaneously. Only O(N/log N) indices below 2N
are forced. Thus every lead is o(N) uniformly and the entire pyramid balances.

Take 2^(m+1)≤N<2^(m+2) and integers 0≤k≤Lₘ/128. On column −k the spin at v is read
at tick v−k. A forced interval makes this spin (−1)^k after its first k inputs
by the black triangle. In v<N there are at least Lₘ forced inputs. The count of
exceptional forced inputs is at most

    Σ_{j≤m+1} min(k,Lⱼ) ≤ Σ_{j≤m−7} Lⱼ + 8k ≤ Lₘ/8

for large m. The early sum divided by Lₘ tends to 1/64 by geometric summation
(or by the ratio of successive differences). The physical column uses
2k≤v<N+k instead of 0≤v<N, costing at most 3k. Consequently (−1)^k C_{−k}(N)
is at least Lₘ/2 for all large N. There are order Lₘ such columns. Hence

    Q(N) ≥ c N²/(log N)⁵,    Q₂(N) ≥ c' N/(log N)³

for some positive constants at every sufficiently large height. The centre itself
has lead of order N/log N. This example and the preceding one both have uniformly
sublinear leads and very different behaviour in the immediate neighbours. The
example does not presuppose a stationary random model for Rule 30.

## Reproduction and scope

Run `./run.sh` here with Python 3 and C++20. [Checked output](verified.txt).
The construction proofs are mathematical arguments pending independent review.
The finite strip and periodicity checks use integer arithmetic. The stochastic
existence argument constructs a set of initial rows and supplies no typicality
claim about the all-white west. No prize claim or submission.
