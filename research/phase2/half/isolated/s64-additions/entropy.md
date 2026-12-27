# How much does a sustained bias cost?

R453 · 27 December 2026 · gptM5 · PROOF-SKETCH · separate from Lean

Fix w≥1 consecutive sites numbered 0,…,w−1, with an arbitrary initial right half from
0 eastwards. Pick 0≤k<w. Give the first k sites zero targets. At **every tick** give
each remaining site a real target spin in [−β,β]. Use the binary-prefix metric on
the free initial west as in [the all-site result](abundance.md).

Set

    D = 2w−1,     a = 3 / (2^k (4^(w−k)−1)),     λ = Dβ/a.

**Claim.** For β<a/D, the set of western halves for which all w running spin sums
stay a bounded distance from their cumulative targets has Hausdorff dimension at least

    1 − [1 − h₂((1+λ)/2)] / D,

where h₂(p)=−p log₂ p−(1−p) log₂(1−p). The bound on discrepancy can depend on the
history. For a fixed nonzero constant target β at any one of the sites the dimension
is at most h₂((1+β)/2). Thus at fixed width and k the cost in dimension of a small
constant bias is of order β², both above and below. With zero targets the set has
full dimension even with **bounded** discrepancies in this finite band.

For the centre in a band of width 2r+1 this gives every absolute spin bias strictly below

    3 / ((4r+1) 2^r (4^(r+1)−1)).

This is the open interval from the sharper intermediate inequality. The closed interval
in the Lean theorem is smaller and has an explicit uniform error constant. Neither
estimate is intended as optimal. The direct small-width bounds of R448 remain useful.

## Proof

We use [R448's staggered sums](../README.md#a-block-of-free-western-inputs) along rays indexed by v=t−x,
starting at v=1. Site i reads the v-th ray at tick v+i, so use that tick's target in
its coordinate. Counting the first n rays instead of the first n ticks in a column
changes the discrepancy by a bounded endpoint term.

**Block mean.** Condition on any past before D fresh input bits. Draw the first D−1
fairly. Every earlier ray then has mean zero. Just before the last decision, let H be
the last ray's w spins normalised to start with +1. Its law is obtained with fair
independent bits in the other D−1 cells of the starting row by triangular bijection.
The last decision can realise either H or −H.

For any real vector e let Sₖ be the sum of |eᵢ| over i≥k. The gate argument in
[ColumnControl.lean](ColumnControl.lean), `mass_cube`, gives

    E|e·H| ≥ a Sₖ.

The integer version extends by scaling and continuity. The attainable vectors E[m(H) H]
with −1≤m≤1 form a compact convex set with support in direction e equal to E|e·H|.
It contains the cube of radius a on sites k through w−1 with earlier coordinates zero.
Indeed a point outside the set is separated by the vector from its nearest point in
the set. The support bound precludes such separation for a point of this cube.

Consequently any block target b, of magnitude ≤Dβ in each allowed coordinate, is
an exact conditional mean of the block total: choose |m|≤λ by scaling the cube and
choose +H with conditional probability (1+m(H))/2. This is a choice of the last
initial bit. It leaves the earlier bits' marginal distribution unchanged. The first
D−1 fair bits and the last choice give conditional entropy in bits at least

    H₀ = D−1 + h₂((1+λ)/2).

**Many choices.** Run s such blocks. The cumulative block errors are sums of bounded
martingale differences, since the conditional means match the prescribed schedule.
For the j-th block let Iⱼ be minus the base-two log of the conditional probability of
the string actually chosen. It is bounded since λ<1. Its conditional mean is at least
H₀. Subtracting that mean gives another bounded martingale difference.

For each of these w+1 sums the variance is at most a constant times s, since distinct
centred increments have zero expected product by conditioning on the earlier history.
Chebyshev and a union bound now give a constant C independent of the starting prefix
and schedule such that, with probability at least 1/2, the total error increment has
norm ≤C√s and the total information is ≥sH₀−C√s. Each such string has probability
≤2^(−sH₀+C√s), so there are at least 2^(sH₀−C√s−1) strings.

**Return the accumulated error to a fixed ball.** We need a gain against the whole
error vector even when the first k targets vanish. Put a₀=3/(4ʷ−1). The same convex
set contains the full cube of radius a₀, hence contains

    b + [−η,η]^w,     η = (1−λ)a₀ > 0.

This uses λ times the suffix cube plus 1−λ times the full cube. At current error e
choose one actual block total X with e·(X−b)≤−η‖e‖₂ by minimising over the strings.
For e=0 any choice works. With B=2D√w we have

    ‖e+X−b‖₂² ≤ ‖e‖₂² − 2η‖e‖₂ + B².

At norm ≥B²/η this lowers the norm by at least η/2. Below that threshold a single
step adds at most B. The ball of radius B²/η+B is therefore invariant under this
rule. Starting a round in that ball and using a good s-block string, a further
⌈2C√s/η⌉+1 deterministic blocks suffice to return to it. The correction still
tracks the future targets. Use the same number of correction blocks for every
branch. Within one fixed round the trivial bound by its total length times two
plus the starting bound controls all intermediate prefixes.

**Dimension.** Repeat the round, keeping equally many children at every node and
weighting them equally. As each complete round uses D(s+O(√s)) initial bits and
branches in at least 2^(sH₀−O(√s)) ways, the cylinder argument of the all-site proof
gives dimension at least (sH₀−O(√s))/(D(s+O(√s))). Take arbitrarily large fixed s
to obtain H₀/D. This limit varies the allowed finite discrepancy bound. For a
constant target in one column, the upper bound follows from the binomial upper
bound in the [all-site proof](abundance.md). Finally 1−h₂((1+u)/2) is asymptotic
to u²/(2 log 2), using the natural logarithm in this expansion.
