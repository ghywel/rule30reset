# Residues, harmonics and autocorrelations

Companion to [the joint count](README.md). The starting point was the owner's Direction 2
report on harmonic cuts and the lag-two drift. Credit the report for the mod-4 split, the
black-diagonal idea and the pair transport. Below, **Lean** indicates the checked identities
in [WesternPairs](WesternPairs.lean) or [ClockWords](ClockWords.lean). The ensuing hand
arguments are **PROOF-SKETCH** pending an independent read.

## 1. A single spin on an arithmetic progression

Let Wⱼ(u) be the spin at (u,j−u). Indices are absolute. For a wheel counted from e, add e
to its kit index. Suppose J stays white and σ = Wⱼ₊₁ reverses after p ticks, p positive and
even. Put α = J−c. By the kit's `rest_eq`, the boundary R in s(t,c) = R(t)+2E(t) is

$$
R(\alpha+2m)=-(-1)^m,\qquad
R(\alpha+2m+1)=(-1)^m\sigma(\alpha+m+1).
$$

Here E is the signed ray count `eastDefect`. All window statements start late enough to land
after settling and within the past. A fixed startup contributes a bounded prefix.

**Dyadic p.** Each row gives a bound on the absolute sum of R on an arbitrary finite
interval of *selected* ticks in one residue modulo M. Write d=M/2 for even M.

| Modulus | White landing parity | Other landing parity |
|---|---|---|
| M odd | The two alternate. Their combined bound is p+1. | Same progression |
| M ≡ 2 mod 4 | ≤ 1 | ≤ p |
| 4 divides M, 4p does not | Frozen at +1 or −1 per tick | ≤ p/gcd(p,d) |
| 4p divides M | Frozen | Frozen |

For odd M, separate the two parities. Each advances m by M. The white signs alternate,
and the other signs reverse after p samples on their branch. For even M, one parity is fixed.
The white signs alternate if d is odd and are constant otherwise. The second branch has
antiperiod p in m. When 2p does not divide d, put g=gcd(p,d). The stride d/g is odd and
the branch reverses after p/g samples. An antiperiod h bounds *all* window sums by h,
by removing full cycles and using the shorter of a remainder and its complement.
For example with p=16 and M=8 the bound is 4 on the second parity.

**General even clocks.** Write p = 2ᵉq with q odd. The same proof works whenever
2^(e+2) does not divide M. In the remaining case the other branch has a sampled period
of odd length ℓ=2p/gcd(2p,d). Its mean cannot vanish, since an odd sum of signs is nonzero.
Its absolute value is at least 1/ℓ and ℓ=1 gives freezing. In this generality resonance
need not mean freezing. For the settled seed one can use dyadic clocks.

**Harmonic form.** For dyadic p the exact nonzero frequencies of R, in cycles per tick,
are ±1/4 and b/(4p) for every odd b modulo 4p. The white parity gives just ±1/4. On the
other parity, advancing t by 2p reverses the sign, so only odd b survive. None can vanish.
Indeed at odd b its transform is a nonzero phase times twice a polynomial with p coefficients
±1 evaluated at a primitive 2p-th root. That root has degree p since xᵖ+1 is irreducible
(translate by one and apply Eisenstein at 2). The two supports are disjoint. A periodic
character cancels precisely off these frequencies. For a general periodic weight, compute
the sum of products of coefficients at opposite frequencies, equivalently average the
weighted boundary over the common period. Vanishing of this scalar is necessary and sufficient
for bounded sums. Different resonant coefficients of a general weight can cancel each other.

In particular, both the ordinary and alternating one-spin sums have boundary ≤ p+1.
If an individual selected subsequence has mean spin zero and R freezes at ρ there, its
required mean E is −ρ/2 **per selected tick**, or −ρ/(2M) when divided by elapsed time.
The centre's ordinary balance alone does not imply this hypothesis. Removing the two
quarter frequencies from a test leaves the balanced periodic word 0011 invisible.

For any proposed period M choose dyadic p with 4p not dividing M. Under eventual periodicity
all M phase means of E exist. On each phase with cancelling R they must be exactly +1/2 or
−1/2. This holds on at least half the phases, hence the average of their squares over **all**
M phases is at least 1/8, rising to 1/4 when 4 does not divide M. The two-spin construction
below removes the exceptional phases.

## 2. A sharp two-spin rule without a clock

Write bⱼ(u) for a bit on moving diagonal j. Rule 30 gives

$$
b_j(u+1)=b_{j-2}(u)\mathbin{\mathrm{xor}}(b_{j-1}(u)\lor b_j(u)).
$$

If B stays black from S onward, then B−2 stays white and the reading at B+1 one tick
later is the complement of the reading at B−1. Write σ=Wᵦ₋₁. These facts require no other
settling hypothesis. In fact **any** σ is possible on a full-line initial row. Prescribe the
two diagonals B and B−1, solve the equation successively for the bit two to the west and take
the initial row of that array. The right exterior can be white. Lean proves the realization
using the kit's [WedgeParity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0d730943b7b5e694242c3f7d3344d9f656320ac6/lean/Ruliology/CellularAutomata/Rule30WedgeParity.lean)
inversion. This freedom does **not** hold for an initial row with only a single black cell.

Consider the product at (t,c) and (t+L,c+1−L), for any integer L. Use J=B−1, α=J−c,
m=floor((t−α)/2). Both dates after moving m steps need to be ≥ S, as do the dates at
which the complement rule is used. This always holds for sufficiently late t at fixed
parameters. Each free σ(k) occurs exactly twice in the boundary sequence, as

$$
+\sigma(k)\ \text{at }t_0=2k-\alpha,\qquad
-\sigma(k)\ \text{at }t_1=t_0+h,\qquad h=1-2L.
$$

See `paired_boundary`, `weighted_pair`, `adjacent_landing_times`, `paired_residue`,
`arbitrary_next_to_black`. The full pair contributes σ(k)[χ(t₀)−χ(t₁)].

**Exact universal test.** For a periodic weight χ on a fixed cut and column the boundary
sums are bounded on all late windows for every such history iff χ(t)=χ(t+h) for t of
parity α. For both possible observation parities together this is full shift invariance.
Sufficiency follows by pairing, leaving only boundedly many endpoints. For necessity
take the real or imaginary part of a nonzero periodic difference and choose σ(k) as its
sign. The corresponding projection grows linearly. For a Fourier character of order M
the test reduces to M dividing h. For an even-period general weight, checking the one
landing parity matters. For instance 1,1,0,0 repeated works at α even and h=1 but fails at α odd.

**Individual residue classes.** On any one residue modulo M the exact universal test is
again M dividing h. If it fails, no selected pair shares a free bit and the signs can
be chosen to make every selected term +1. If it holds, M and h/M are odd and the sharp
absolute window bound is

$$
1+|h|/M.
$$

In sampled coordinates each pair has odd separation q=|h|/M. The earlier endpoints alternate
with the later ones. Unpaired endpoints are confined to q positions at either end, with
at most (q+1)/2 per end. Start at a later endpoint and take q+1 positions. All q+1 are
unpaired within the window and σ can align their signs. Realization makes sharpness physical
in the full-line class. For L=0 or 1 the all-tick bound is 2. L=2 gives a pair displaced
by two ticks and one site west with bound 2 separately on each residue modulo three.

## 3. Lag two reads the wheel west of white

Use J=B−2. For the product at (t,c) and (t+L,c+2−L), the landing product is −1 on
the J parity and −σ(u)σ(u+L−1) on the other parity, where u=t−m. For temporal lag two
(L=2), a white J gives bⱼ₊₁(u+1) = bⱼ₋₁(u) xor bⱼ₊₁(u). Thus the latter product is **exactly
Wⱼ₋₁(u)**. See `lag_two_reads_west` and `lag_two_even`.

Averaging both landings consequently gives

$$
\text{lag-two boundary mean}=-\text{white fraction of wheel }J-1
=-\text{hold fraction of }\sigma.
$$

If σ reverses after an even p, let d count its changes across p consecutive steps. The
change indicators repeat every p steps and d is odd. The mean is −1+d/p, where
d=1,3,…,p−1. Every value occurs on genuine general Rule 30 rows. Pick any d changes in
the first p transitions, then complement the first half-word. The construction in §2 realizes it.
For p=8 the four means are −7/8, −5/8, −3/8, −1/8. For dyadic p ≥ 4 the drift can never
equal −1/2 exactly. Its distance is at least 1/p. Across the single seed's successive
doublings, convergence to −1/2 is equivalent to balance of the predecessor wheels. **Open.**

Spatial lag two (L=0) reads the same product one place earlier. Put A(k)=σ(k)σ(k+1).
Temporal minus spatial boundary is zero on one parity and A(u−1)−A(u) on the other.
Successive odd landings advance u by one, so their entire difference is bounded by 2,
without any clock (`lag_two_odd_difference`, `lag_two_odd_bound`). The two means, whenever
defined, agree. More generally the reflected offsets L and 2−L give a difference bounded
by 2|L−1| by translating the same product stream.

## 4. All positive temporal lags without a drift term

There is another exact decomposition. For lag D ≥ 1 multiply the D consecutive products
Xᵢ=s(t+i,c)s(t+i+1,c). Choose a separate doubling at pᵢ=P·2ⁱ for each, as in the
[joint count](README.md), writing Xᵢ=Rᵢ+2Qᵢ. Cancellation of interior spins and the
ordinary telescoping difference of two products give

$$
s(t,c)s(t+D,c)=\prod_i R_i+
2\sum_i Q_i\prod_{h<i}X_h\prod_{h>i}R_h.
$$

The largest clock reverses its R after 2pₘₐₓ ticks. All the smaller clocks repeat then.
Thus the product boundary has zero mean with bound 2pₘₐₓ on every late all-tick window.
On every residue modulo P the bound is 2^D selected samples, since the antiperiod there
is 2^D. The sample-wise signed correction is again in {−1,0,1}.

If the centre has period P, the mean of this correction on each P-residue is exactly
half that phase's lag product, hence ±1/2. For D=P every one is +1/2. For a single lag D=P
one may also simply use clocks 1,2,…,2^(D−1) and the all-tick assertion. The construction
has a cost. It requires D cuts and the correction includes product weights. It changes
the decomposition, so it does not erase the drift of §3 in the original common-depth cut.
It gives no estimate of the unweighted centre autocorrelation by itself.
