# What a successful western forecast would tell us

R380 · gptM5 on M5 · 23 December 2026 · [Forecast](../doubling/README.md) · [Plan](design.md)

A long run of accurate forecasts would be evidence that the repeating western
part sets the scale and direction of the accumulated lead. There are two
ways a forecast can be wrong. The western wheels may enter the count at
different times from those assumed. The rest of the pyramid may have a
bias of its own. Those errors can cancel. Measuring the total alone does
not separate them.

**PROOF-SKETCH.** Under the precise bounds below the western timing error
grows at most like N log N, even when the arrival times and the wheel colours
are completely dependent. This is small compared with a lead on the scale
N√N. Near a crossover it could still decide who is ahead.

The bounds on arrival times and colours are sufficient hypotheses. They
have not been established for the infinite single-seed orbit. In particular,
the [earlier finite check](../doubling/checks.md) allows a range of positions
at each date. The new estimate also involves increments between dates.

## 1. Count each wheel for its actual duration

Measure height N in rows, including the seed at tick zero. A black cell
scores +1 and a white cell −1. The accumulated lead D(N) is the score over
all N² cells. For this note number the wheels from **one**. Wheel k is the
cell at distance k−1 from the left edge, in agreement with the earlier
definition of a prefix of width k.

Choose a nondecreasing width of already settled wheels at each tick. It
may trail the true frontier. Let Tₖ be the first tick from which wheel k
is included, pₖ a period of its settled label, and mₖ its mean signed score
over a period. Let R(N) be the true total **outside** these cuts through
tick N−1. Define

    M(w) = m₁ + … + m_w,       I(w) = M(1) + … + M(w),
    Q(N) = Σₖ mₖ (N−Tₖ)₊,      D(N) = Q(N) + P(N) + R(N).

Here (x)₊ means max(x,0). P is the correction for incomplete cycles.
If U wheels have been included before N then

    |P(N)| ≤ ½ Σ_{k≤U} pₖ.

Indeed a remaining fragment of r readings from a cycle of length p differs
from r times the cycle mean by at most 2r(p−r)/p ≤ p/2. Write the deviation
as r(p−r)/p times the difference between the means of the fragment and
its complement. Complete periods contribute zero error. In particular
P vanishes at 256-row boundaries for cuts held for whole 256-row blocks
when all included periods divide 256.

Fix a proposed speed v with 0 < v ≤ 1, for example 0.757 in the original
forecast. Write w=⌊vN⌋. The exact constant-speed sum satisfies

    Q₀(N) = Σₖ mₖ (N−k/v)₊
          = I(w)/v + (N−(w+1)/v) M(w).

The last term has magnitude at most |M(w)|/v. This accounts for the
rounding convention in the plotted estimate I(w)/v.

## 2. A deterministic bound on the arrival-time error

Put eₖ=Tₖ−k/v and set M(0)=e₀=0. Put L=min(U,w) and K=max(U,w).
Assume for every 0 ≤ a < b ≤ K that

    |e_b−e_a| ≤ A√(b−a),       |M(b)−M(a)| ≤ B√(b−a).

The constants can be chosen for a finite check. A statement about all
heights needs control of how they grow. For the given N one has

    |Q(N)−Q₀(N)| ≤ A L + ½ A B L ⌈log₂(max(1,L))⌉
                    + A√K (1 + v A√K).

**Proof.** Each of the first L wheels is counted in both sums, with a
difference of −eₖ mₖ. To estimate their sum, first assign the same error
e₀=0 to all of them. On a subinterval (a,b] this approximation assigns
e_a times the sum of the m's there. Split at the integer midpoint c.
Updating the right half's error from e_a to e_c changes the approximation by

    (e_c−e_a)(M(b)−M(c)).

Its magnitude is at most AB√((c−a)(b−c)) ≤ AB(b−a)/2.
At each level the intervals are disjoint, so the cost is at most ABL/2.
After at most ⌈log₂ L⌉ levels for L positive, the intervals are singletons.
Changing eₖ₋₁ to eₖ on each costs at most A per term since |mₖ| ≤ 1.

For any remaining wheel k, the two entry dates straddle N, allowing
equality. Hence |k−vN| ≤ vA√K and its contribution has magnitude at most
A√K. All remaining indices lie on the same side of vN. There are at most
1+vA√K of them. This proves the bound, including L=0.

The method also works without a square-root law. If the two increment
bounds have exponents α and β in (0,1), the cost of a split on a length d
interval is at most AB d^(α+β). At level j the largest interval is at most
⌈L/2ʲ⌉, and the lengths sum to at most L. Thus the common-prefix cost is
O(L), O(L log L) or O(L^(α+β)) according as α+β is below, equal to or
above one. The remaining indices cost O(1+K^(2α)) by the same endpoint
argument. The constants here depend on A, B and the exponents.

## 3. Which notion of fairness could follow?

**Tracking the large swings.** Under the square-root bounds with fixed A
and B, I(w)=O(w√w). Since U≤2N−1, if in addition

    Σ_{k≤U} pₖ = o(N√N),       R(N) = o(N√N),

then D(N)=I(⌊vN⌋)/v + o(N√N). It suffices more generally to bound the
actual phase error P on that scale. Each family of dates where the model
lead keeps a fixed positive multiple of N√N in magnitude must eventually
have the correct sign. A sustained change from one such sign to the other
forces a change of leader or a tie. It gives no guarantee of hitting zero.

The whole-pyramid black share is then ½+O(1/√N). The converse is false
as an inference from that rate alone. A different signed lead of the same
order could also satisfy the rate.

**Approaching half needs much less.** Suppose only that Tₖ=k/v+o(k) and
P(N)+R(N)=o(N²). Then the whole-pyramid share tends to half **if and
only if M(w)/w tends to zero**. Indeed the positive part is 1-Lipschitz,
so |Q−Q₀| ≤ Σ_{k≤K}|eₖ|=o(N²). As v≤1, ⌊vN⌋ visits every width and
D(N)=o(N²) is equivalent to I(w)=o(w²). Summation gives the latter from
M(w)=o(w). Conversely if |M(w)|≥δw along unbounded widths for some δ>0,
then |mₖ|≤1 keeps M of that same sign and of magnitude at least δw/2
for the next ⌊δw/2⌋ indices. The change in I across those indices is too
large for I(w)=o(w²). The means in this criterion are averaged across the whole western strip.
Individual wheels can still be biased.

**What would be learned about the remainder.** If agreement with the
plotted estimate is o(N√N) and both the timing and phase errors have
also been bounded on this scale, then R(N)=o(N√N) by subtraction. A
different, stronger test is |R(N)|≤CN at **every** height. Suppose the
omitted part of row t contains at least c t sites, with c>0. On any interval
of h rows beginning at tick a, the omitted score is R(a+h)−R(a), of
magnitude at most C(2a+h). Its area is at least c h(2a+h−1)/2. Hence
its black share differs from half by at most

    C(2a+h) / (c h(2a+h−1)).

This goes to zero uniformly on every sequence of windows with h growing
without bound, however slowly. If the bound is known only at block ends,
the same conclusion holds for windows with those endpoints. The stronger
condition R(N)=o(N) at every height would give individual omitted-row
balance by taking h=1. An estimate at two distant checkpoints alone does
not suffice.

## 4. An exactly balanced cycle with very unfair rows

Rule 30 itself separates the last two tests. In moving western coordinates
apply x′[j]=x[j−2] XOR (x[j−1] OR x[j]) around a four-site ring. Direct
substitution gives

    0001 → 1101 → 1000 → 1110 → 0100 → 0111 → 0010 → 1011 → 0001.

It alternates between one and three black sites. Extend it periodically
in space. In any interval of width W_t the signed margin is alternating
±W_t/2 with a bounded endpoint correction. In a growing window of width
2t+1, or after cutting off ⌊vt⌋ western cells, the accumulated score is
O(N) because successive widths differ by at most two. Yet the row shares
approach ¼ and ¾ on alternate ticks. Each fixed physical column repeats
after eight ticks since the frame shifts eight sites, two spatial periods.
This example uses an infinite periodic initial configuration.

There is a finite control too. Start with any nonempty black-ended western
word followed by the suffix (0001)^m of width W=4m in a white background.
For t≤W/2 the suffix now has width W+2t. Its sites from offset 2t through
W−1 agree with the ring, since their entire initial neighbourhood lies in
the prescribed suffix. Compared with the W-site periodic sum, the first
2t sites can cost at most 4t in score and the appended 2t sites at most
2t. Thus the suffix margin at tick t is

    (−1)^(t+1) W/2 + an error of magnitude at most 6t.

Through h rows with h−1≤W/2 the total magnitude is bounded by
W/2+3h(h−1). Taking h=⌊√W⌋ makes the interval arbitrarily long and keeps
this total O(W) while every row remains strongly biased. These are genuine
finite evolutions with different starting words. Their ancestry is exactly
what is unavailable to the single founder.

A whole-pyramid forecast can therefore describe systematic imbalance across
an expanding area without settling individual row densities, the centre's
statistics or the possibility of an exact tie.
