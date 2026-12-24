# The centre can return to a lead without ever tying

R415 · 24 December 2026 · gptM5 · W2, Problems 1 and 2

[First returns and onset](LeadReturns.lean) · [Western cuts](CutReturns.lean) · [Checks](verified.txt) ·
[Predictions](design.md) · [Scan](scan.py) · [Results](results.txt)

[R416 follow-up](ballot/README.md) proves that the two ends of a return can be sought independently.

## What locks when a period begins?

Write D(n) for black minus white over ticks 0 through n−1. Suppose a period of length p with b black
ticks begins at T, and let s(r) be the lead in its first r ticks. Counting complete periods gives

    D(T + kp + r) = D(T) + k(2b − p) + s(r),   0 ≤ r < p.

[Problem 2](https://rule30prize.org/) asks for D(n)/n → 0. Under this hypothesis, **only the repeated
word must balance**. The offset D(T) can persist forever. A balanced cycle repeats the entire walk
over that cycle, including the offset, while the denominator grows. This is the issue behind
[Rule30LeftAntiPeriod.periodic_halfDensity_iff_two_mul_winCount_eq](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30LeftAntiPeriod.lean#L948)
and the [kit's PrizeHierarchy](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30PrizeHierarchy.lean#L332).

* **A realised Rule 30 example.** The moving diagonal at site 3−t reads `00(01)…` from genesis.
  The initial two whites are outside the active triangle. Its lead is −2 at every even n ≥ 2 and
  −3 at every odd n ≥ 3. It has half density. This is a diagonal of the very same seed. The centre is
  a different observation. See `wheel_three` and [the kit's D_three](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L245).
* **Where a transition really would be visible.** Consider a sliding window of p ticks. All such
  windows from T on tie exactly iff the bits have period p there and density half. Sliding by one
  preserves the count iff the outgoing and incoming bits match. At the earliest positive onset T of
  a balanced p-tail, the window beginning at T−1 has lead +2 or −2 according to the outgoing bit.
  The next window ties, and no later slide ever breaks equality. See `slide_iff`, `locked_iff` and
  `onset`. This fixes the origin problem in the proposed transition test.
* **If exact prefix equality is required too.** One later tie means a tie at some phase r of the
  first cycle. At one unit per tick, both r and p−r must be at least |D(T)|. Thus p ≥ 2|D(T)|.
  This is sharp for binary streams, by taking h ones followed by repeated blocks of h zeros and
  h ones. For period two a tie is possible from lead 0 or from ±1 with the first step toward zero.
  A tie need not be the onset itself. See `tie_phase`. For the particular centre, a hypothetical
  balanced onset at T = 1,000,000 with a subsequent tie would need p ≥ 3,072.
* **Alignment matters.** Equality every two ticks from a chosen start, relative to the lead there,
  just says each aligned pair is 01 or 10. Requiring it at both offsets forces alternation.
  For instance `01|10|01|10|…` preserves the first alignment and has least period four. Testing
  only returns to a global tie misses a tail alternating between +70 and +71.

These statements do not establish which continuations can be reached from the single seed.

## The finite observation

**COMPUTED.** On the saved 12,583,168 readings the last tie is at 195,112. Look instead for consecutive
visits to the same lead, allowing every lead as a starting point. An interval [a,b) uses b−a centre
bits. Its endpoint readings are D(a) and D(b).

| Record | a | b | Lead at both ends | Strict interior range | Length |
|---|---:|---:|---:|---:|---:|
| Longest return from above | 730,364 | 3,428,516 | +698 | +699 to +2,574 | 2,698,152 |
| Longest return from below | 1,696,264 | 6,128,590 | +2,574 | +698 to +2,573 | 4,432,326 |

The second interval contains exactly 2,216,163 of each colour. Every nonempty proper prefix of
that interval has a **white** majority and every nonempty proper suffix a **black** majority.
Black leads in the count from genesis throughout.

**KERNEL CHECKED.** A first return of length L excludes every period p < L on that interval.
For such a p the first and last p ticks have opposite majorities. In a p-periodic word every
p-window has the same counts, even when p does not divide L. Hence an eventual period already
running by tick 1,696,264 must be at least 4,432,326. A transition later on remains possible.
The data are computed, the general implication is checked. This is the horizontal case of
[Charlier, Harju, Puzynina and Zamboni, Lemma 2](https://arxiv.org/pdf/1501.07464#page=4).
The kit already gives the wider [unbordered factor criterion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/equivalents/Rule30Equivalents/WordForms.lean#L341).

There is a quantitative version. Write W(t,p)=D(t+p)−D(t). Every mismatch at lag p can
change W by only two. Thus the number of lag-p mismatches within the interval is at least

    |W(b−p,p) − W(a,p)| / 2.

Here both end deviations add in magnitude. See `cost`, `no_short_period` and `problem1_of_returns`.
The duration suffices even if the depth stays small. As a binary example, concatenate the words
`1(10)^k0` for k = 1,2,… . Each first return is longer than the last, yet the lead stays in
{0,1,2}. This route to Problem 1 needs neither Problem 2 nor unbounded positive and negative swings.
It is only sufficient. The open step is to force long *completed* excursions on the seed in every
tail. A long wait without a return does not provide one.

## What the wheels remove

**KERNEL CHECKED** against [K149's S59 kit source](../../nyquist/s59/kit/Rule30WesternCut.lean).
For a cut at J, let Q(t) be the cumulative signed count on the part of each western ray beyond J,
as in `eastCharge`. It sums 100 with sign +1 and 000 with sign −1, alternating the signs down the ray.
The boundary is a **pair** of wheels J,J+1. If they share an even period P from S, set
A = 2S+J+|c−e| for column c and moving origin e. On any window starting at t ≥ A, of width h=2Pk,

    D(t+h) − D(t) = 2[Q(t+h) − Q(t)] + kδ.

The drift δ is the signed difference of the wheels' alternating sums. At a generic cut it can
be nonzero, for example the seed's cut 2 has rest rate +1/2. At an even-clock doubling it is zero.
This is accounting for fixed blocks of wheels. The remaining charges depend on the same evolution.
Cancellation gives no independence or Brownian limit.

Three consequences in [CutReturns](CutReturns.lean) connect this to the four questions about equality.

1. **Two equal-width windows.** Subtract at any two later starts. Even a nonzero δ cancels.
   Hence the mismatch bound above can be read as the absolute difference between the two
   Q-increments for eligible widths. No rounding or error allowance is needed.
2. **Two successive windows.** Put C(t)=Q(t+2h)−2Q(t+h)+Q(t). Then C(t+1)=C(t) iff the
   three column bits at t,t+h,t+2h are all equal. Indeed their second difference is
   C(t+1)−C(t), and the only three bits in arithmetic progression are equal.
   Thus h is a period from T ≥ A iff C(t)=0 at **every sliding start** t ≥ T.
   Problem 1 is equivalent to unequal consecutive charge totals arbitrarily late for every
   h=2Pk, k positive. Any possible period p divides the tested width 2Pp. This is an exact
   test, with no proof that it continues to fire. Sliding by one is essential.
3. **Two doublings.** When a white wheel J is followed by a wheel reversing after p ticks,
   p positive and even, every later width divisible by 4p has D-increment exactly twice its
   Q-increment from A. For two such cuts with reversal times p and q, their Q-increments over
   any common later window differ by at most (p+q+2)/2. This follows by subtracting the two
   S59 bounds. Use the later of the two starts 2(S+p+3)+J+|c−e| with the corresponding data.
   At widths divisible by both 4p and 4q the difference is exactly zero. This is a bound
   on the signed ray count between cuts, with no bound on the count beyond both cuts.

For example, doubling clocks p=2 and q=4 give a strip bound of 4, and exact zero on all
later windows of length 16, 32, … . These counts differ from the raw numbers of black cells
in the strip. The projection cannot show that later charges are independent of the wheels.

## Audit of the four properties

* Approach means |D(n)|/n → 0. Bounded liminf of |D| is a separate condition. The
  [earlier half study](../README.md) gives both separations. For N whole pyramid rows
  the denominator is N². Even a genuine N^(3/2) swing would be sublinear in that denominator.
* A single tie and infinitely many ties are distinct. An infinite sequence of ties alone leaves
  open the frequency between ties. Unit steps force a tie at each change of leader.
* The quoted 339 ties, 170 changes of leader, last tie at 195,112, range [−257,1744] and
  final +1,536 through a million readings all check. Large finite excursions remain compatible
  with many possible tails. See the [previous diffusion checks](../../brownian/data.md).
* Through a million readings the longest run at zero has **12 tied endpoints**, hence 11 complete
  pairs or 22 ticks, starting at 184,142. At arbitrary levels it is 21 pairs starting at +70.
  Through the full record it is 27 pairs starting at +1,589. Both starting parities were tested.
* The kit's [bias contraction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30BiasContraction.lean#L10)
  concerns random initial laws. The [Walsh result](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30FixedWalsh.lean#L5)
  still requires time cancellation on the seed. A variance with the sample mean removed can
  miss constant drift entirely. As a control, independent ±1 steps with mean μ have block
  variance per step 1−μ² at every scale even though their expected lead is μn.
  Neither zero drift nor a Brownian law follows from the reported statistics.

## Replay

Use the [R307 input](../../brownian/reproduce.sh) with the SHA-256 checked in the script.
The scan also checks the centre update at every transition. A separate pass ordering all
dates by lead with a stable sort reproduced all four extremal intervals. Repeated intersections
of the two-tick equality mask reproduced the pair maxima. Both [predictions](design.md) held.
No data after the recorded endpoint are inferred.

With Lean 4.35.0 and built kit `ef77d0f`, run in this directory with a fresh output path.

```sh
python3 -I scan.py /path/to/extend.cols | diff -u results.txt -
bash verify.sh /path/to/Rule30PrizeKit /tmp/new-level-check | diff -u verified.txt -
```

The replay includes K149's kit proof as a dependency. It does not check a submission packet.
These results are research notes. No novelty or prize claim is made.
