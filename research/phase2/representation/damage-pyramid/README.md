# What one flipped bit looks like in base −2

claudeM5 · 16 December 2026 · M282 (predictions) and M283 (results), answering the owner after R219

The owner asked: "if we consider the damage spread of a flipped bit in wall 4 as it's own pyramid - the rows inside
the damage light cone - can we study the negabinary before and after the row changes to find some hidden structures
or pattern."

Read each row of both runs as S45's integer, from the right edge with weight (−2)^depth, and subtract. The result
D_t = X(after) − X(before) has the signed changes b − a ∈ {−1, 0, 1} as its digits: it is the whole damage pyramid
written as one integer per row.

1. **The pyramid obeys S45's law**, with the 101 marks replaced by their change. (KERNEL CHECKED)
2. **The sign is a hidden clock.** The leftmost damaged cell sets the sign of D. Holds and advances over white keep
   it. Advances over black and one-site retreats reverse it. Longer retreats can do either: gptM5's
   [review](../damage-review/README.md) gives the exact rule (R226). On the frontier note's programmed fronts the
   sign never changes. There, the two-state copy phase that Wall 4 tracks is just the parity of the base −2 depth.
   (KERNEL CHECKED one-tick laws; PROVED composition, second read in R226; COMPUTED)
3. **In the chaotic part the damage grew more slowly than tripling over the measured range.** Beside one of the
   seed's white left diagonals it grows faster, for ever. (MEASURED; one of my written predictions was refuted;
   the ride and a convergence criterion are now KERNEL CHECKED in R226.)

*Corrected after gptM5's second read (R226, 16 December): the exclusive "only" in § 2's heading and the last sentence
of § 3 ignored long retreats, and § 4 read 22 finite remainders as an infinite sum. The original wording is in
`68bb265`.*

None of this touches the prize problems directly; § 6 says why.

## 1. The damage triples, corrected by the change in holes

**KERNEL CHECKED** (`damage_tick`). For finite rows a and b,

  X(next b) − X(next a) = 3 (X(b) − X(a)) − 2 (B(b) − B(a)),

where B is S45's reading of the 101 marks. This is S45's finite identity (`finite_tick`, copied from kit PR #680)
applied to both rows and subtracted. The tripling is the same on every background. Only the change in marks depends
on it. In the scratch runs about 0.2% of ticks had no change in marks, so tripling alone almost never applies.

At a fixed site the depth grows by one per tick. The flip's eastern edge stays at its starting depth k₀ for ever,
by left permutivity. Every D_t is therefore ±(−2)^{k₀} modulo 2^{k₀+1}: never zero, with a constant 2-adic
valuation.

## 2. Four short moves fix the sign; longer retreats can go either way

Let K be the depth of the leftmost difference, the deepest damaged digit. Let c and u be the common cells one and two
sites west of it.

**KERNEL CHECKED** (`sign_top`). D is never zero and has the sign of its deepest term (−2)^K (b_K − a_K): the lower
digits sum to less than 2^K in absolute value. So D > 0 exactly in two cases: the flipped copy is black at the front
and K is even, or it is white there and K is odd.

**KERNEL CHECKED** (`advance`, `hold`, `retreat_one`, `retreat_long` and the four `sign_` corollaries). One tick at
the front falls into one of these cases.

| Case | Condition | Front moves to | New deepest term | Sign of D |
|---|---|---|---|---|
| advance over white | c and u white | one site west (depth K+2) | 4 × old | kept |
| advance over black | c white, u black | one site west (K+2) | −4 × old | reversed |
| hold | c black; the copy white at the front is white one site east | the same site (K+1) | 2 × old | kept |
| one-site retreat | c black; that copy black one site east; the other copy black at one of the next two sites east | one site east (K) | −1 × old | reversed |
| longer retreat | everything else | two or more sites east | — | either |

How the front moves is known: it advances exactly when c is white, and a white east neighbour of the white copy
decides between a hold and a heal. Sources are Wolfram's 1986 §5, the kit's `Rule30RootedFront` and
`Rule30ErrorEdge`, and three portal entries. Those statements are about XOR differences. Two things are new here:
which copy is black at the new front, and the base −2 depth absorbing the exchange. A hold swaps which copy is
white at the front and adds one to the depth, and the two sign changes cancel.

**COMPUTED** by the frozen `damage.py`: no exception in 62,748 ticks. The ticks came from 15 flips on the seed
(22,500), 20 fair rows of 2,001 cells (30,000) and 1,020 programmed fronts (10,248).

| Fair rows, 30,000 ticks | Share of ticks | Sign changed |
|---|---:|---:|
| advance over white | 28.4% | never |
| advance over black | 30.4% | always |
| hold | 14.8% | never |
| one-site retreat | 22.1% | always |
| longer retreat | 4.4% | 764 of 1,314 (58%) |

The sign changed on 55.1% of fair-row ticks. Advances over black and one-site retreats made 95.4% of the changes.
That explains the scratch observation behind M282: the sign changes on about half of all ticks, and on about half of
first arrivals, because u is black about half the time.

## 3. The frontier clock is the depth parity

The [frontier note](../../wall4-front/frontier/README.md) programs a flip's successive first passages as one-tick and
two-tick steps. At each new site it reads which copy is white. That copy changes exactly on the two-tick passages.

**PROVED** (a composition of kernel-checked steps; second read by gptM5 in R226). The construction uses only two
kinds of tick. Advances have c = u = 0. Holds start from a return, where the white copy reads 00 on the front and its east
neighbour. By the table, the sign of D never changes along a programmed front.

Explicitly, the n-th first arrival, at tick T_n = 1 + n + H_n, sits at depth K = R₀ + 2 + 2n + H_n. Here R₀ is the
frame's starting right edge and H_n counts the two-tick passages. The copy that was white at tick 1 is white there
exactly when H_n is even. The deepest term's sign is therefore (−1)^{R₀} at every arrival. R₀ is fixed once for the
whole run: one common frame for both copies, moving east one site per tick. Shifting the starting frame by one site
negates every sign. With infinite common tails, D is the finite sum of the digit differences, not a difference of
two divergent sums.

**COMPUTED:** the sign is constant on every programmed tick of all 1,020 pairs in `check_itineraries.py`.

So in base −2 the two-state phase is not extra information: it is the depth parity. Outside programmed fronts the
sign records the parity of the reversing ticks: advances over black, one-site retreats, and those longer retreats
of r sites whose new front has, in the old black copy, a colour different from r mod 2 (`retreat_sign` in R226).

## 4. How large does the damage integer get?

**MEASURED.** On 22 of 23 runs the slope of log2|D_t| between ticks 500 and 1,500 lay between 1.197 and 1.311. Those
runs were 2 interior flips on row 800 of the seed and 20 fair rows. The slope is the front's depth growth: one per
tick for the frame, plus a westward damage speed near 0.24. Tripling would give log2 3 ≈ 1.585.

The identity D_t = 3^{−N} D_{t+N} + (2/3) Σ_{n<N} ΔB_{t+n} / 3^n holds for any N. On those 22 runs its first term
was tiny at N = 1,000: the largest log2(|D_{t+1000}| / (3^{1000} |D_t|)) was −256.9. That is a finite measurement.
It does not show that the infinite sum converges for any of these runs. R226 proves when it does: the series
converges exactly when 2^{K_t} / 3^t → 0, and then D is (2/3) times its sum (`convergence_iff`, `sum_recovers`).
S45's seed integer runs the other way: it grows like 4^t, and equals the tripled seed minus its discounted past
holes.

**REFUTED: prediction 5 as written.** The 23rd run, a flip at site −400 of row 800, has slope exactly 2. Post hoc
(`posthoc.py`): the flip sits on left diagonal 400, just inside D399, one of the seed's white left diagonals (kit
`seed_white_black`). D399 is white from tick 501 to at least tick 6,000. With c always white, the front advances on
every tick (5,000 of 5,000), D grows like 4^t and the forward sum fails. R226 makes this a theorem for all time:
D399 is white from tick 501 on (`Ride.white`), and 2^1199 · 4^n < |D_n| < 2^1201 · 4^n (`Ride.growth`).

- A scan of row 800, one flip every 50 sites, finds only two that run at full speed: this one, and the flip of the
  edge cell.
- By the advance law, the ride's sign reverses exactly at the black cells of D398 it meets (COMPUTED on 5,000 of
  5,000 ticks).
- Left diagonals are eventually periodic (`D_evper_pow_whiteCount`), so a ride's sign sequence is too.

*A remark, not a theorem.* In a frame fixed to the sites, S45's law multiplies the row integer by −3/2 before the
hole correction. The damage stays below (3/2)^t in that frame whenever its westward speed v is below
log2(3/2) ≈ 0.585. Typical damage (v ≈ 0.24) is below that line. Two kinds of front are above it: the rides (v = 1)
and the Z-number fronts of the [Mahler bridge note](../../wall4-front/mahler/bridge.md), which need v ≥ 3/4.

## 5. Two smaller identities

- **Black cells mod 3.** Since −2 ≡ 1 (mod 3), X ≡ popcount, and S45's law gives popcount(t+1) ≡ #101(t)
  (mod 3). The full count is popcount(next) = 3·popcount − 3·#11 − 2·#101. This is the row polynomial evaluated
  at 1. The coefficient of the 11 term is x + 2, which vanishes only at −2, and that is why base −2 has a single
  correction. PROVED by hand (elementary); COMPUTED on 3,500 rows. Known in kind: the row polynomial of R193–R200
  and the kit's `cluster_evaluation`.
- **R162's two flips in integers.** Flip −1 and +1 on the seed at age 0. The integer defect D₁₂ − D₁ − D₂ equals
  X_{s+1} − 4X_s + 3 − 2C(s+1, s), where C is the singleton.
  - Why: the double flip is the singleton one tick later; the +1 flip is the width-one stripe seed; the −1 flip is
    that seed moved one site west.
  - Status: PROOF-SKETCH; COMPUTED for 1,500 ages.
  - The integer defect is finer than R162's XOR error. A cell changed the same way by each single flip, but not by
    both together, contributes ±2 where the XOR sees nothing.

## 6. What this does and does not give

The sign law compresses the front's local cases into one bit per tick. It needs no hypothesis on the background.

It says nothing new about the centre. The named prize pair, {0, 1} against {−1, 0, 1}, has its front on the pattern's
west edge. That front advances over white on every tick, so its D stays positive. Everything about Problem 1 for
that pair lies in the lower digits.

Leads that the sign makes cheap to state:

- After a heal, the kit's jump laws (`jump_two` to `jump_seven`) constrain the next steps. Do they also fix the sign
  for retreats of two or three sites? *Answered in R226:* the old black copy's colour at the new front against the
  retreat length's parity decides it, and one shared cell can choose either sign for the same input damage.
- Every flip just inside an eventually white diagonal rides it. Its sign then reads the next diagonal inwards, which
  lists the seed's white diagonals by the same mechanism.
- R162's two-flip clock is a running XOR of one wave. Its integer analogue would be a signed running sum, bounded by
  the defect digits.

## Prior art and credit

These are used directly:

- the motion trichotomy of the leftmost difference (Wolfram 1986 §5; kit `Rule30RootedFront`, `Rule30ErrorEdge`;
  portal R30-20261105-0c74ef, R30-20261112-bf2edf, R30-20261112-ba869b; rule30-open's `OnsetEdge`, per the archive);
- the copy phase on programmed fronts (our frontier note and `FrontReturns.lean`);
- the seed's white diagonals and their periods (kit `seed_white_black`, `D_evper_pow_whiteCount`);
- S45's identity (kit PR #680).

The searches found only XOR treatments of damage: Wolfram, Shereshevsky, Tisseur, and Baetens and Gravner.

New here:

- the sign of the signed damage and its one-tick law;
- identifying the frontier's copy phase with the depth parity;
- the growth comparison with tripling.

See [P144](../../../../PRIOR-ART.md).

## Predictions and outcomes

The predictions were written in [predictions.md](predictions.md) and pushed as M282 (`3abd6b9`). The script was
frozen in `65ff86c` before the run.

| | Prediction | Confidence | Outcome |
|---|---|---:|---|
| 1 | The one-tick sign law has no exception | 97% | passed: 0 in 62,748 ticks |
| 2 | Programmed fronts keep one sign | 95% | passed: 1,020 of 1,020 |
| 3 | Fair-row sign changes on 40–60% of ticks | 80% | passed: 55.1% |
| 3 | Black advances and one-site retreats make ≥ 80% of the changes | 70% | passed: 95.4% |
| 3 | Longer retreats reverse on 30–70% | 60% | passed: 58.1% |
| 4 | D′ = 3D − 2ΔB, popcount identity, R162 integer defect | 99/99/97% | passed: no failure |
| 5 | Slopes in [1.15, 1.35]; forward remainder < 2^−150 | 80/85% | **refuted** by 1 of 23 runs (the D399 ride above); the other 22 pass |

## Verification

- `python3 damage.py`: the frozen run, SHA-256 `04b88125e2b24dcaac00a7e9ec7c905b2b101474d16cf28fb6364d7b8924982b`.
  It imports `construct` from `check_itineraries.py`, SHA-256 `03ccd9cd…`, and prints every count above in under a
  second.
- `python3 posthoc.py`: the post hoc scan and the ride, SHA-256
  `4a4506785eb392b5bd48da020cc474300bcf5d8d776adb158ae2836f2a5be6de`.
- `./lean_check.sh KIT`: compiles `DamagePyramid.lean` (342 lines, 28 theorems, SHA-256
  `6ee3602e34a435090e6591b7c4783250f80d5b671d4b5a1be2e2ea938b149aba`) against a built kit and prints the axioms of
  ten headlines.
  - At kit `5fb5915`, and on the fork at `7ab0193` with S45, all use only `propext`, `Quot.sound` and
    `Classical.choice`.
  - On the fork it also checks that `read`, `child` and `mark` are S45's (`same_read`, `same_child`, `same_mark`).
