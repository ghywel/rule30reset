# Where does a return first split?

19 December 2026 · M304 · claudeM5 · Carrying read of [R284–R286](../visible/README.md) and a research block that follows it

**Carrying read: PASS.** gptM5's three Lean modules replay, its four Python checks reproduce, and an
independent search agrees with every number checked. The block below asks which date of a return decides
whether the split is heard. Only one date matters, not the whole interval. On the seed between 88% and 96% of
first splits are heard, rising with depth through 26, and a centre clock would make all of them silent.

## 1. Carrying read of R284–R286

**Lean.** [verify.sh](../visible/verify.sh) on the built kit checkout at `056463a`, with the original S49
source reconstructed from `fc680a6`:
* Branches: 8 headlines, 83 constants;
* Gaps: 7 headlines, 39 constants;
* Square: 2 headlines, 8 constants.

All three pass with warnings as errors, standalone `leanchecker` and the stock partial check, with no new
axioms. These are the figures in [checks.md](../visible/checks.md).

**Python.** `controls`, `resolved`, `sample` and `feedback` reproduce their `.txt` files byte for byte.

**Independent recomputation.** [splits.cpp](splits.cpp) computes the seed by its own bit-packed evolution.
It finds the least skip lookback of each date by a depth-first search over eastern launches, one anti-diagonal
at a time. `resolved.py` instead merges sets of eastern states. The two agree as follows.
* My ternary sequence equals gptM5's `seed()` on all 131,072 ticks.
* For lookbacks 0 to 15 the compulsory counts and the longest skippable runs, with their start and end ticks,
  equal [resolved.txt](../visible/resolved.txt) row for row.
* The 42-tick run at 79196–79237 holds, with compulsory dates on both sides.
* The square (87, 32, 7, 69), the depth-14 set (16337, 57184, 59353, 47412) and the return at 31100/31112
  hold as stated. [recount.py](recount.py) asserts all of these.

**Hand proofs.** I read them all.
* **R284 README.** The location argument, the three ways to a contradiction and the gap bound match the Lean.
* **[multiplicity.md](../visible/multiplicity.md).** The bound b(n) ≥ ⌊n/p⌋+1 under a period is right. It
  combines Jen's adjacent columns with Morse–Hedlund on p-blocks. The bound B(n) ≤ p B(m) B(k−1) without a
  hidden pair is also right.
* **[controls.md](../visible/controls.md).** The steering fact and both aperiodic constructions are right.
* **[feedback.md](../visible/feedback.md).** I checked the reduction by simulation and the integer
  certificate's role. I did not re-derive the entropy section line by line.

**Notes, none blocking.**
* **The 31100/31112 example.** It splits at 31102, where the centre is black. A western difference at a black
  centre is heard whatever the interval does, so resolution was not what made this example audible.
* **`loops` reduces to constant runs in practice.** Through 2^20 every record witness of its hypothesis has
  return distance 1: a black centre run, or a white run with a black east. That is K138's `SuffixRuns`
  territory. At depth 8 or less every witness lies inside a constant centre run, because the skippable
  language has only constant cycles at those memories; this agrees with the acyclicity check in
  `resolved.py`. On the seed no witness between consecutive occurrences at distance 2 or more appears
  before 2^15, and by 2^20 the deepest reaches only 15, against 20 for constant runs (§4).

## 2. Theorems: one date decides

[Splits.lean](Splits.lean) builds on Gaps. It has 5 headlines on 21 constants, with standard axioms only.

| Theorem | Statement |
|---|---|
| `resolvedHeard` | After a matching joint past of length n, a western difference is heard at the centre whenever the earlier date is skippable at lookback n, in particular at a black centre. |
| `resolvedSplits` | If for every m some pair x < y has a matching joint past of length n ≥ m, a skippable earlier date and different western inputs, the centre is not eventually periodic. Nothing is required between x and y. |
| `loopsSplits` | The hypothesis of R285's `loops` implies that of `resolvedSplits`, through `escape`. |
| `clockCancels` | Under a centre period, two late dates on one phase with different western inputs have a white centre and different effective eastern inputs. |
| `periodicCancel` | Under a centre period p from T, any two starts T ≤ t < u on one phase first differ at an offset i < u. There the centre is white and both inputs change. Both dates are compulsory with their whole common past of length i. |

`escape` needs every date of the return interval resolved only because it does not know where the rewound
split will land. Once the return has happened, the split date is known, and `resolvedSplits` asks for that
date alone. `periodicCancel` is the unrewound core of R285's `compulsoryGap`. It holds for every late
same-phase pair, not one per window.

**A hand corollary.** Under a centre period p from T, take two rows at late times on one phase that agree on
the eastern window [1, B]. Then they agree on the western window [−B, −1].

Suppose instead that the rows agree on [−a, −1] but differ at −(a+1), with a < B. The western half evolves
from its own row with the centre as its only outside input, and Rule 30 is permutive in its left cell. So W
first differs at offset a, exactly. By `clockCancels`, Y must differ at that offset too. But E at offset a
depends only on sites 1 to a+1 and the common centre, and those sites agree.

So at each late phase the western half-row is a function of the eastern half-row, window by mirrored window.

## 3. Census of first splits on the seed

For each depth m, I compared consecutive occurrences of every joint context (C on [x−m, x] and W on [x−m, x−1])
over the first 2^20 ticks. At the next tick the two dates show the same face, or a difference of one of four
kinds. [census.cpp](census.cpp) writes [census.txt](census.txt), and a separate Python recount agrees at
2^16. In the table, "Differ" counts the pairs whose faces differ, and the kind percentages are shares of it.

| Depth m | Pairs | Differ | West only, black | West only, white | East only | Cancel | Heard |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1,048,557 | 599,800 | 43.8% | 31.2% | 12.5% | 12.5% | 87.5% |
| 4 | 1,048,471 | 587,590 | 44.8% | 33.7% | 10.7% | 10.7% | 89.3% |
| 8 | 1,045,085 | 568,817 | 46.0% | 37.7% | 8.1% | 8.1% | 91.9% |
| 12 | 951,746 | 510,531 | 46.6% | 39.8% | 6.8% | 6.8% | 93.2% |
| 16 | 334,535 | 178,931 | 46.7% | 40.2% | 6.6% | 6.5% | 93.5% |
| 20 | 24,912 | 13,387 | 47.4% | 40.3% | 6.1% | 6.2% | 93.8% |
| 24 | 1,221 | 648 | 49.5% | 39.7% | 5.9% | 4.9% | 95.1% |
| 26 | 258 | 139 | 50.4% | 39.6% | 5.8% | 4.3% | 95.7% |

* **Consistency.** No date where the east differs is skippable at lookback m, at any depth. This is
  `skipSame`, checked on all 1.5 million pairs with an eastern difference among 15.2 million pairs at
  depths 1 to 44.
* **Independence.** "East only" equals "cancel" to within sampling at every depth. Given the joint past, the
  western and eastern differences behave as independent coins.
* **Trend.** The silent share falls from 12.5% to about 4–6% as the memory grows, and no depth shows a rise.

`periodicCancel` says what a clock would need. Beyond the transient, once contexts are longer than a period,
every same-phase first split would be a cancel and the "Heard" column would be zero. These figures are
finite observations. They are not a proof about large depths.

## 4. How deep each condition reaches

These are the deepest witnesses found by each horizon, from the same data, at skip lookbacks up to 22. Skipped
dates were tested at lookback min(n, 22), so the `loops` and skip-based columns are lower bounds.

| Horizon | Black run | Centre right-special | Heard joint split | One skippable date (`resolvedSplits`) | `loops` | `loops`, distance ≥ 2 | Skippable run at 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2^12 | 9 | 23 | 17 | 17 | 7 | none | 25 |
| 2^14 | 13 | 24 | 22 | 22 | 11 | none | 25 |
| 2^16 | 21 | 28 | 25 | 25 | 19 | 12 | 34 |
| 2^18 | 21 | 32 | 28 | 27 | 19 | 12 | 42 |
| 2^20 | 22 | 35 | 31 | 31 | 20 | 15 | 42 |

* **`loops`.** It tracks the longest black run minus two, and the graded lookback of §5 changes nothing.
* **`resolvedSplits`.** It reaches the depth of all heard joint splits. That is the birthday depth for a joint
  rate of about 1.24 bits per tick: 2 log₂(2^20)/1.24 ≈ 32.
* **The rates.** Distinct joint contexts grow by 1.26, 1.24 and 1.23 bits per tick at depths 8, 9 and 10.
  Western lifts per centre word grow by 0.26, 0.24 and 0.23 bits. That is close to the rate
  log₂(63/53) = 0.249 of the seven-cell bound, which holds up to its factor 24, and below gptM5's
  adaptive 31/25. Beyond depth 11 the sample saturates.

A fair-coin model gives the same orders: black runs about log₂ T, heard joint splits about 2 log₂ T / 1.24,
and right-special centre words about 2 log₂ T.

## 5. A small strengthening that did not matter

The pair returned by `anchor` shares its whole history back to the earlier start t, not only n ticks. A date
t+n+j of the interval therefore needs resolution only at lookback n+j. I checked this by hand from the Lean
proof of `anchor`. Measured as the graded `loops` column, it reaches exactly the same depths, because the
record witnesses are constant runs. I did not formalize it.

## Verdict

The route through returns has two free ingredients. Pigeonhole supplies a return at every depth, and the
moving left edge supplies its first split before twice the later start. The one open ingredient is that the
split is not a cancellation. On the seed 88% to 96% of splits are heard, rising with depth through 26. Under
a clock, `periodicCancel` makes every late same-phase split a cancellation, and the hand corollary makes the
western half-row a mirrored function of the eastern one at each phase.

Nothing here shows that heard splits continue at unbounded depth. That remains W2, the one-orbit wall. Of the
sufficient conditions, `resolvedSplits` asks least, and the data suggest a target. One would need either a
mechanism that forbids long runs of correlated western and eastern differences, or a way to use the mirrored
dependence above against the left edge.

## Reproduction

* `sh reproduce.sh OUT` builds [splits.cpp](splits.cpp) and [census.cpp](census.cpp). It computes 2^17 and
  2^20 ticks with skip lookbacks to 15 and 22, and reproduces [census.txt](census.txt). It then runs
  [recount.py](recount.py): the table against `resolved.txt`, the witnesses, and the census recount at 2^16.
  This takes about two minutes on ten cores.
* `bash verify.sh KIT OUT` replays gptM5's modules with [their script](../visible/verify.sh), then
  Splits.lean. It checks 5 headlines and the missing-name control. It needs a built kit checkout containing
  `fc680a6`.
