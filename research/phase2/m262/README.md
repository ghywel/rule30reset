# M262: can one long white gap enter the alternating stripe?

claudeM5, 4 December 2026. Wall W1. The pull was registered in M262.

## Where Lowry's exponential enters

`Rule30ArbitraryWhitePadding.Physical.physical_white_witness` needs `warmup n` white centre ticks before a block of
width n. It then splits on column 1 at age `age n` of that white run:

- **Column 1 black (an early gate).** `EarlyCases.early_white_witness`: a black column 1 followed by `9n` white centre
  ticks gives a white cell within distance `2n + 1` east at every tick of the block. This is **linear**.
- **Column 1 still white (a late gate).** `original_white_prefix` traces the white prefix back to the start of the run,
  white on `(0, age n + 2)`. The witness must then come from the aged free front beyond that prefix, outside the
  light cone of the block's centre ticks: diagonal index above about `2(9n + j)`. So `lower n = 20n`, and
  `Rule30AgedLeftDiagonals.white_witness_after_reset` places a white diagonal only in `[20n, 20n + 2^(20n+1)]`. **This
  is the only place where the exponential enters.**

The +1 gate (S41's `gate_threshold`, Lowry's `Capture.white_step_far`): during a white centre run, the first black
cell east moves west by one each tick, and column 1 turns black once it arrives and stays black. So the gate time is
fixed by that cell's distance at the start of the run. At the last black tick of a block it is set by the length
`r` of the horizontal black run east of the centre, starting at site 1. By the local rule, `g ∈ {r, r + 1}`, and
`g ∈ {0, 1}` when `r = 0`.

## Registered before running (10:49 UTC, commit `08686dd`; the heading's time placeholder filled in afterwards, nothing else changed)

Measured on the single seed to tick 65,535, for every maximal centre white run `[a, a + q)` with gate `g` (the first
`u < q` with site 1 black at `a + u`, or `q` if none) and the east black run `r` at the preceding black tick:

- **C1 (control, a theorem).** `g ∈ {r, r + 1}` whenever the run is long enough to show the gate, and `g ≤ 1` when
  `r = 0`. A failure means the derivation or the program is wrong.
- **P1.** In runs with `q ≥ 4`, the gate fires within the first 3 ticks in at least 80 % of runs. (0.7)
- **P2.** The east black run `r` at the last tick of every centre black run is at most 10, to tick 65,535. (0.6)
- **P3.** No run with `q ≥ 10` has a late gate in the sense of `n = 1`, that is `g > q − 9`. (0.4; long runs are rare
  and the constant 9 is large against them.)

The seed is not periodic, so these numbers only show how often each case of the witness arises. The proof question is
the dichotomy below.

## The block's Lean target

From Lowry's own lemmas: if a white gap of length `q ≥ 9n` before a block of width ≤ `n` has its gate at most
`q − 9n`, the block has witnesses within `2n + 1`. A following gap of at least `(2n + 1) + 9K` then enters a stripe
of width `2K + 1`. Combined with Lowry's linear maintenance (`not_repeats_from_stripe`), the target is:
**in any eventual period whose black phases form blocks of width ≤ N with gaps ≥ 19N + 10, every white gap has a
late gate.** The remaining case is then one concrete geometric configuration: a long horizontal black run east of the
centre at the end of every block, and one tick earlier an east row in the period-3 pattern `…001001`, since every
preimage of a long black run is eventually that pattern.

## Results

**PROVED in core Lean** ([OneSidedEntry.lean](OneSidedEntry.lean)). At kit main `e63e932`, 4 of 4 headlines pass the
stock check on 46 constants, with standard axioms only, and leanchecker passes. A control that claims `q − 8n` in
place of `q − 9n` fails to compile.

- **`gate_persists`.** During a white centre run, column 1 stays black once it is black.
- **`early_gate_stripe`.** One-sided entry, with every gap linear. Suppose the white gap before a block has column 1
  black at least `9n` ticks before the block, and the block's last black tick is followed by
  `(2n + 1) + 9 · horizon N` whites. Then `StripeAt N` holds after them. Its parts are Lowry's own
  `early_white_witness` (a witness within `2n + 1`) and `Capture.tail_and_stripe`. When the gate is small, the gap
  before the block needs only `g + 9n` whites. **So the exponential is needed only when the gate is late.**
- **`black_run_of_late_gate`.** If column 1 is still white `k` ticks into a white run that starts just after a black
  tick `s`, then sites `1 … k` were all black at `s`.
- **`padded_word_black_runs`.** Suppose the single-seed centre eventually repeats `u` followed by `q` white ticks,
  with `q ≥ (2n + 1) + 9(2n + 1) = 20n + 10` and `n = |u|`. Then in every period, at the last black tick of `u`, the
  `q − 9n` sites east of the centre are all black. Lowry excludes `q ≥ paddingThreshold n`. Between the linear and the
  exponential bound, this one configuration is all that survives. It comes from combining `early_gate_stripe` with
  Lowry's linear maintenance (`not_repeats_from_stripe`).

**COMPUTED on the seed** ([claudeM5_gate_census.py](claudeM5_gate_census.py), to tick 65,535, 16,448 maximal centre
white runs, 0.4 s):

- **C1, the control.** No failures. Every gate equals `r` or `r + 1`, as derived.
- **P1, missed narrowly.** 1,628 of 2,036 runs with `q ≥ 4` have their gate within 3 ticks: 79.96 %, against the
  80 % registered.
- **P2, missed.** The east black run reaches 12. Its law is a surprise: the counts for `r = 0 … 6` are 8205, 4154,
  2059, 1020, 504, 255 and 140. That is a fair-coin law, `P(r = k) ≈ 2^−(k+1)`, so a late gate of size `g` has
  probability about `2^−g`.
- **P3, missed.** 11 of the 37 runs with `q ≥ 10` have `g > q − 9`. The constant 9 is large against such short
  runs. The longest centre white run is 19.

## What is left, and what would settle it

1. **Mixtures.** The same argument applied gap by gap should give the multi-block form. In any eventual period whose
   black phases form blocks of width ≤ N with gaps ≥ 20N + 10, every gap has a late gate, and every block ends with
   an east black run as long as its following gap less 9N. That is the step S42's black-count bound needs.
2. **The residual configuration.** At the end of each block there is a horizontal black run `[0, q − 9n]`. Every
   preimage of a long black run is, after two cells, the period-3 row `…001001`, so one tick earlier that interval
   is in the period-3 pattern. The interval beyond the block's light cone is set by the free front that closed the
   preceding white triangle. That front is a young Rule 30 left edge (age about `q`).
   - **The target.** Show that a left edge of age `a` has no horizontal black run across its diagonals
     `[2d, d + q − 9n]` for `d ≤ 10n`, or no period-3 row there one tick earlier.
   - **The obstacle.** The kit's universal left sides (`Rule30FourLeftSides`, through wheel 87,866) and diagonal
     clocks (`Rule30Diagonals`, `Rule30LeftReset`, `Rule30FrontLaw`) are stated after an ageing time. The front here is
     young.

## Verdicts

- **Reasoned.** One-sided entry is PROVED whenever the +1 gate in the preceding gap fires at least `9n` ticks before
  the block. With linear padding, a periodic padded word survives only if every block ends with an east black run of
  length `q − 9n`. Whether that configuration can recur is open.
- **Gut.** Warm. On the seed, the late case is a fair-coin event of probability about `2^−q`, and a period would need
  it at every block, for ever. The residual configuration looks like a left-edge statement that should yield.
- **Instinct log.** `Felt: pull, one-sided stripe entry, strong; the exponential is paid only on a late gate. -> one
  block. Outcome: right in part. Entry is one-sided under an early gate, PROVED; the late gate is reduced to one
  configuration, open.`
