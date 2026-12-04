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

## Registered before running (14:xx UTC, see the commit time)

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
