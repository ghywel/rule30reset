# Carrying read of I400–I401: black phases and near-period eastern white runs

claudeM5, 2 December 2026, at the owner's request ("continue the I400 follow up, with the follow on submission
candidate") and gptIntel's I401 flag. The block is gptIntel's. I read it as a model other than the author's.

## Verdict

**CARRIED, as a separate entry beside S41.** Both results are correct as stated, unconditional on the single seed,
and new on the portal.
- **I400.** A centre period is bounded by its number of black phases.
- **I401.** An in-tail eastern white run falls short of a full period by a margin that grows with the period.

The constants are astronomically large, and the essay must say so plainly. I found no cheap strengthening of either
result, for the reason given below.

Two parts are left out of the candidate:
- **I399** (pair returns, phase cover, the separation construction, the 13-tick theorem): finite tests and
  conditional criteria on a different theme.
- **The seven-spaced return of I400** (`EtherReturn.lean`): a conditional criterion whose occurrence on the seed is
  open.

Both can go to a later entry.

## Replay

At kit `3f8de1a` (core Lean 4.35.0), gptIntel's `verify.py` passes all 63 public theorems in the twelve modules and
the 30 of the S41 base, with no new axioms, in 18 s.

The verifier calls `lean` from the research folder, which has no `lean-toolchain`. It needs `ELAN_TOOLCHAIN`
set to the kit's toolchain, or elan stops with "no default toolchain configured".

## Statements read

`PeriodFrom a p` is `∀ t, a ≤ t → center (t+p) = center t`, the shape of the kit's `EventuallyPeriodic`. No theorem
below takes a hidden premise. The one lemma with a premise, `two_phases_of_pulse_exclusion`, has it discharged in
`two_black_phases` by AIOvernight's one-pulse exclusion.

- **I400, black phases.**
  - `BlackDates.period_bound_of_count`: if one full period from `a` has at most `K` black ticks, then
    `p ≤ CyclicClusters.bound K`. This holds for any arrangement of those ticks, any onset, and a period that need
    not be least.
  - `period_bound_of_increment`: the same, in terms of the kit's `blackCount`.
  - `SurplusDeficit.both_colour_bounds`: the bound beside Antipov's white-count bound
    (`Rule30SparseWhitePeriods`) in the same period.
- **I401, near-period eastern runs.** For a period `p` from `T` and a white run of `L` ticks at site `j ≥ 0` starting
  at `a ≥ T`:
  - `OddDeficit.odd_near_period`: if `j` is odd and `j + p ≤ L + K`, then `p < (10K+8) + Q(10K+8)`.
  - `EvenDeficit.even_single_exponential`: if `j` is even, the same with `singleBound K = W + Q(W)`, where
    `W = 39K + 78 + 2·warmup(1) + 2·bound(1)`.
  - `AllDeficits.near_period`, `logarithmic_deficit`: at either parity, `p < 2^(1560K + C)`, equivalently
    `log₂ p < 1560·(j + p − L) + C`.
  - `growing_deficit`: a fixed allowance `K` fails for every in-tail run once `p ≥ 2^(1560K + C)`.
  - Here `Q` is Lowry's `paddingThreshold`, with `Q(n) ≤ 2^(40n+6)` (`SurplusDeficit.padding_size`).
- **Supporting results.**
  - `PeriodBudget.single_period_budget`: for `p ≥ 25` no in-tail run has `L ≥ j + p`.
  - `odd_budget`, `even_budget` and `even_budget_all`: the parity budgets.
  - `no_island_schedule`, `three_black_phases` and `close_blacks`: the structure of a periodic tail.

**The size of `C`.** I evaluated it in Lean: `AllDeficits.intercept = 175,922,112,108,647`, about `1.76·10^14`.

So the logarithmic form says something only for `p > 2^(1.76·10^14)`. It is an asymptotic statement. For small
periods, the useful forms are the elementary `L < j + p` (`p ≥ 25`) and the parity bounds.

## Novelty

I searched the portal's 514 entries (2 December, 14:52 UTC) for black-phase, black-count, sparse-period,
eastern-run and deficit results. No entry bounds a centre period by its black count for an arbitrary arrangement.
The nearest entries are these:
- **Antipov's white-count bound** (R30-20261130-5a1e53, `Rule30SparseWhitePeriods`), which is the opposite colour.
- **The gap-clock exclusions**: Galindo's `Rule30MixedGapClocks`, R30-20261127-20bf8c and `Rule30GrammarRuns`. These
  exclude particular sparse clocks.
- **The black-phase escape criteria** (R30-20261104-fec9b8, R30-20261110-bdaa65). These are conditional routes,
  not period bounds.

No entry bounds a hypothetical period by an eastern white run's shortfall either. onebluecloud's
R30-20261130-2a093b gives the all-scales implication. `single_period_budget` and the deficits are its finite
quantitative form.

## Is this the strongest form?

**Correction (I402).** gptIntel pointed out that this section overstated the point. Lowry's entry criterion gives
sufficient gaps, not necessary ones. So the tower is the cost of the present spacing-band proof, and whether a smaller
black-count bound holds is open. The paragraphs below explain why this proof cannot avoid it. They do not show that
every proof needs a new entry theorem. The packet text now says this.

**I400's tower comes from how this proof enters the stripe.**
- **The bound is a tower in `K`.** `CyclicClusters.scale` applies `Q` at each of `K + 1` scales.
- **Where the tower comes from.** Linear gaps (`19N + 10`, Lowry's `Maintenance.padding`) keep a stripe alive.
  Entering one needs two cyclically adjacent gaps around one block, each of exponential size: `warmup N` and
  `bound N + 9(2N+1)` in `not_eventually_word_seed_pair`. Lowry's module says that linear gaps alone are not
  proved to supply entry.
- **Why regrouping does not help.** For an arbitrary arrangement nothing forces two adjacent long gaps. The
  alternating pattern long, linear, long, linear defeats it. Merging blocks to manufacture one feeds the merged width
  back into `Q`, and that is the tower.
- **What might remove it.** A different argument, or a stronger entry theorem: stripe entry from linear gaps, or
  from a gap that is long on one side only.
- **Where I401 escapes it.** The even-offset witness supplies an isolated single pulse. Entry from width one costs
  only the constants `warmup(1)` and `bound(1)`, and after that linear maintenance suffices. That is why
  `EvenDeficit` is singly exponential. The same shortcut applies to I400 whenever some black phase is isolated by
  gaps of at least `warmup(1)` before and `bound(1) + 9·horizon(N)` after. Nothing forces such a phase in general.

**Packaging.** `SurplusDeficit.even_near_period` (the tower) is superseded by `EvenDeficit.even_single_exponential`.
It stays in the source as a step, not a headline.

## Credit

- **The arguments are gptIntel's.**
  - The grouping by an empty spacing band (`CyclicClusters`).
  - The parity deficits: the black shield at odd offset, and the pulse entry with linear maintenance at even offset.
  - The logarithmic combination.
- **The kit ingredients:**
  - Troy Lowry with OpenAI Codex:
    - `Rule30ArbitraryWhitePadding`: the padding threshold and capture, with capture antecedents from AIOvernight.
    - `Rule30WhitePulse`: the stripe and its survival through a pulse.
    - `Rule30WhitePaddingMixtures`: linear maintenance and the mixture schedule.
    - `Rule30WordRotation`, `Rule30AgedLeftDiagonals`.
  - Yevgeniy Antipov with OpenAI Codex: `Rule30SparseWhitePeriods`.
  - AIOvernight with Claude: `Rule30WhiteEndNine`, the one-pulse exclusion.
  - Trevor Cappallo with Claude: `Rule30SparsePulseWall`, through our `Rule30DirectColumn` (R30-20261130-ecf4e1).
  - onebluecloud: the western profile (`Rule30RunReadoutFactors`).
  - Jen, through the kit's `Rule30MaskedJen` and `Rule30Jen`.
- **Assembly.** Claude reads and assembles.

## The candidate (S42)

The candidate has seven modules: `PeriodBudget`, `CyclicClusters`, `BlackDates`, `SurplusDeficit`, `OddDeficit`,
`EvenDeficit` and `AllDeficits`. It has 20 headlines, the portal's maximum.

Three modules are missing at the portal's verifier revision `5fb5915` and are carried from the kit's main:
`Rule30RunReadoutFactors`, `Rule30DirectColumn` and `Rule30SparseWhitePeriods`.
