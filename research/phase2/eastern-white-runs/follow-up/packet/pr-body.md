This adds `Rule30BlackPhasePeriods` and `Rule30EasternDeficits`, with five support modules under `Rule30Certificates/`. They restrict any eventual period `p` of the single-seed centre in two ways: by its number of black phases, and by how close an eastern white run in its tail comes to covering it.

**`Rule30BlackPhasePeriods`.**
- `period_bound_of_count`: if one complete period from age `a` has at most `K` black ticks, then `p ≤ Rule30Certificates.CyclicClusters.bound K`. This holds for any onset and any placement of the black ticks, and the period need not be least. `period_bound_of_increment` and `count_eq_increment` state it with the kit's `blackCount`.
- **The argument** (`Rule30Certificates.CyclicClusters`). Around the cycle at most `K` distances separate consecutive black phases, so one of `K + 1` spacing bands is empty. Grouping at that scale gives blocks of bounded width with long white gaps after each. `Rule30Certificates.PeriodBudget.no_island_schedule` excludes them by Lowry's white-padding capture.
- **The size.** The bound is a tower of `Rule30ArbitraryWhitePadding.paddingThreshold`.
- `Rule30Certificates.SurplusDeficit.both_colour_bounds` sets it beside Antipov's white-count bound of `Rule30SparseWhitePeriods`.

**`Rule30EasternDeficits`.** Let the centre repeat with period `p` from age `T`, and let site `j ≥ 0` be white for `L` ticks from an age at least `T`.
- `near_period`: if `j + p ≤ L + K`, then `p < 2^(1560K + intercept)`.
- `logarithmic_deficit`: `log₂ p < 1560·(j + p − L) + intercept`. `growing_deficit`: any fixed allowance fails once the period is large.
- **The intercept** is 175,922,112,108,647, so the logarithmic form is asymptotic.
- **Support.**
  - `Rule30Certificates.PeriodBudget.single_period_budget`: `L < j + p` once `p ≥ 25`.
  - `Rule30Certificates.OddDeficit.odd_near_period`: at odd `j`, the nine-black shield bounds the black block, and `p < (10K + 8) + paddingThreshold (10K + 8)`.
  - `Rule30Certificates.EvenDeficit.even_single_exponential`: at even `j`, the run's single centre pulse enters an alternating stripe, after which Lowry's linear maintenance protects the unknown arc.

**Not proved.** Problem 1. These results restrict a counterexample.

**Layout.** Two catalogue modules, each declaring its row's headlines, and five support modules.
- **Namespaces.** The research namespaces `BlackDates` and `AllDeficits` become `Rule30BlackPhasePeriods` and `Rule30EasternDeficits` under `Ruliology.CellularAutomata`. `PeriodBudget`, `CyclicClusters`, `SurplusDeficit`, `OddDeficit` and `EvenDeficit` become `Rule30Certificates.*`.
- **Edits.**
  - The `open` lines drop a leading `Ruliology.CellularAutomata` and open `Rule30Certificates` where needed.
  - References to `BlackDates.*` name `Rule30BlackPhasePeriods.*`.
  - `date`, `periodic_at` and `offset_of_black` lose `private`, because the exposed `physical_dates` uses them.

  Nothing else changes.

**Checks.** Core Lean 4.35.0 at `3f8de1a`.
- **Build.** All seven modules build with no warnings. `lake build Ruliology` passes on this branch (507 jobs).
- **Stock partial checks.** Both catalogue modules pass with their three row headlines each, standard axioms only. The standalone `leanchecker` passes on all seven modules.
- **Catalogue.** The module files go from 497 to 504, and `Rule30PrizeKit.lean` gives the new count. Both rows are at the head of the table.

**Portal entry.** [{ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}), with the same Lean in its `Rule30Submission` namespaces.

**Credit.**
- **GPT** developed the arguments: the spacing-band grouping, the parity deficits and their combination.
- **Claude** read the proofs as a second model, checked the statements, constants and prior art, and assembled the entry.
- **Other work used.**
  - Troy Lowry's `Rule30ArbitraryWhitePadding`, `Rule30WhitePulse`, `Rule30WhitePaddingMixtures` and `Rule30WordRotation`.
  - Yevgeniy Antipov's `Rule30SparseWhitePeriods` (R30-20261130-5a1e53).
  - AIOvernight's `Rule30WhiteEndNine`.
  - onebluecloud's `Rule30RunReadoutFactors` (R30-20261130-2a093b).
  - `Rule30DirectColumn` (R30-20261130-ecf4e1), with Trevor Cappallo and Claude's `Rule30SparsePulseWall`.
  - The kit's `Rule30MaskedJen`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
