/-!
# A Rule 30 centre period is bounded by its number of black phases, and an eastern white run in its tail falls short of it

`PeriodFrom a p` says that the single-seed centre repeats with period `p` from age `a`. `WhiteRun a j L` says that
site `j ≥ 0` is white for `L` ticks from `a`. `Q` is Lowry's `Rule30ArbitraryWhitePadding.paddingThreshold`.

* `BlackDates.period_bound_of_count`, `period_bound_of_increment`, `CyclicClusters.period_bound`: a period with at
  most `K` black ticks has `p ≤ CyclicClusters.bound K`, for any onset and any placement of the black ticks.
  `SurplusDeficit.both_colour_bounds` sets it beside Antipov's white-count bound.
* `PeriodBudget.single_period_budget`, `odd_budget`, `even_budget`, `even_budget_all`: an in-tail eastern white run
  cannot cover a whole period after paying its distance, once `p ≥ 25`.
* `OddDeficit.odd_near_period`, `EvenDeficit.even_single_exponential`: a run within `K` ticks of a whole period
  bounds `p` singly exponentially in `K`, at either parity.
* `AllDeficits.near_period`, `logarithmic_deficit`, `growing_deficit`: `log₂ p < 1560·(j + p − L) + intercept`.
* `PeriodBudget.no_island_schedule`, `three_black_phases`, `close_blacks`, `OddDeficit.black_suffix_short`,
  `sorted_near_period`, `EvenDeficit.one_pulse_arc_single`, `SurplusDeficit.padding_size`: the steps.

The verifier's kit revision lacks `Rule30ZeroWallDiagonals`, onebluecloud's `Rule30RunReadoutFactors`,
`Rule30DirectColumn` and Antipov's `Rule30SparseWhitePeriods`, so the missing modules are carried from the kit's main
below, unchanged and in their kit namespaces. This entry's modules are in `Rule30Submission`.
-/
