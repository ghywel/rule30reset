/-!
# How far one flipped cell must travel to explain the information in two Rule 30 columns

On a fair row, `PhysicalEntropy.label L` is the word read at sites −1 and 0 from tick 0 through tick L, as a number
below `4^(L+1)`, on the cube of the `2L+2` seed bits at sites −L−1 through L. `OriginMean.record L u` is the greatest
distance west reached through tick L by a flip of site 0, on the ring of circumference `2L+2` whose windows carry the
full-line law of each threshold (`OriginMean.threshold_window`).

* `OriginMean.entropy_origin_record`: in natural numbers, `2^(n·2^n) ≤ 2^(2^n(L+2) + Σ record) · Π m^m` over the
  word fibres, `n = 2L+2`. Taking logarithms, the Shannon entropy of the word is at most `L+2` plus the mean record.
* `DrivenCollisionBits.driven_entropy_record`: the same with real logarithms, together with the collision lower bound
  `−log₂ S(L)`, where `S(L)` is the probability that two independent eastern halves fed the same fair drive give the
  same first `L` masked readings.
* `EastDependence.mean_record_decomposition`: the mean record equals the excess entropy plus the averaged conditional dual
  total correlation of the seed bits given the word.
* `HealingRecord.reach_le_frontier`, `HealingRecord.halfline_le_frontier`: a flip of site 0 seen at or west of `−j` by
  tick `L` satisfies `j + B ≤ L`, where `B` counts the black cells read in the first `L` ticks by the recruitment
  frontier of the kit's `Rule30HealingBound`; the same holds for every change confined to the eastern half-line.
* `CornerPhysicalCount.physical_product`, `CornerPhysicalFinal.physical_dependence_floor`, `EastCorner.split`,
  `CornerSharp.product_two`: at every `L ≥ 2` at least `2^L` faces in the two furthest eastern inputs split three to
  one, so the deficit is at least `2^L·log₂(27/16)/2^(2L+2)`; the bound is attained at `L = 2`.
* `FirstHitLower.first_contact`, `FirstHitMean.origin_band_forecast`, `ForecastBits.mean_record_gain_le_conditional`: on a
  first arrival the two orientations of the source have the same western history and opposite next centre colours,
  so the mean record gain at tick `t+1` is at most `t+1` times the conditional entropy of the next centre reading.
* `ArrivalMultiplicity.multiplicity_forecast_bound`: with `D` the number of listed eastern sources first arriving at
  the forecast tick and `e` the error of any forecast from the western past, summed over a finite cube,
  `(ΣD)² + 2(Σe)(ΣD) ≤ 4(Σe)(ΣD²)`; with one source this is the single-arrival bound.

The kit modules used, `Rule30LightCone`, `Rule30Coupled` and `Rule30HealingBound`, are at the verifier's kit revision. This entry's modules
are in `Rule30Submission`. Mathlib is used for the real-valued forms only.
-/
