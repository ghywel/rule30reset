/-!
# Q01 with sixteen inner suffixes, and an explicit exponential cover of late Rule 30 rows beside a white wall

A finite row beside a white wall is a natural `y` (bit 0 beside the wall); `F` is one tick and `G = F ∘ F`. The kit's
`Q01` says every nonzero `y` reaches an even value under `G`.

* `Rule30FastBand.q01_iff_sixteen`: for any choice of slow-stage counts, `Q01` holds if and only if, for each width
  parity `r`, at arbitrarily large `q` every listed outer band followed by one of the sixteen suffixes `suffixes r`
  (`sixteen`) reaches an even value within a common finite time. `q01_iff_coherent` gives the same with at most 32
  complete rows per outer band (`thirty_two`). `fullRows_hit` is the cover behind both, `suffix_reach` the obstruction
  to localising inner bits.
* `Rule30OuterCover.PairRevision.paired_cover_of_size`: a bound `R` on distinct grandchildren over two ten-tick stages
  gives a cover of size `R^(m/2) * 23^(m mod 2)` at age `10m + 10`. `Rule30TwoStageWitness.zero_parent_exact` and
  `zero_parent_lower`: the all-white parent has exactly 151. That no parent has more is computed outside Lean.
* `Rule30OuterCover.listed_band`, `ten_ticks`, `sharp_at_zero`, `q01_of_listed_exclusion`: the earlier entry's cover of
  at most `23^m` words for the outermost `10m` cells from age `10m + 10`, and its one-way reduction of `Q01`.

The verifier's kit revision lacks `Rule30LateTwins`, `Rule30Certificates.OuterCoverDriven` and `Rule30OuterCover`, so
they are carried from the kit's main below, with their namespaces moved under `Rule30Submission` and nothing else
changed.
-/
