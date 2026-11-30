/-!
# One disjoint pair per seven positions in Galindo's terminal census would give Rule 30's centre positive entropy

`Rule30TerminalHearing.PairDensity 1 7` says that at arbitrarily large widths `s` some terminal census has at least
one disjoint pair per seven age-depth positions. `clock t k` is the centre's temporal word of length `k` from age `t`.

* `Rule30PhaseCensus.one_in_seven_every_length`: under that hypothesis, every list containing all the centre's words
  of a length `k > 0` has `v` members with `(4·32^7)^k ≤ v^7 (39^7)^k`, so at least `2^(ck)` with
  `c = 2/7 − log₂(39/32)`. `one_in_seven_forces_temporal_growth`, `temporal_budget`, `horizontal_from_clocks`,
  `sample_size_budget` and `dyadic_gap` are its steps.
* `Rule30PhaseCensus.phase_fork_budget`, `problem1_of_phase_forks`, `problem1_of_critical_census`: a finite test with
  western forks alone. For a proposed onset `T` and period `P`, disjoint forks at one width whose two ages are at
  least `T` and differ by a multiple of `P` are bounded in number, so such evidence against every onset and period
  gives Problem 1.
* `Rule30TerminalHearing.one_in_seven`, `problem1_of_hearing_and_pairs`: the replaced entry's theorems, now with the
  five-cell cap proved inside the carried kit modules.

The verifier's kit revision lacks `Rule30HorizontalWords`, `Rule30Certificates.HorizontalDiversityFive`,
`Rule30HorizontalDiversityBounds`, `Rule30TerminalCensus` and `Rule30TerminalHearing`, so they are carried from the
kit's main below, with their namespaces moved under `Rule30Submission` and nothing else changed.
-/
