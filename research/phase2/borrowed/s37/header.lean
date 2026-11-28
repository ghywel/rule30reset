/-!
# One added black cell beyond a seven-spaced cut: a sharp wall deadline and the optimal mass intercepts

The kit's G rule asks of a white wall's trace that it be white at tick 0, black at every odd tick, and never white at
two successive even ticks. `GWord (tr Y) H` says the row `Y` passes every test at ticks `t < H`.
`Rule30MassCounterexamples.Suffix.row n q` is the seven-spaced reference: black cells 2 and 4, the spikes `1 + 7i`
for `i < n`, and the suffix `q` placed from the first omitted spike `c = cut n = 1 + 7n` on. One added black cell
at `c + k` is `q = 2^k`.

* `Rule30Submission.SevenSpikeGCertificates.all_deadlines`: for every `n ≥ 1` and every `k`, the row fails a G test
  at some tick before `c + 44`. `Rule30Submission.SevenSpacedCutoffs.sharp_first_G`: on the progression
  `n = 551499 + j·2^46`, `k = 17`, the first failure is exactly at `c + 43`.
* `Rule30Submission.SevenSpacedCutoffs.two_black_bits_of_survival` and `black_bit_of_survival`: for every suffix `q`
  whatsoever, passing every test through `c + 43` forces two black cells among its first 44 cells, and passing
  every test through `c + 17` forces one among its first 18.
* `all_horizon_intercept_iff`, `even_horizon_intercept_iff`: across the whole family, the least `b` with
  `H ≤ 7·wt H Y + b` for every accepted horizon `H` containing the seed is 23, and 22 at even horizons.
  `arbitrarily_late_excess_23`, `arbitrarily_late_even_excess_22`: both are attained at unbounded horizons, so
  `necessary_slope_seven_intercept`: the kit's `MassFloor 7 d` needs `d ≥ 23`.

The reference and its three finite witnesses are from the entry R30-20261109-4dce4d. The moving strip, the
untouched-prefix lemmas and the excess 9 are from the entry R30-20261124-61c7cb, which is the kit's
`Rule30MassCounterexamples`. The kit's revision at the verifier lacks that module and `Rule30PeriodTwoMass`, with
their two certificate modules. All four are carried from the kit's main in the namespaces
`Rule30Submission.Rule30PeriodTwoMass` and `Rule30Submission.Rule30MassCounterexamples`.
-/
