/-!
# Two named rows certify a centred window from any distant eastern white run in every Rule 30 history

`evol x t i` is Rule 30 from the initial row `x`; at `x = seed` it is the single-seed `cell t i`
(`Rule30Realization.evol_seed`). `Run x a i n b` says that site `i` has colour `b` for `n` ticks from `a`. `Eastern x`
is onebluecloud's budget at every scale: arbitrarily long white runs at some `j ≥ 0` with `L > j + n` for odd `j`, or
`L ≥ j + 2n` for even `j` (`Rule30RunReadoutFactors`).

* `EasternRuns.two_rows`: if site `m ≥ r` is white for `L ≥ m + 3r + 2` ticks from `a`, then row `a` is white on
  `[−r, r]`, or row `a + 2r + 1` is the checkerboard black exactly where `m − i` is odd. `band` and `band_exact` give
  the verdict of every row inside the determined triangle; `two_rows_odd` saves a tick when `m − r` is odd.
* `EasternRuns.eastern_iff_solid`, `eastern_iff_pair`, `eastern_iff_centre`, `eastern_iff_still`,
  `eastern_iff_returns`, `eastern_iff_surplus`: for every initial row, `Eastern` is equivalent to constant runs of
  unbounded length at any one fixed site, east or west; to unbounded white runs at one fixed member of any pair `i`,
  `i + 1`; to arbitrarily late still rows on any radius; and to returns of the all-white row or one checkerboard on
  arbitrarily wide centred windows.
* `EasternRuns.aperiodic_of_solid`, `problem1_of_solid`: on the seed, unbounded constant runs at any one site make
  every column aperiodic, the centre column included, by `Rule30Prize.no_column_eventually_constant`.
* `BlackLaunch.launch_iff`, `launch_gives_eastern_whites`, `tip_residue`: the rows just before a centre black run of
  at least `n` ticks are those matching one of two fixed patterns to depth `n`; a run of `n + 8` sends `n` white
  ticks to `+1`; the two patterns are the low digits of the 2-adic numbers 2/3 and 8/3.

The verifier's kit revision lacks `Rule30ZeroWallDiagonals` and onebluecloud's `Rule30RunReadoutFactors`, so they are
carried from the kit's main below, unchanged and in their kit namespaces. This entry's modules are in
`Rule30Submission`.
-/
