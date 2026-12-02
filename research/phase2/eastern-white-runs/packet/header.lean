/-!
# Two named rows certify a centred window from any distant eastern white run of single-seed Rule 30

`cell t i` is the single-seed evolution. `Run a i n b` says that site `i` has colour `b` for `n` ticks from `a`.
`Eastern` is onebluecloud's budget at every scale: arbitrarily long white runs at some `j ≥ 0` with `L > j + n` for
odd `j`, or `L ≥ j + 2n` for even `j` (`Rule30RunReadoutFactors`).

* `EasternRuns.patch_from_distant_white`: if site `m ≥ r` is white for `L ≥ m + 3r + 2` ticks from `a`, then row `a`
  is white on `[−r, r]`, or row `a + 2r + 1` is the checkerboard black exactly where `m − i` is odd.
* `EasternRuns.eastern_iff_centre`, `eastern_iff_fixed_pair`, `eastern_iff_still`, `eastern_iff_returns`: `Eastern`
  is equivalent to constant centre runs of unbounded length; to unbounded white runs at one fixed member of any
  prescribed pair `j`, `j + 1`; to arbitrarily late rows with no one-tick change within any given radius of zero;
  and to returns of the all-white row or one checkerboard on arbitrarily wide centred windows.
* `BlackLaunch.launch_iff`, `launch_gives_eastern_whites`, `tip_residue`: the rows just before a centre black run of
  at least `n` ticks are those matching one of two fixed patterns to depth `n`; a run of `n + 8` sends `n` white
  ticks to `+1`; the two patterns are the low digits of the 2-adic numbers 2/3 and 8/3.

The verifier's kit revision lacks `Rule30ZeroWallDiagonals` and onebluecloud's `Rule30RunReadoutFactors`, so they are
carried from the kit's main below, unchanged and in their kit namespaces. This entry's modules are in
`Rule30Submission`.
-/
