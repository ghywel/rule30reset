/-!
# Aperiodicity at every eastern site of the Rule 30/90 hybrid, and logarithmic period windows for a driven Rule 30 west

A history `h : Nat → Int → Bool` is driven when it follows Rule 30 at every site ≤ 0. Nothing is assumed east of the
centre. `Carpet.Window h i a b p` says that column `i` keeps period `p` on `[a, b)`.

* `DrivenWindow.hybrid_eastern_columns_aperiodic`, `finite_hybrid_eastern_columns_aperiodic`: with Rule 30 at sites
  ≤ 0 and Rule 90 at sites ≥ 1, an initial row with a leftmost black cell and an eventually periodic eastern tail
  makes every column `j ≥ 0` temporally aperiodic; in particular every nonzero finite seed does.
* `DrivenWindow.Cylinders.finite_prefix_allows_white`, `finite_prefix_forces_break`,
  `DenseControl.eventually_white_completion`, `TailControl.arbitrary_east_counterexample`: with the singleton west,
  every finite eastern prefix has a completion whose centre is eventually white, and a finite white extension forcing
  a break at any column, period and onset; the tail hypothesis cannot be dropped.
* `DrivenWindow.leftmost_masked_margin_log_three`, `WireLog.masked_margin_log_three`, `WireLog.budget_geometric`,
  `WindowLog.masked_margin_log`: if the centre and its masked neighbour keep period `p` on `[a, b)` past an explicit
  onset, then `b + 3⌊log₂ a⌋ < 2a + C(p) + d`, with the initial leftmost black cell at `−d`, uniformly over the east;
  `WindowLog` gives coefficient 1 without the reusable wire.
* `DrivenWindow.restarted_masked_window_at`, `TailNinety.periodic_tail_windows`, `TailNinety.finite_difference_quiet`:
  the left-edge restart and the far-tail matching that feed the hybrid theorem.
* `DrivenWindow.window_margin`, `masked_window_margin`, `free_white_phase_break`, `Carpet.periodic_carpet`,
  `DrivenWest.no_cyclic_strip`, `hybrid_centre_not_eventually_periodic`, `DrivenWest.Control.mirror_defeats_white_margin`:
  the earlier window bound, carpet and strip transfer, the singleton hybrid centre, and the Rule 86 control.

The verifier's kit revision lacks Molina's `Rule30EffectiveCyclicStrips`, carried from the kit's main, and Dusty
Galindo and OpenAI Codex's `Rule30ReusableWire` (portal R30-20261206-b5fe6a, kit PR #594), carried unchanged from that
pull request's head `7490c49`. Both keep their kit namespaces. This entry's modules are in `Rule30Submission`.
-/
