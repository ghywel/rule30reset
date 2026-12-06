/-!
# Late joint periods of the Rule 30 centre and its masked east, and a Rule 90 east

A history `h : Nat → Int → Bool` is driven when it follows Rule 30 at every site ≤ 0 and starts from one black cell at
0 (`Carpet.West`, with the seed hypothesis). Nothing is assumed east of the centre. `Carpet.Window h i a b p` says
that column `i` keeps period `p` on `[a, b)`: `h (t+p) i = h t i` whenever `a ≤ t` and `t + p < b`.

* `DrivenWindow.window_margin`, `masked_window_margin`, `window_margin_at`: for every `p > 0` and margin `M` there is
  an age `margin_deadline p M`, the same for every driven history, past which joint period `p` of the centre and of
  column 1 (or of the masked column `c ∨ e`) on `[a, b)` forces `b + M < 2a`.
* `DrivenWindow.masked_margin_loglog`, `free_masked_margin`, `free_masked_margin_loglog`, `margin_deadline_dyadic`:
  `b + 2(⌊log₂ log₂ a⌋ − period_offset p) < 2a`, for every driven history and for the single seed.
* `DrivenWindow.free_white_phase_break`: in ordinary Rule 30, a late near-doubling window of period `p` of the centre
  alone contains a white centre tick at which column 1 breaks the period.
* `DrivenWindow.Carpet.periodic_carpet`: two periodic columns beside a Rule 30 west determine a doubly periodic Rule 30
  carpet on an explicit interval of the row at age `a`.
* `DrivenWest.no_cyclic_strip`, `settled_by`, `D_period_unbounded`, `DrivenWest.DrivenFront.no_cyclic_strip`,
  `settled_by`: the kit's ranked walls and cyclic-strip exclusion, transferred to every driven west, with an explicit
  settling age.
* `DrivenWindow.east_echo`, `east_window`, `hybrid_centre_not_eventually_periodic`: with Rule 90 at every site ≥ 1,
  site +1 echoes the centre at delays `2^k − 1`, and the centre is never eventually periodic.
* `DrivenWest.Control.free_wall`, `mirror_defeats_white_margin`: the transferred walls are the kit's for the single
  seed; with Rule 86 east of the centre, the centre is white from tick 2, so centre-run bounds that use the east do not
  transfer.

The verifier's kit revision lacks Molina's `Rule30EffectiveCyclicStrips`, so it is carried from the kit's main below,
unchanged and in its kit namespace. This entry's modules are in `Rule30Submission`.
-/
