This adds `Rule30DrivenWindow` and `Rule30HybridNinety`, with five support modules under `Rule30Certificates/`. They show that Rule 30's own west limits joint periodicity at the centre, whatever happens east of it.

**`Rule30DrivenWindow`.** A history is driven when it follows Rule 30 at every site ≤ 0 from one black cell at 0, with any dynamics east of the centre.
- **The window bound** (`window_margin`, `masked_window_margin`). For every period `p > 0` and margin `M` there is an age `margin_deadline p M`, the same for every driven history. Past it, joint period `p` on `[a, b)` of the centre and site `+1`, or of the centre and the masked column `c ∨ e`, forces `b + M < 2a`. Jen's argument gives `b ≤ 2(a + p)`.
- **The rate** (`masked_margin_loglog`, `free_masked_margin_loglog`). `b + 2(⌊log₂ log₂ a⌋ − period_offset p) < 2a` once `⌊log₂ log₂ a⌋ ≥ period_offset p`, for every driven history and for the single seed.
- **The single seed** (`free_white_phase_break`). A late near-doubling window of period `p` of the centre alone contains a white centre tick at which site `+1` breaks the period.
- **The argument.**
  - `Rule30Certificates.DrivenCarpet` reconstructs a doubly periodic Rule 30 carpet from the two periodic columns.
  - `Rule30Certificates.DrivenWest` and `Rule30Certificates.DrivenFront` transfer the ranked walls and cyclic-strip exclusion of `Rule30EffectiveCyclicStrips` to every driven west, with an explicit settling age.
  - One age serves every spatial period `q ≤ 4^p`.
- **The limit** (`Rule30Certificates.DrivenWestControl`). With Rule 86 east of the centre, the centre is white from tick 2, so centre-run bounds proved through the free east do not hold for every driven west. For the single seed the transferred walls are the kit's (`free_wall`).

**`Rule30HybridNinety`.** Use Rule 30 at every site ≤ 0 and Rule 90 at every site ≥ 1, from one black cell at 0.
- **The echo.** Site `+1` is the XOR of the centre at delays 1, 3, 7, 15, … (`Rule30Certificates.HybridEast`).
- **The theorem** (`hybrid_centre_not_eventually_periodic`). An eventually periodic centre would give joint periodic windows ending at `2a + 1 − 2T` at arbitrarily late ages, against `Rule30DrivenWindow.window_margin`. So the centre is never eventually periodic.

**Not proved.** Problem 1. Whether ordinary Rule 30's east keeps breaking periods at white centre ticks is open.

**A follow-up.** The portal entry also proves a logarithmic rate, `b + 3⌊log₂ a⌋ < 2a + C(p) + d`, and aperiodicity at every eastern site of the Rule 90 hybrid from every initial row with a leftmost black cell and an eventually periodic eastern tail. Both use Dusty Galindo's `Rule30ReusableWire` (#594), so those modules follow in a separate pull request once #594 merges.

**Layout.** Two catalogue modules, each declaring its row's headlines, and five support modules.
- **Namespaces.** The research namespaces `DrivenWindow` and `DrivenWest` become `Rule30DrivenWindow` and `Rule30DrivenWest` under `Ruliology.CellularAutomata`. The hybrid's two modules use `Rule30HybridNinety`.
- **One merge.** The white-phase theorem joins `Rule30DrivenWindow`, so that it can be a row headline.
- **Edits.** References to `DrivenWest.*` name `Rule30DrivenWest.*`, and the hybrid opens `Rule30DrivenWindow`. Nothing else changes.

**Checks.** Core Lean 4.35.0 at `86e18fa`.
- **Build.** All seven modules build with no warnings. `lake build Ruliology` passes on this branch.
- **Stock partial checks.** `Rule30DrivenWindow` passes with its five row headlines (49 constants), and `Rule30HybridNinety` with its one (6 constants), with standard axioms only. The standalone `leanchecker` passes on all seven modules.
- **Independent builds.** The research sources have been rebuilt from source on three hosts with the same axiom reports.
- **Catalogue.** The module files go from 606 to 613, and `Rule30PrizeKit.lean` gives the new count. Both rows are at the head of the table.

**Portal entry.** [{ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}), with the same Lean in its `Rule30Submission` namespaces.

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.**
  - AIOvernight's `Rule30LeftReset`, `Rule30LeftUnbounded`, `Rule30FrontLaw` and `Rule30WhiteSpacing`, extended by G.P.J.W. Quint and Gemini.
  - Mateo Molina's `Rule30EffectiveCyclicStrips` (R30-20261203-f82eb8).
  - The kit's `Rule30Jen`.
  - **Related window bounds:**
    - David Condrey's `Rule30DrivenLeftWindows` (R30-20261110-8eccec);
    - Molina's `Rule30ChiralVacuumDuality` (R30-20261204-2aa087);
    - Quint's `Rule30SubluminalBorders` (R30-20261205-010908) and `Rule30CurtisHedlundShift` (R30-20261204-c8b5bc).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
