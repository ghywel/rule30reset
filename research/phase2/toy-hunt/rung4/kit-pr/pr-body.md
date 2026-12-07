This adds three catalogue modules, `Rule30DrivenWindow`, `Rule30DrivenLogWindow` and `Rule30HybridNinety`, with ten support modules under `Rule30Certificates/`. They show that Rule 30's own west limits joint periodicity at the centre, whatever happens east of it. With a Rule 90 east, no eastern column is periodic.

**`Rule30DrivenWindow`.** A history is driven when it follows Rule 30 at every site ≤ 0 from one black cell at 0, with any dynamics east of the centre.
- **The window bound** (`window_margin`, `masked_window_margin`). For every period `p > 0` and margin `M` there is an age `margin_deadline p M`, the same for every driven history. Past it, joint period `p` on `[a, b)` of the centre and site `+1`, or of the centre and the masked column `c ∨ e`, forces `b + M < 2a`. Jen's argument gives `b ≤ 2(a + p)`.
- **The rate** (`masked_margin_loglog`, `free_masked_margin_loglog`). `b + 2(⌊log₂ log₂ a⌋ − period_offset p) < 2a` once `⌊log₂ log₂ a⌋ ≥ period_offset p`, for every driven history and for the single seed. `Rule30DrivenLogWindow` improves this to a logarithmic rate.
- **The single seed** (`free_white_phase_break`). A late near-doubling window of period `p` of the centre alone contains a white centre tick at which site `+1` breaks the period.
- **The argument.**
  - `Rule30Certificates.DrivenCarpet` reconstructs a doubly periodic Rule 30 carpet from the two periodic columns.
  - `Rule30Certificates.DrivenWest` and `Rule30Certificates.DrivenFront` transfer the ranked walls and cyclic-strip exclusion of `Rule30EffectiveCyclicStrips` to every driven west, with an explicit settling age.
  - One age serves every spatial period `q ≤ 4^p`.
- **The limit** (`Rule30Certificates.DrivenWestControl`). With Rule 86 east of the centre, the centre is white from tick 2, so centre-run bounds proved through the free east do not hold for every driven west. For the single seed the transferred walls are the kit's (`free_wall`).

**`Rule30DrivenLogWindow`.** Here the initial row needs only a leftmost black cell, at `−d`.
- **The logarithmic bound** (`leftmost_masked_margin_log_three`). If the centre and `c ∨ e` keep period `p > 0` on `[a, b)` with `a ≥ 2^(⌊log₂ B(p)⌋ + 1)`, then `b + 3⌊log₂ a⌋ < 2a + 3(⌊log₂ B(p)⌋ + 2) + d`, uniformly over the east. `B(p)` is the explicit `Rule30DrivenWindow.WireLog.base p`. Since `B(1) = 33,593,351`, for `p = 1` the bound holds from `a = 2^26` with constant `81 + d`.
- **The restart** (`restarted_masked_window_at`, and `leftmost_masked_window_at` for `T = 0`). If the leftmost black cell is at `−d` at tick `T`, then `b + M + T < 2a` past `T + WindowLog.deadline p (M + d)`.
- **The argument.**
  - `Rule30Certificates.DrivenWireRate` applies Dusty Galindo's `Rule30ReusableWire` only to sequences built from the driven west. Six-site spacing controls how many white diagonals have settled. Where there are too few, adjacent diagonals have a short temporal period, and the extended agreement contradicts the black left edge.
  - `Rule30Certificates.DrivenWallRate` gives coefficient 1 from the multiple-wall restoration alone, without the wire.
  - Moving the edge to the interface costs one tick of the window per site, which gives the `+ d`.

**`Rule30HybridNinety`.** Use Rule 30 at every site ≤ 0 and Rule 90 at every site ≥ 1.
- **Every eastern column** (`hybrid_eastern_columns_aperiodic`, `finite_hybrid_eastern_columns_aperiodic`). Start from any row with a leftmost black cell, on either side of the interface, and an eventually periodic eastern tail. Then every column `j ≥ 0` is temporally aperiodic. Every nonzero finite seed qualifies, in the kit's `FinConfig` sense.
- **The argument.** Suppose column `j` is eventually periodic.
  - Two far-eastern tail words agree. Their difference evolves by Rule 90 with zero input at the observed column. Dyadic cancellation makes it quiet at site `+1` on late near-doubling windows (`Rule30Certificates.HybridTail`).
  - Moving the periodic pair west to the interface costs one tick per site. `Rule30DrivenLogWindow.restarted_masked_window_at` then excludes it.
- **The single seed** (`hybrid_centre_not_eventually_periodic`). Site `+1` is the XOR of the centre at delays 1, 3, 7, 15, … (`Rule30Certificates.HybridEast`). This refutes a periodic centre directly through `Rule30DrivenWindow.window_margin`.
- **The tail condition cannot be dropped** (`Cylinders`).
  - One eastern row keeps the centre white from tick 2 (`Rule30Certificates.HybridTailControl`).
  - With the singleton west, every finite eastern prefix extends to a row whose centre is eventually white (`Cylinders.finite_prefix_allows_white`, from `Rule30Certificates.HybridDenseControl`).
  - Every finite prefix also extends, by finitely many white cells, to one on which every completion breaks a proposed period `p` after `T` at column `j` (`Cylinders.finite_prefix_forces_break`).

**Not proved.** Problem 1. Whether ordinary Rule 30's east keeps breaking periods at white centre ticks is open.

**Layout.** Three catalogue modules, each declaring its row's headlines, and ten support modules.
- **Namespaces.**
  - The research namespaces `DrivenWindow` and `DrivenWest` become `Rule30DrivenWindow` and `Rule30DrivenWest` under `Ruliology.CellularAutomata`. `WindowLog` and `WireLog` stay inside `Rule30DrivenWindow`.
  - The left-edge module uses `Rule30DrivenLogWindow`.
  - The hybrid's modules use `Rule30HybridNinety`, with `TailNinety`, `TailControl`, `DenseControl` and `Cylinders` inside it.
- **Two merges.**
  - The white-phase theorem joins `Rule30DrivenWindow`.
  - The hybrid centre theorem and the cylinder constructions, as the section `Cylinders`, join `Rule30HybridNinety`.

  So each row declares its own headlines, and `Ruliology.lean` imports every module.
- **Edits.**
  - References to `DrivenWest.*` name `Rule30DrivenWest.*`, and the selective opens are fully qualified.
  - `TailControl.fill` loses `private`, because a public definition uses it.
  - Two docstrings cite Galindo's entry by its current id.

  Nothing else changes. The [script and map](https://github.com/ghywel/rule30reset/tree/main/research/phase2/toy-hunt/rung4/kit-pr) that make these edits are in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `46066f9`.
- **Build.** All thirteen modules build with no warnings, and `lake build Ruliology` passes on this branch. A deliberately broken proof fails the build.
- **Stock partial checks.** Each passes with standard axioms only:
  - `Rule30DrivenWindow` with its five row headlines (49 constants);
  - `Rule30DrivenLogWindow` with its three (29 constants);
  - `Rule30HybridNinety` with its five (68 constants).

  The standalone `leanchecker` passes on all thirteen modules.
- **Portal.** The entry carries the same Lean in its `Rule30Submission` namespaces. It passed the portal's kernel replay at the verifier's revision, with standard axioms only.
- **Catalogue.** The module files go from 608 to 621, and `Rule30PrizeKit.lean` gives the new count. Main's text said 606, because #592 and #594 each added one file. The three rows are at the head of the table.

**Portal entry.** [R30-20261206-71f4c7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.**
  - AIOvernight's `Rule30LeftReset`, `Rule30LeftUnbounded`, `Rule30FrontLaw` and `Rule30WhiteSpacing`, extended by G.P.J.W. Quint and Gemini.
  - Mateo Molina's `Rule30EffectiveCyclicStrips` (R30-20261203-f82eb8).
  - Dusty Galindo and OpenAI Codex's `Rule30ReusableWire` (R30-20261206-b5fe6a, #594).
  - The kit's `Rule30Jen` and `Rule30FiniteConfigs`.
  - **Closest earlier result:** `Rule30DrivenEdgeRepetition` (#537), by bair82 with OpenAI Codex and ChatGPT.
    - It carries the cyclic-strip method to every positive finite left half with arbitrary forcing at its low bit. With forcing `e ∧ ¬c`, that left half is the west of a driven history here.
    - Its `driven_factor_repetition_deficit` then gives `b + M < 2a` for each driven history separately, past an age that may depend on the forcing.
    - `Rule30DrivenWindow` adds one explicit age for every east, and the rates.
  - **Related window bounds:**
    - David Condrey's `Rule30DrivenLeftWindows` (R30-20261110-8eccec);
    - Molina's `Rule30ChiralVacuumDuality` (R30-20261204-2aa087);
    - Quint's `Rule30SubluminalBorders` (R30-20261205-010908) and `Rule30CurtisHedlundShift` (R30-20261204-c8b5bc).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
