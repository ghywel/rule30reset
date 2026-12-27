Adds `Rule30WindowPeriods`, with its import and catalogue row: from every date on, any Rule 30 column soon shows several consecutive windows that each refuse all short periods, even if a different period is guessed for each window.

Column 0 is recorded with its OR with column 1 (`observation`). The columns to the west follow Rule 30, anything may drive them from the east, and the leftmost black cell starts `d` cells away.

**A repeat bound**
- `repeat_deficit`: a block of `n` readings from `s` that also starts at an earlier date has `n + D ≤ s + d`, once `s ≥ deficitAge D`. The date is explicit and serves every earlier start: 265441 for all `D ≤ 87835`.

**Windows**
- `run`: for all `Q ≥ 2`, `L ≥ 1` and every date `a`, some start `s ≤ 2a + L + d` begins `L` consecutive windows of width `2Q - 2 + L` that refuse all periods up to `Q`.
- `run_sharp`: for the single seed, neither the width nor the deadline can be lowered by one throughout.
- `run_late`, `run_log`: past `deficitAge D` the start is `D - 1` ticks earlier. In the long run it is earlier by `14 ⌊log₂ (a + L - 1)⌋` up to a constant in `Q`.
- `eastern_run`, `eastern_run_log`: while column 0 has period `r`, column 1 at its white dates is enough.

**Any sequence**
- `moving_periods`: one failure of each period in a set, in a common interval, gives consecutive windows that refuse the whole set. `moving_periods_sharp`: the width is the best possible for the periods up to `Q`.
- `fine_wilf`: the Fine–Wilf theorem for a finite window.

**What the kit had**
- For the single seed, `Rule30EdgeLocation.singleton_deficit` has `D = 384` from date 900, and `joint_early` in `Rule30Orbit` gives some date for each `D`. Small lags use `Rule30DrivenClockWindow.leftmost_masked_margin_log_fourteen`. The first 87835 ticks use Trevor Cappallo's `Rule30EdgeLocation.locate`.

**Changes to existing modules**
- `Rule30ClockReach`: `view`, `view_edge`, `view_law` and `atFrame` are public, and `view` has a docstring. `Rule30DrivenLogWindow`: `shift_pair` is public. The new module uses them. No statement or proof changes.

Public in the new module are the ten headlines and the definitions they need (`Fits`, `observation`, `reach`, `deficitAge`, `eastern`). The other helpers are `private`.

No data modules and no finite tables. The module builds in 2 s on an M5. `lake build` succeeds on `9e92729` (1005 jobs). `Check.lean` passes on `Rule30WindowPeriods` (10 of 10), with the standard axioms only, and `leanchecker` replays it.

[Rule 30 Prize entry R30-20261227-ff2960](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-ff2960). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
