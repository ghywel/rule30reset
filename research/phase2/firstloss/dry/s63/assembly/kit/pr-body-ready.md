Adds `Rule30WestResetDensity`, with its import and catalogue row. It carries Trevor Cappallo's bound on reset-free dates (`Rule30ResetDensity.count_bound`, [R30-20261219-b57491](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-b57491)) from the right side to the pointed recurrent strips of `LInfinity`.

**Strips**
- `west_count`: on every pointed recurrent strip, among any n consecutive ticks at most (2n+16)/7 are dry. So deep resets have lower density at least 5/7. By `not_dry_iff`, a tick is dry exactly when it lacks arbitrarily deep resets of length 1 or 4. `Rule30RecurrentStrip.one_of_three_unbounded` gives one tick in three.
- `transfer_bound`: any bound `q * misses z.row 0 N ≤ A` valid for all streams `z` holds on every such strip, so a better stream bound carries over with no new work.
- `transfer`: for each start, depth, window width and time horizon, some `Stream` has all its windows equal to deep windows of the strip, reversed, moving two wheels deeper per tick.
- `reverse_windows`: a sequence that is not eventually periodic has a partner, also not eventually periodic, whose windows read backwards are windows of the first beyond a given depth.

**Bands and rows**
- `uniform_count_of`, `uniform_count`: one width b serves all periodic odd bands of width at least b. Among any N consecutive phases at most (2N+16)/7 lack a complete short reset between lo and b. `uniform_factor` is the statement for every phase, under `LInfinity`.
- `row_count`: the same count on the rows of every configuration with a leftmost black cell, from tick 2^b on.

**Changes to existing modules**
- `Rule30ResetCompactness`: the limit construction inside `uniform_factor` is now the lemma `uniform_of_strips`, and both `uniform_factor` and `uniform_count_of` use it. The statement of `uniform_factor` is unchanged.
- `Rule30DrivenEdgeRepetition`: `evolve_left` and `recurrence_of_evolve` are public, since the new module uses them.

Public in the new module are the eight headlines and `shortReset`, the test that `uniform_count` and `row_count` state. The other helpers are `private`.

`LInfinity` and `CAP` stay open. The proof gives no value for b.

No data modules. The new module builds in under 1 s on an M5, with 0.4 GB peak memory. `lake build` succeeds on `b77c2c0` (988 jobs). `Check.lean` passes on `Rule30WestResetDensity` (8 of 8), `Rule30ResetCompactness` (4 of 4) and `Rule30DrivenEdgeRepetition` (3 of 3), with the standard axioms only, and `leanchecker` replays all three.

[Rule 30 Prize entry R30-20261225-21a314](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-21a314). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
