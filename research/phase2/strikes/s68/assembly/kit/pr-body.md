Adds `Rule30Strikes` and `Rule30StrikePeriods`, with their imports and catalogue rows: the connected clusters of black cells, joined through sides, and the periods of the walks that make them up.

Below a black cell the colour is the opposite of its left neighbour. So exactly one of these two cells is black, and the *strike* from a black cell moves to it: left if black, otherwise down.

**`Rule30Strikes`, for any initial row**
- `join_iff_next`, `linked_iff_meet`: every join of two black cells is a step of the strike, so two black cells are in one cluster exactly when their strikes meet.
- `one_outlet`: if the rows down to `T` have white cells arbitrarily far west, each cluster of that part has one black run in row `T`.
- `cluster_convex`, `reaches_column`: clusters do not interleave in a column or a row. With a white left half every strike crosses every column to its west.
- `turns_agree_iff`, `turns_realize`: the first `n` turns and the `n` cells to the left of the start determine each other, for every right half.
- `barrier_separates`: a path of white cells that moves at most one column a row separates clusters.

**`Rule30StrikePeriods`, for a row with a leftmost black cell**
- `follows_iff_return`, `return_iff_black_copy`: a strike has period `P` (in the end it is `P` rows down and `P` cells west after `2P` steps) exactly when the row up to one of its cells returns once at lag `P`. Finitely many black cells decide this.
- `period_cut`: for each `P > 0` one diagonal that has turned white separates the strikes with period `P` from the others, from some row on.
- `confined_iff_dyadic`, `every_dyadic_period`: a strike stays within a bounded distance of the left edge exactly when its periods are the multiples of a power of two, and every power of two occurs. `linked_follows`: the period belongs to the cluster.
- `confined_iff_age`: an explicit test for one cell at a time.
- `all_confined_iff_column`: every strike is confined exactly when infinitely many confined clusters meet a given column.
- `follows_iff_next_row`, `edge_cut`, `seed_confined_iff_cuts`: on the right edge of the single seed the strikes with period `P` are the first `E(P)`, and every strike of the seed is confined exactly when the numbers `E(2^k)` are unbounded.

**Reused from the kit**
- `Rule30ClockReach.recurrent_copy` and `Rule30RootedWhiteReturns.first_clock_loss` for the white diagonal where a period is first lost.
- `Rule30DiagonalRuns.dvd_two_pow`, `Rule30RightPeriods.dvd_two_pow_succ`, `Rule30LightCone.evol_window` and `evol_flip_leftmost`, and `Rule30FiniteConfigs`.
- `Mixing` in `equivalents` has the fair-coin law for cells along a fixed path that never moves right. Here the path picks its next cell by what it reads.

Whether every strike of the single seed is confined is open. Nothing here decides a prize problem.

There are no finite tables. Each module builds in about 1 s on an M5. `lake build` succeeds on `402ede6` (1051 jobs). `Check.lean` passes on all 21 public theorems of each module, with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-20261228-5a2608](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
