Adds `Rule30RingEdges`, with its import and catalogue row: beside which left sides the right half alone excludes a repeating column.

`Rule30RightHalfReach` describes the columns `c` that the right half alone excludes. Every right half makes what `c` sees of it repeat (`RightHalfForces`), and then no column of a row with a leftmost black cell ends in `c` (`excluded`). Such a row is white far to the west. This module treats every other left side.

**The two halves**

- `excluded_needs_ring`: if a column of any row ends in such a `c`, then west of some site the whole history repeats in space, from the first tick on. So the exclusion holds beside every left side that does not repeat in space.
- `excluded_at_edge`: beside some rows that repeat in space it fails, for every such `c`. A finite change of such a row `e` has the column `c`, next to any prescribed cells on the right. West of some site the change never shows, and up to the column all columns repeat (`AtEdge`).

**What follows**

- `rings_unbounded`: the spatial periods of these rows `e` have no bound. So the exclusions do not extend to all but finitely many spatial periods either.
- `alone_or_at_edge`: every repeating column is the only one in some row, or stands at such an edge.
- `AtEdge.moves`: `e` does not stand still, unless `c` becomes constant.
- `trap_at_edge`: a single trap is enough, also beside a column that is not known to be excluded.
- `one_left_side`, `long_runs_at_edge`: if a column starts black, with at least nine cells in every black run that ends, exactly one left side fits it, beside every right half. With period `P` its row `e` returns after `P` ticks.
- `ring_to_the_west`, `two_columns`: the general lemma. If a column and what it sees repeat, or two columns repeat, then west of some site the whole history repeats in space. The repetition has at most `4 ^ (T + P)` cells.

No new word is excluded, and no column is shown to be the only repeating one in some row.

**Next to what the kit has**

- `Rule30RightHalfReach.excluded` is the case of a row that is white far to the west. `reach` gives the first case of `alone_or_at_edge`, and `traps_dense` the traps.
- `Rule30WestwardChains.realized` has a left half for each column with long black runs. `one_left_side` adds that there is only one, and `long_runs_at_edge` that it repeats in space.
- `Rule30NineBlackWall` shows, without a period, that the right half drops out beside long black runs.
- Single left sides that repeat in space are in `Rule30EtherWallWitness` (7 cells), `Rule30PeriodTwoNoFloor` (9 and 14) and `Rule30NineTenthsRing` (155).
- `two_columns` is close to `Rule30TwoColumns.two_repeat_iff` of #996. That one is an equivalence from some tick on. This one starts at the first tick.

**Reused from the kit**

- `Rule30RightHalfReach.traps_dense`, `causal_seen`, `seen_eq` and `reach`, `Rule30Realization.realize`, `Rule30FiniteConfigs.between_periodic`.
- `Rule30Settling.repeatWest`, `periodic_unique`, `same_left` and `has_iff`, `Rule30PeriodicPreimageDepth.snapshot_same`, `Rule30LeftUnbounded.lcmAll`.
- `Rule30WestwardChains.gate`, `mask_periodic`, `chain_succ` and `blocks`.

There is no certificate. The module builds in half a second. `lake build` succeeds on `a2dbf4d` (1,345 jobs). `Check.lean` passes on the 10 theorems with the standard axioms only, and `leanchecker` replays the module.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
