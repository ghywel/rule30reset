Adds `Rule30BlackAncestorCensus`, with its import and catalogue row, and extends `Rule30VacuumGapAncestry`. Rows that come before a wide black interval repeat every 192 cells, at every depth up to 1,015,809, and this bounds white runs in every column.

**The census**

- `black_slab_period`: if any row is black on `[l, r]` after `h` ticks, `1 ≤ h ≤ 1015809`, and `r − l ≥ 12h + 1343220`, it has period 192 on `[l − h, r − 12h − 1343220]`, whatever lies outside.
- `black_ancestor_period`: every row that is all black after `h` ticks has period 192.

Up to a shift there are at most 39 such rows at each depth. The source holds the deepest 39. The elaborator steps them forward and keeps every 4,096th level as literals (the same pattern as `Rule30UniformEntry`), and the kernel recomputes every step. Each tick also checks that no other predecessor exists, by an isolated black cell, by a block `0 1^(3k+1) 0`, or by exhibiting the second of at most two predecessors (`Rule30InverseSpatialPeriod.two_predecessors`).

**White runs**

- `white_every_column`: in any column of any configuration with a leftmost black cell, a white run of length `L` from age `a`, at distance `m` from the edge, has `5L + 4H ≤ 5m + 400` for `96 ≤ H ≤ 1015809`, `2H + 1 ≤ a` and `15H + 1343223 ≤ m`.
- `white_seed`, `white_seed_far`: at the center of the single seed, `L + 812568 ≤ a` from `a = 16580358`.

`Rule30ClockReach.seed_log` has `14⌊log₂ a⌋ + 87656` in place of 812568. The new margin is larger from `a = 2993793` until `⌊log₂ a⌋ = 51780`, and does not grow.

**Changes to `Rule30VacuumGapAncestry`**

- `slab_edge_margin` is the edge margin for every row with a leftmost black cell. `singleton_slab_edge_margin` keeps its statement and is now a corollary, so there is one proof.
- `white_edge_margin` and `white_run_of_slab_period` take any depth `H`, period `p` and eastern loss `C` for the rows before a black interval, so a deeper census or a proof for all depths can be used directly. They use `Rule30AlternatingPreimageSync.rewind` and `white_initial_profile`.

Public in the new module are the five headlines. Everything else is `private`.

The new module builds in 25 s on an M5, with 2.1 GB peak memory; its 62 kernel checks each cover four stretches of 4,096 ticks. I have no Linux time, so the build-time table in `lean/README.md` has no row for it. On `d21a0ec` it builds, and so does every module that imports `Rule30VacuumGapAncestry`, directly or through others. I did not build the whole catalogue. `Check.lean` passes on `Rule30BlackAncestorCensus` (5 of 5) and on all 34 public theorems of `Rule30VacuumGapAncestry`, with the standard axioms only, and `leanchecker` replays both. No theorem or definition in the two modules repeats one in the modules they import.

[Rule 30 Prize entry R30-20261228-61b036](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-61b036). Gareth Herbert with Claude (Anthropic).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
