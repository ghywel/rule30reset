This adds `Rule30Settling`. Fix a bi-infinite row through a site r and vary everything east of r. The module counts the completions for which some column is eventually constant, and shows that the count is all, one or none. It then moves r along one row and reads off exactly when a leftmost black cell first exists, and how far from the first changed cell it can be.

### What it proves

- `completions`, `two_easts_iff`: either every completion has a settled column, with one checkerboard phase and one deadline per site for all of them, or exactly one does, or none does. Two different completions that settle, at any sites, dates and colors, already give the first case.
- `initial_iff`, `unique_iff`: the test at tick 0. Column j settles to b iff the far west is the checkerboard of the matching phase, or b is white and the row is a ring of period 1 or 3·2ⁿ that turns white by tick 2^p−1. Exactly one completion works iff the fixed half repeats a block all the way to r and that block's ring turns white.
- `cut_profiles`, `cutoff_iff`: along one row, over all cuts r, the count is always all, always one, always none, or one up to d−1 and none from d, where d is the first site at which the row differs from the lost completion.
- `moving_cut_iff`, `edge_dates`, `edge_iff`: the last case happens iff a leftmost black cell exists at some tick, and the ticks with one are those at which the lost completion is all white. Tick 0 is included, and the row may have infinitely many black cells to the west before that date.
- `hidden_change`, `edge_window`: one tick moves the first difference from a row of spatial period p at most 2p sites east. So the edge at tick t lies between d−t and d+2pt.
- `edit_jen`: at most one column of such a row is eventually periodic, even with different periods.

### How

- **Necessity.** A black column gives the western checkerboard by `black_tail_sync`. A white one gives it by `white_tail_sync` if its eastern neighbor is ever black again, and otherwise `white_pair_run_forces_gap` makes the whole row white.
- **Extinction.** The row before the first white one is all black (`white_pair_episode_has_black_slab`). `black_image_ancestry` gives the period and `depth_cap_global` the ring clock. Two periodic rows that agree on a western half are equal, so at most one completion dies.
- **The edge.** Rewinding a white western half reaches tick 0 or a black half. `black_slab_periodic_ancestry` on longer and longer intervals then gives the periodic background.
- **The window.** By `pre_agree_left` two adjacent cells and the next row determine everything to their west. Four pairs of parents under one output have at most three western pairs, so among x at s and y at s, s+p and s+2p two histories merge, which contradicts the first difference at s.

### Relation to the catalogue

- `Rule30AlternatingPreimageSync` (arbitrary onset, both colors) and `Rule30MultiStrainHealing` (invasion) supply the two halves of the checkerboard case. `Rule30VacuumGapAncestry`, `Rule30PeriodicRightPreimage` and `Rule30PeriodicPreimageDepth` supply the extinction case, and `Rule30FiniteConfigs` the transfer of Jen's theorem.
- `hidden_change` extends `Rule30CheckerboardLock.pre_clean_left` from the checkerboard, where 2p = 4, to every spatially periodic row. By `Rule30CheckerboardLock.front_exact` the eastern bound is attained there over any number of ticks. `Rule30HealingBound.front_ge` is a sharper western bound.
- `Rule30FiniteConfigs` treats rows that start with a leftmost black cell. Here the rows are arbitrary, and the module finds the date from which that applies.
- Nonconstant eventual periods of the single seed's center remain open.

### Checks

On `89a5cce` with core Lean 4.35.0 the module builds with warnings as errors, and the whole catalogue builds with it (`lake build Ruliology`, 936 jobs). Compiled alone it takes about 0.6 s and 0.34 GB on an M5 laptop. The stock partial check passes on 12 headlines (157 constants) with no new axioms. The headlines use `propext`, `Quot.sound` and `Classical.choice`. A planted absent headline fails, and the standalone `leanchecker` passes. A dependency check from the 12 headlines finds only a generated equation outside them. The catalogue count in `Rule30PrizeKit.lean` is left for the merge batch, and the row ends the table *Added in the kit*.

[Rule 30 Prize entry {PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
