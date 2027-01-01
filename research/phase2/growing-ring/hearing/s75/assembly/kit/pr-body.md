Adds `Rule30TwoColumns` and `Rule30JenPeriodicRows`, with their imports and catalogue rows: Jen's theorem with a periodic row in place of the white outside.

**`Rule30TwoColumns`, for any starting row**

- `repeating_columns`: the columns that repeat from some tick on are none, a single one, all up to some column, or all.
- `two_repeat_iff`: two columns repeat exactly when, from some tick on, a whole half-line is the history of a spatially periodic row.
- `background_iff`: if the row is a spatially periodic row `e` far to the west, that row is `e` itself.

**`Rule30JenPeriodicRows`, for a row `e` of spatial period 1, 2, 3, 4, 5, 6, 8 or 10**

- `one_column`: after a change of finitely many cells, at least one, at most one column repeats, unless `e` runs into the checkerboard. Then every column becomes constant.
- `two_columns`: if a row is `e` far to the west, with anything to the east, and two columns repeat, then every half-line becomes and stays the undisturbed history of `e`.
- `spreads`: unless `e` runs into the checkerboard, the changed stretch is wider than `t + W` at some tick `t`, as late as one likes, for every `W`. So a finite change is never a localized structure.
- `seven_eleven`: for every multiple of 7 and of 11 there is a row that never runs into the checkerboard, and yet two columns repeat after one of its cells is flipped.

Spatial periods 9 and 12 stay open, and no single repeating column is excluded.

**Next to what the kit has**

- `Rule30Settling.edit_jen` is `one_column` for the rows `e` that turn white, with any change to the east. This covers the periods 1, 2, 3 and 6 except for the checkerboard. New are the rows of period 4, 5, 8 and 10 that run into 1000, 11100, 11100000 or 1011100000.
- The transfer theorem of `Rule30DistinctionHorizons` needs a second history that is white to the west.
- By `Rule30SuperluminalWaves.spatially_periodic` a localized structure could only move right by one cell a tick. `spreads` excludes this case on the rows above.
- `Rule30EtherTiles` has the exact motion on 1000, and `Rule30EtherEdgeZero` the front on 1000000 that stands still.

**Reused from the kit**

- `Rule30FiniteConfigs.between_periodic` and `periodic_left_all`, `Rule30Settling.repeatWest` and `periodic_unique`, `Rule30SuperluminalWaves.evol_periodic`.
- `Rule30NineStepQuadruple.packBits` with its evolution lemmas and `Rule30GateTrapWords.maskN` for rows and windows as numbers, `Rule30SmallWidthFactors.ringCfg`.
- `Rule30WallLocking.exists_exactRight_of_bound` and `Rule30EtherExpansion.defect_right_edge_iter` for the last changed cell.
- `Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion` for the checkerboard.

The finite part is a search over the cells east of an undisturbed half-line, on all rows of the rings of 6, 8 and 10 cells, and two closed sets of windows for 7 and 11, all by `decide +kernel`. `Rule30TwoColumns` builds in under a second and `Rule30JenPeriodicRows` in 5 s on an M5. `lake build` succeeds on `8457a64` (1316 jobs). `Check.lean` passes on the 7 theorems with the standard axioms only, and `leanchecker` replays both modules.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
