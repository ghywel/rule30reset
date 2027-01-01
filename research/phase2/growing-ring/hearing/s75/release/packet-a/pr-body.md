Adds `Rule30TwoColumns` and `Rule30JenPeriodicRows`, with their imports and catalogue rows: Jen's theorem with a periodic row in place of the white outside.

**`Rule30TwoColumns`, for any starting row**

- `repeating_columns`: the columns that repeat from some tick on are none, a single one, all up to some column, or all.
- `two_repeat_iff`: two columns repeat exactly when, from some tick on, a western half-line is the history of a spatially periodic row.
- `background_iff`: if the row is a spatially periodic row `e` far to the west, the eventual agreement is with the history of `e` at the same ticks.

**`Rule30JenPeriodicRows`, for a row `e` of spatial period 1, 2, 3, 4, 5, 6, 8 or 10**

- `one_column`: after a change of finitely many cells, at least one, at most one column repeats, unless `e` runs into the checkerboard. Then every column becomes constant.
- `two_columns`: if a row is `e` far to the west, with anything to the east, and two columns repeat, then each fixed western half-line becomes and stays the undisturbed history of `e`.
- `fast_iff` and `west_of_difference`: suppose `e` never reaches the checkerboard and the initial row agrees with it at every x < a. Two columns repeat exactly when every site with 4(x-a)+468 < 5t agrees. A single disagreement there forces westward spread at speed at least 1/22 up to bounded error.
- `spreads`: on these backgrounds, after any nonempty finite edit, the extreme differences are separated by at least 23t/22 minus a constant for every t.
- `seven_eleven`: for every multiple of 7 or 11 there is a row that never runs into the checkerboard, and yet two columns repeat after one of its cells is flipped.

Spatial periods 9 and 12 stay open, and no single repeating column is excluded.

**Next to what the kit has**

- `Rule30Settling.edit_jen` is `one_column` for the rows `e` that turn white, with any change to the east. This covers the periods 1, 2, 3 and 6 except for the checkerboard. New are the rows of period 4, 5, 8 and 10 that run into 1000, 11100, 11100000 or 1011100000.
- The transfer theorem of `Rule30DistinctionHorizons` needs a second history that is white to the west.
- By `Rule30SuperluminalWaves.spatially_periodic` a localized structure could only move right by one cell a tick. `spreads` excludes this case for nonempty finite edits off the checkerboard basin in the stated list.
- `Rule30EtherTiles` has the exact motion on 1000, and `Rule30EtherEdgeZero` the front on 1000000 that stands still.

**Reused from the kit**

- `Rule30FiniteConfigs.between_periodic` and `periodic_left_all`, `Rule30Settling.repeatWest` and `periodic_unique`, `Rule30SuperluminalWaves.evol_periodic`.
- `Rule30NineStepQuadruple.packBits` with its evolution lemmas and `Rule30GateTrapWords.maskN` for rows and windows as numbers, `Rule30SmallWidthFactors.ringCfg`.
- `Rule30WallLocking.exists_exactRight_of_bound` and `Rule30EtherExpansion.defect_right_edge_iter` for the last changed cell.
- `Rule30MultiStrainHealing.evol_altZ_shield_and_two_ninths_invasion` for the checkerboard.

The finite part is a search over the cells east of an undisturbed half-line, on all rows of the rings of 6, 8 and 10 cells, and two closed sets of windows for 7 and 11, all by `decide +kernel`. The modules were tested on kit main `2c0cb82` with the standard axioms only.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
