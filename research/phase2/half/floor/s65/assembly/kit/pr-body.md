Adds `Rule30BulkLowerDensity`, with its import and catalogue row: lower bounds for the black count `B` of a stationary `K × N` rectangle, for any initial row, when long white runs are excluded. It is the companion to the ceiling 3/5 in Mateo Molina's `Rule30BulkStationaryDensity` ([R30-20261202-fc86a2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2)).

**Bounds**

A limiting density here is a lower limit as `K` and `N` both grow. Each theorem is an explicit inequality for finite `K` and `N`, and asks that long white runs be absent from a slightly wider rectangle and from the tick after it.

- `bulk_lower_no_white_run`: without `2r + 1` adjacent white cells (`r ≥ 2`), the limiting density is at least `3/(r + 4)`. At `r = 2` this is 1/2. No finite check is used.
- `bulk_lower_no_six_whites`, `bulk_lower_no_eight_whites`: without six it is at least 12/25, without eight at least 13/28.
- `bulk_lower_of_black_mass`: without `L`, at least a constant times `L^(log 3/log 2 − 2)`, from `Rule30LocalBlackMass.black_mass`.
- `patch_bound`: integer potentials on patches of two rows bound the black count, for any condition on the words. The two sharp bounds use it.

**Rows that attain them**
- `altZ_attains` (1/2), `wave25_attains` (12/25) and `ether7_attains` (13/28, the ether of `Rule30Ether`), each with its longest white run.
- `ring23_attains`: a ring of 23 cells with period 138, longest white run ten and density 21/46, below 13/28. Runs of eight and nine are open.

**Where the condition holds**
- `paired_columns_bulk_lower`, `paired_columns_period_le_three`, `paired_columns_period_four`: west of two adjacent columns of a common period `P`, the left one black at least once, by `Rule30PairedColumnRuns.zero_run_le`. The limiting density is at least `3/(P + 3)` for `P ≥ 3`, `1/2` for `P ≤ 3` and `13/28` for `P = 4`.
- `settled_strip_bulk_lower`: inside a settled strip of a row with a leftmost black cell, by `Rule30SettledRepeats.lemma_B3_sharp`, the general bound with `r = P`, so with `3/(P + 4)`. This is a finite estimate, since such a strip has a bounded width for each period.

**Reused from the kit**
- The count at one cell is `Rule30AntitheticGreenAndTauberian.spin_step`, the checkerboard is `Rule30MultiStrainHealing.altZ`, and finite sums are `Rule30PeriodTwoLadder.sumBelow`.
- `patch_bound` uses `Rule30ParametricStripCertificates.EncAt` and `Rule30PaddedWords.encAt_unique`.

**Change to an existing module**
- `Rule30BulkStationaryDensity`: `score_congr`, `score_append`, `score_upper` and `pooled_append` are public, since the new module uses them. No statement or proof changes.

Public in the new module are the 18 headlines, the two conditions `NoWhiteRun` and `NoWhiteRunOn`, and three rows. The other helpers are `private`.

The single seed is not known to limit its white runs, so nothing here concerns the centre column.

No data modules: the potentials are 6 and 96 numerals in the source, checked by `decide +kernel`. The module builds in 7 s on an M5, with 2 GB peak memory. `lake build` succeeds on `9e92729` (1005 jobs). `Check.lean` passes on `Rule30BulkLowerDensity` (18 of 18) and on all 13 public theorems of `Rule30BulkStationaryDensity`, with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9). Gareth Herbert with Gemini (Google), Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
