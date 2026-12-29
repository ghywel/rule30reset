Adds `Rule30WhiteRunPrices`, with its import and catalogue row: what white runs of every length cost in the black count `B` of a `K × N` spacetime rectangle, for any initial row. `Z(w)` is the number of places in the rectangle where the word `w` begins, as in `Rule30BulkDensityPrices`.

**Bounds**

Each theorem is an explicit inequality for finite `K` and `N`. The boundary terms are left out here.

- `white_run_law`: `2 Z(0^m) ≤ (n + 1)(Z(1^m) + Z(0^(m + 2n)))` for all `m` and all `n ≥ 1`. The row before `0^m` has `0^(m + 2)`, or `1^m` with a black cell among the next two, and the number of these black words is convex in `m`. No finite table is used.
- `five_white_price`: `KN ≤ 2B + Z(0^5)`. Both coefficients are best possible, by `altZ` and by the white row.
- `black_five_price`, `black_seven_price`: `5 Z(1^5) ≤ B` and `7 Z(1^7) ≤ B`.
- `white_run_price`: `14KN ≤ (r + 29)B + 7r Z(0^(2r + 1))` for every `r ≥ 2`, from the four above.
- `bulk_lower_no_long_white_run`: without `2r + 1` adjacent white cells the lower limit of the density is at least `14/(r + 29)`.
- `paired_columns_floor`: west of two adjacent columns of a common period `P ≥ 3`, the left one black at least once, it is at least `14/(P + 28)`.

**Next to what the kit has**
- `Rule30BulkLowerDensity.bulk_lower_no_white_run` has `3/(r + 4)`, which is better only at `r = 2`. `paired_columns_bulk_lower` has `3/(P + 3)`, better only at `P = 3`. Both use no finite table, so they stay as they are.
- For up to nine white cells, `Rule30BulkDensityPrices.bulk_lower_no_nine_whites` has the better 13/28.

**Changes to an existing module**
- `Rule30BulkDensityPrices`: `patchSum_word`, `countWord_eq_zero_of_noWordOn` and `encRowAt_eq_iff` become public, so that there is one copy. No statement changes.

**Reused from the kit**
- `patch_sum_bound`, `NoWhiteRunOn` and `paired_columns_no_white_run` from `Rule30BulkLowerDensity`, and `countWord` from `Rule30BulkDensityPrices`.
- `Rule30VacuumGapAncestry.white_predecessor` is a neighbour: it has one direction of the row before a white run, from row 0. The proof here needs the exact count.

Nothing here bounds the density of a single column.

The three tables have 256, 1024 and 2048 patches, checked by plain `decide +kernel`. The module builds in about 3 s with 0.7 GB on an M5. `lake build` succeeds (1070 jobs). `Check.lean` passes on all 7 public theorems, and on all 23 of `Rule30BulkDensityPrices`, with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-20261229-8c5c33](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-8c5c33). Gareth Herbert with Gemini (Google), Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
