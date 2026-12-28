Adds `Rule30BulkDensityPrices`, with its import and catalogue row: what short words cost in the black count `B` of a `K × N` spacetime rectangle, for any initial row. `Z(w)` is the number of places in the rectangle where the word `w` begins. It continues `Rule30BulkLowerDensity` and Mateo Molina's `Rule30BulkStationaryDensity`.

**Bounds**

Each theorem is an explicit inequality for finite `K` and `N`. The limits below are for `K` and `N` both growing.

- `row_imbalance_exact`, `bulk_imbalance_exact`: `2B + Z(0000)` and `KN + Z(1001)` differ by at most `K + 2N`, from an identity for one row. So the density is at most 1/2 where `1001` or `111` is rare (`bulk_upper_1001_price`, `bulk_upper_three_blacks_price`). This is a four-cell form of the count used in `Rule30BulkLowerDensity`. No finite table is used.
- `nine_window_price`, `nine_window_balance`: `13KN ≤ 28B + 36 Z(0^9)` up to the boundary.
- `bulk_lower_no_nine_whites`: at least 13/28 without nine adjacent white cells. The module had this without eight. `paired_columns_period_five` applies it west of two adjacent columns of period five.
- `no_ten_whites_stability`, `bulk_lower_no_ten_whites`: at least 17/38 without ten.
- `bulk_upper_11100_price`, `bulk_upper_no_11100`: `17B ≤ 9KN + 6 Z(11100)` up to the boundary, so at most 9/17 without `11100`.
- `three_fifths_stability`: the ceiling 3/5 drops by a fifteenth of the frequency of patches, of two rows and five columns, that do not occur in the wave `11100`. For a strip that repeats every `P` ticks, with 5 not dividing `P`, it is at most `3/5 − 1/(15P)` (`three_fifths_strict_of_period`), and along a diagonal at most `3/5 − 1/(30P)` (`three_fifths_strict_of_diag_period`).

**Rows that attain them**
- `wave38_attains`, `wave38_no_ten_whites`, `wave38_nine_windows`: a wave of 38 cells with density 17/38, which also attains the price of nine white cells, as the ether does.
- `ring17_attains`, `ring17_no_11100`: a row of period 17 with density 9/17.

**Changes to an existing module**
- `Rule30BulkLowerDensity`: the sum of potentials is now a lemma of its own, `patch_sum_bound`, for any natural weight on the patches (`patchSum`). `patch_bound` follows from it with the same statement. Its helpers on waves and white runs that the new module uses are public instead of copied. No existing public statement changes.

**Reused from the kit**
- Finite sums are `Rule30PeriodTwoLadder.sumBelow`, words are `Rule30ParametricStripCertificates.encRowAt`, and the counts are `Rule30BulkStationaryDensity.pooled`.

Nothing here bounds the density of a single column.

The potentials are numerals in the source, checked by `decide +kernel`. The module builds in 28 s on an M5, with 1.4 GB peak memory. It checks its tables one at a time (`Elab.async false`), because memory freed by parallel checks can pile up on Linux. `lake build` succeeds on `402ede6` (1050 jobs). `Check.lean` passes on `Rule30BulkDensityPrices` (20 of 20) and on all 32 public theorems of `Rule30BulkLowerDensity`, with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-20261228-17d445](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-17d445). Gareth Herbert with Gemini (Google), GPT (OpenAI) and Claude (Anthropic).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
