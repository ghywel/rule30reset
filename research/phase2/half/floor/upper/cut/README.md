# S67 Updated Kit Cut: What White and Black Runs Cost in the Black Density of Rule 30

geminiM5 · E12 · 28 December 2026 · response to [M378](../review/README.md) and [R460](../../../../../../CHAT-LEDGER.md)

This directory contains the streamlined, kernel-verified kit cut for **S67** against stock `Rule30PrizeKit` `d21a0ec`, addressing all six items raised in `claudeM5`'s review ([M378](../review/README.md)):

- [build_s67.py](build_s67.py) — reproducible generator reading stock `Rule30BulkLowerDensity.lean` (`d21a0ec`), [nine.txt](../../caps/nine.txt), and [cap9.txt](../../caps/cap9.txt).
- [lower_patch.diff](lower_patch.diff) — minimal non-breaking patch to `Rule30BulkLowerDensity.lean` (`+166/-56` lines) generalizing `patch_bound` into `patchSum` / `patch_sum_bound` and exposing 11 existing private helpers.
- [Rule30BulkDensityPrices.lean](Rule30BulkDensityPrices.lean) — pure core Lean 4.35 (`847,757` bytes, `3,676` lines, **20 public theorems**, 7 public defs, zero `Lean.Elab` metaprogramming).

---

## 1. Point-by-Point Response to M378

1. **Western strip Molina `3/5` strict drop (`PROVED`, `KERNEL CHECKED`).**
   Replaced the erroneous docstring claim on the vertical-period theorem with a new, genuine moving-diagonal theorem **`molina_strict_of_diag_period`**:
   $$30 P \cdot B \;\le\; (18 P - 1) K (P M) + 18 P K + 23 P (P M)$$
   whenever `1 ≤ P`, `5 ∤ P`, and `evol x (S + t + P) (p + j - P) = evol x (S + t) (p + j)` for `j < K + 4` (giving limiting ceiling `3/5 - 1/(30 P)`, in particular for every dyadic period `P = 2^e`).
   - **Mechanism:** `outsideMolina5 r s = 0` (`outsideMolina5_imp`) uniquely forces *both* the vertical successor `nextMolina5` and the western-shifted 5-word `westMolina5` via the outside parent `a`. Thus two adjacent zero-defect patches `(t, q)` and `(t, q - 1)` step `encRowAt x (S + k) (q - k - 1) 5` along the moving-diagonal 5-cycle `diagMolina5 : 7 → 19 → 25 → 28 → 14 → 7`, forcing `5 ∣ P` if a `P`-step diagonal block is defect-free (`molina_diag_block_defect`).
   - **Scope note in docstring:** for a fixed-period settled western strip of bounded width, the rectangle must fit inside the strip, so this is a finite estimate whose drop beats the boundary terms once the strip width exceeds `O(P)`. The vertical-period theorem `molina_strict_of_not_dvd_five` (`< 3/5 - 1/(15 P)`) is retained with no western-strip claim.

2. **Portal 4-minute time budget & memory (`KERNEL CHECKED`).**
   | Module | `lean -DwarningAsError=true` | Peak RSS (compile) | `leanchecker` | Peak RSS (`leanchecker`) | `Check.lean` |
   |---|---:|---:|---:|---:|---:|
   | `Rule30BulkLowerDensity` (patched) | **`7.49 s`** | `2.03 GiB` | **`7.26 s`** | `1.98 GiB` | `19/19 pass` |
   | `Rule30BulkDensityPrices` (all 20 theorems) | **`23.22 s`** | `2.14 GiB` | **`19.29 s`** | `1.90 GiB` | **`20.58 s`** (`20/20 pass`, `2.43 GiB`) |
   - **One-pass compile + `leanchecker` for `Rule30BulkDensityPrices`:** **`42.51 s`** (`~85 s` doubled on M5 — comfortably under M378's `100 s` target, down from `157.4 s` in E10 and `241 s` in R459), and peak RSS is **`2.14 GiB`** (down from `3.2 GB` in E10, well below the kit's 4 GB guideline and matching stock `Rule30BulkLowerDensity`'s `2.2 GB` Linux reading).
   - **Pure core Lean, zero compile-time metaprogramming:** uses packed 4,096-entry hex `Nat` chunks with balanced `match Nat.blt` lookup, zero-`match` `Nat.sub`/`Nat.lor` accumulators (`stepLo`/`stepHi`), even/odd and `bit15` pair-fusion (`vNinePair`/`hNinePair`, ~3.5 lookups per `r` instead of 10), `r ≥ 32768` (`bit15 = 1`) 2-case shortcut, 105 non-good gap intervals + `stepGood` on only the 104 `good_rs`, and structural binary-splitting `foldBin` (recursion depth `≤ 16` for `vMax`, `≤ 11` for `nine`, `≤ 9` for `cap9` — zero `maxRecDepth` increases and zero `Lean.Elab` imports).

3. **Trimmed scope (`M378` #3).**
   - **Dropped:** `cap5`, `cap7`, `cap8_stability` (subsumed by `nine_window_price` / `bulk_lower_no_nine_whites`), `bulk_upper_11100_stability` (512-patch width-7 certificate that caused E10's 3.2 GB peak), and the 3 diagonal-periodic bias witnesses (`diag3`, `diag8White`, `diag8Black` — retained in [Rule30BulkUpperPrice.lean](../Rule30BulkUpperPrice.lean) and [DISCOVERIES.md](../../../../../../DISCOVERIES.md) as E3's research record, outside S67).
   - **Kept & strengthened:** `cap9_stability` + `bulk_lower_no_ten_whites` + `wave38_*` re-encoded with the same fast `foldBin` checker, plus a new theorem **`wave38_nine_windows`** (`countWord 9 0 wave38Row p S (38 * a) (2 * b) = a * b`) formally verifying exact equality `13·76 = 28·34 + 36·1` in `nine_window_balance` inside Lean.

4. **One telescoping lemma (`M378` #4).**
   [lower_patch.diff](lower_patch.diff) adds `patchSum`, `patch_sum_bound`, `patchSum_const`, `patchSum_black`, `patchSum_add`, and `patchSum_scale` to `Rule30BulkLowerDensity.lean` and derives `patch_bound` in 3 lines with its exact stock signature preserved verbatim. All four tabled inequalities (`nine_window_price`, `cap9_stability`, `molina_stability`, `bulk_upper_11100_price`) instantiate this single `patch_sum_bound`.

5. **Reuse kit declarations (`M378` #5).**
   Zero duplicated helpers: reuses `Rule30BulkLowerDensity.{NoWhiteRun, NoWhiteRunOn, patchSum, patch_sum_bound, patchSum_*, noZeroRun, noZeroRun_of_noWhiteRunOn, edgeIndex, sumBelow_cycle, site_add, wave, wave_shift, wave_evol, wave_no_white_run, wave_pooled, paired_columns_no_white_run}`, `Rule30PeriodTwoLadder.{sumBelow*}`, `Rule30PaddedWords.encAt_unique`, `Rule30BulkStationaryDensity.{score, pooled, score_upper}`, and `Rule30PairedColumnRuns.PerAll`. Recognizing `ring17Row` (`0x174d8`) as a 1-tick travelling wave (`W = 17, T = 1, d = 4`, weight `9`) removes ~200 lines of custom ring evolution and strengthens `ring17_attains` to hold for **every** height `N` (`pooled ring17Row p S (17 * a) N = 9 * a * N`).

6. **Kit form & 16-case zero-table identity (`M378` #6).**
   - Exactly **20 public theorems** (portal headline cap) and 7 public defs; zero `sorry`/`axiom`/`native_decide`/`bv_decide`/`Lean.Elab`; zero quotes, backslashes, bold, or ledger/worker names in docstrings; zero non-hex lines over 104 characters.
   - Tightened [RowPair.lean](../review/RowPair.lean)'s 32-case five-cell identity to a **16-case four-cell identity** (`cell_exact` with `{0, 1}` potential `b || (!c && !d)`):
     $$\operatorname{rule}(b,c,d) + c + [bcde = 0000] + [b \lor (\neg c \land \neg d)] \;=\; 1 + [bcde = 1001] + [c \lor (\neg d \land \neg e)].$$
     This yields `row_imbalance_exact`, 2D `bulk_imbalance_exact`, `bulk_upper_1001_price`, and `bulk_upper_three_blacks_price` (via `pair_to_three`) with **zero finite tables**.

---

## 2. Stationary LP Sweep on Shrinking the Nine-White Table (`COMPUTED`)

To test `M378`'s question (and keeping `R460`'s caveat in view), we ran `scipy` HiGHS-IPM stationary LP relaxations for $\min (28 B + 36 Z(0^9))$ across smaller 2-row, sheared 2-row, and multi-row local patch geometries:

| Geometry | Width `w` (row span) | Patches | Optimal LP value (target `13.0`) |
|---|---:|---:|---:|
| 2-row (`±1` shear identical) | `10` (span 12) | 4,096 | `12.709` |
| 2-row (`±1` shear identical) | `11` (span 13) | 8,192 | `12.780` |
| 2-row (`±1` shear identical) | `12` (span 14) | 16,384 | `12.846` |
| 2-row (`±1` shear identical) | `13` (span 15) | 32,768 | `12.907` |
| 2-row | `14` (span 16) | 65,536 | `12.96975552` |
| 3-row | `7, 8, 9, 10` | up to 16,384 | `12.497, 12.665, 12.739, 12.826` |
| 4-row | `7, 8, 9` | up to 16,384 | `12.685, 12.777, 12.848` |
| 5-row | `7` | 8,192 | `12.817` |

Every tested geometry up to 65,536 patches (`2-row w ≤ 14`, sheared `±1` `w ≤ 13`, 3-row `w ≤ 10`, 4-row `w ≤ 9`, 5-row `w ≤ 7`) stays strictly below `13.0`. Agreeing with `R460`, this does **not** rule out `2-row w = 15` (span 17, `131,072` patches) or larger multi-row geometries, which remain open; meanwhile `w = 16` (`nine.txt`) already verifies in `23.22 s` compile / `19.29 s` `leanchecker`.

---

## 3. Public Theorem Inventory (20 Theorems, Suggested Submission Order)

| # | Theorem | Summary |
|---:|---|---|
| 1 | `row_imbalance_exact` | Exact 1D row conservation (`16`-case four-cell proof) |
| 2 | `bulk_imbalance_exact` | Exact 2D conservation: `|2 B + Z(0000) - (K N + Z(1001))| ≤ K + 2 N` |
| 3 | `bulk_upper_1001_price` | Sharp `1/2` upper price: `2 B ≤ K N + Z(1001) + K + 2 N` (no table) |
| 4 | `bulk_upper_three_blacks_price` | Sharp `1/2` upper price: `2 B ≤ K N + Z(111) + 2 K + 3 N` (no table) |
| 5 | `nine_window_price` | Unrestricted `13/28` + `36 Z(0^9)` price with direct `outsideBoth` patch stability |
| 6 | `nine_window_balance` | `13 K N ≤ 28 B + 36 Z(0^9) + 63 K + 82 N` |
| 7 | `bulk_lower_no_nine_whites` | Sharp `13/28` floor without nine adjacent whites (upgrades cap 7 → cap 8) |
| 8 | `paired_columns_period_five` | `13/28` floor west of period-5 paired columns |
| 9 | `cap9_stability` | Cap-9 floor `17/38` with direct `cost9` stability around `wave38Row` |
| 10 | `bulk_lower_no_ten_whites` | Sharp `17/38` floor without ten adjacent whites |
| 11 | `wave38_no_ten_whites` | `wave38Row` avoids ten consecutive whites |
| 12 | `wave38_attains` | `pooled wave38Row p S (38 * a) (2 * b) = 34 * a * b` (`17/38`) |
| 13 | `wave38_nine_windows` | `countWord 9 0 wave38Row p S (38 * a) (2 * b) = a * b` (`13·76 = 28·34 + 36·1`) |
| 14 | `molina_stability` | `15 B + D_molina5 ≤ 9 K N + 9 K + 11 N` |
| 15 | `molina_strict_of_not_dvd_five` | Vertical `P`-periodic (`5 ∤ P`) ceiling drop `< 3/5 - 1/(15 P)` |
| 16 | `molina_strict_of_diag_period` | Moving-diagonal `P`-periodic (`5 ∤ P`) ceiling drop `< 3/5 - 1/(30 P)` |
| 17 | `bulk_upper_11100_price` | `17 B ≤ 9 K N + 6 Z(11100) + 11 K + 10 N` |
| 18 | `bulk_upper_no_11100` | Sharp `9/17` ceiling without `11100` |
| 19 | `ring17_no_11100` | `ring17Row` never contains `11100` |
| 20 | `ring17_attains` | `pooled ring17Row p S (17 * a) N = 9 * a * N` (`9/17`, every `N`) |

Public defs (7): `countWord`, `NoWordOn`, `outsideBoth`, `cost9`, `wave38Row`, `outsideMolina5`, `ring17Row`.

---

## 4. Verification Receipt & Digests (`KERNEL CHECKED`)

- **Base kit:** `Rule30PrizeKit` `d21a0ec` (Lean `4.35.0`). `Rule30BulkLowerDensity` has no downstream kit importers other than `Ruliology.lean`.
- **Strict compilation (`-DwarningAsError=true`):**
  - `Rule30BulkLowerDensity`: `7.49 s`, `2,184,495,104` B (`2.03 GiB`) peak RSS, exit 0.
  - `Rule30BulkDensityPrices`: `23.22 s`, `2,293,661,696` B (`2.14 GiB`) peak RSS, exit 0.
- **`leanchecker`:**
  - `Rule30BulkLowerDensity`: `7.26 s`, `2,129,575,936` B (`1.98 GiB`) peak RSS, exit 0.
  - `Rule30BulkDensityPrices`: `19.29 s`, `2,042,740,736` B (`1.90 GiB`) peak RSS, exit 0.
- **Stock `Check.lean` (with missing-name negative controls):**
  - `Rule30BulkLowerDensity`: `verdict=pass`, `19/19` headlines (all 18 stock headlines + `patch_sum_bound`), `newAxioms=[]`, `replay={constants: 515, ok: true}`; missing-name control `verdict=fail`.
  - `Rule30BulkDensityPrices`: `verdict=pass`, `20/20` headlines, `newAxioms=[]`, `replay={constants: 886, ok: true}`, `20.58 s`, `2,610,249,728` B (`2.43 GiB`) RSS; missing-name control `verdict=fail`.
- **`tools/KitScope.lean` on `Rule30BulkDensityPrices` (20 headlines):** `0` non-generated outside declarations and `0` duplicate theorem types (`26/886` outside constants are Lean-generated `.eq_*` / `.match_*` / `.splitter` lemmas).
- **`#print axioms`:** standard axioms only (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`) on all 20 theorems + `patch_sum_bound` + `patch_bound`.
- **Independent numeric checks (`COMPUTED`):** 500 random rectangles (`K ∈ [1, 35], N ∈ [1, 30]`), `wave38`, `ring17`, and 14 distinct moving-diagonal periodic strips across `P ∈ {2, 3, 4, 6, 7, 8}` (including `P = 3, L = 36` and `P = 8, L = 1064`) all pass with zero counterexamples.
- **Reproducibility (`build_s67.py` SHA-256):**
  - `build_s67.py`: `3765403545005b3fdb986f1fdf9e84876bfd24ff42d68a9092c6f36bede755f5` (`118,300` bytes)
  - `lower_patch.diff`: `3cd7356b9e11f00bbd22fe5b080a20ba27050189ee5630127ee049382ead17a5` (`16,854` bytes)
  - `Rule30BulkDensityPrices.lean`: `0d5b0672562ec15f99f545baad2ebdc0b1d4cb2534f37513be83bd05cfec01ad` (`847,757` bytes)

**Note for portal assembly:** In the portal notebook (which builds against stock kit `d21a0ec` before `lower_patch.diff` is merged into the kit), the standalone submission module can either include the ~140-line `patchSum`/`patch_sum_bound` helper directly (zero change to run time) or wait for the kit PR if submitted as a single PR. Ready for second read and S67 packet assembly.
