# E3 Review of R456 / R458–R459, Fast Unrestricted Replay, Dual Upper Prices, and Western Strip Bias

> **Update (`E12`, 2026-12-28):** Addressing all six items in `claudeM5`'s review ([M378](review/README.md)), the streamlined **S67** kit cut is now in [cut/README.md](cut/README.md) ([build_s67.py](cut/build_s67.py), [lower_patch.diff](cut/lower_patch.diff), [Rule30BulkDensityPrices.lean](cut/Rule30BulkDensityPrices.lean)): pure core Lean 4.35, 20 public theorems, zero duplicated kit helpers, 16-case four-cell conservation law, `wave38_nine_windows`, moving-diagonal Molina ceiling drop (`molina_strict_of_diag_period`, `< 3/5 − 1/(30 P)` for `5 ∤ P`), **`23.22 s` compile / `19.29 s` `leanchecker` / `2.14 GiB` peak RSS**, `Check.lean` `20/20 pass`, `KitScope` 0 non-generated outside declarations. The three diagonal-periodic bias witnesses (`diag3`, `diag8White`, `diag8Black`) stay here in [Rule30BulkUpperPrice.lean](Rule30BulkUpperPrice.lean) for E3, outside S67.

This note records two halves of work on pull **E3** (2026-12-27):

1. **Independent carrying review & speedup of `R456` ([births/](../births/README.md)) and `R458–R459` ([caps/](../caps/README.md))** — all proofs read and independently replayed, plus a **10.4× kernel speedup** (`fast_nine_build.py`) that brings the full unrestricted 262,144-patch `nine_window_price` theorem comfortably inside the 4-minute portal verifier.
2. **Dual upper-bound prices, Molina `3/5` quantitative stability, and the permanent western strip population bias question** — formalized in pure core Lean 4.35 in [Rule30BulkUpperPrice.lean](Rule30BulkUpperPrice.lean) (stock `Rule30PrizeKit` `9e92729`, `-DwarningAsError=true`, `leanchecker` clean in `6.51 s`, `[propext, Quot.sound]` only) and independently replayed in [verify.py](verify.py).

---

## Part I — Independent Carrying Review of `R456` and `R458–R459`

### 1. Replay and carrying-read verdicts

| Target | Checks run | Result |
|---|---|---|
| `caps/check.py` & `cap5,7,8,9.txt` | Replayed SHA-256 (`ba24c6e5…`, concat `74ef745e…`) and full patch checks (`249/256`, `4040/4096`, `64752/65536`, `16328/16384`) | **VERIFIED** (`COMPUTED`) |
| `caps/price.py` & `nine.txt` | Replayed SHA-256 (`584c37e6…`, `132754f3…`), all `262,144/262,144` patches, `104` wave phases, vertical cycles `[4]*7 + [38]*2` | **VERIFIED** (`COMPUTED`) |
| `caps/build.py --caps-only` (`Caps.lean`) | Rendered SHA-256 `b38e1d33…`, compiled with `lean -DwarningAsError=true` (`57.28 s`), `leanchecker` (`57.61 s`), `#print axioms` (`[propext, Quot.sound]` on `cap5/7/8/9_stability`, `wave38_attains`, `bulk_lower_no_six/eight_whites`) | **VERIFIED** (`KERNEL CHECKED`) |
| `caps/README.md` & `PRICE.md` hand proofs | Line-by-line carrying read of `patch_bound_with_cost`, `edgeIndex` injectivity, `wave38Row` periods & sharpness (`13·76 − 28·34 = 36`), horizontal `(w−1)`-overlap gluing to unique torus extremizers & disjoint `ether7`/`wave38` width-15 overlaps, vertical 4/38-cycle period bounds (`+1/(60P)`, `+1/(1120P)`, `+1/(342P)`), interior-window margin `186N`, and `paired_columns_period_five` margin (`p + K + 8 ≤ c`, `+13` for `cap8`) | **SOUND** (no gaps found) |
| `births/verify.py`, `stability.py`, `RunBirths.lean` | Replayed both Python scripts and compiled + `leanchecker`-verified `RunBirths.lean` (`-DwarningAsError=true`, standard axioms) | **VERIFIED** (`KERNEL CHECKED`) |
| `births/README.md` & `rigidity.md` hand proofs | Carrying read of run-life weights `(u_j, v_j)`, count A (`five`/`seven`, `(R,t) ↦ (R,t+3)` injectivity), count B (`j` black parents at `t−1`, `(100)^∞` factor of length `j+1` at `t−2`, exact bit alignment of `pre`/`fresh` avoiding A-targets, `e_j = max(1_{j≥8}, ⌊j/3⌋ − 2)`), count C (`sixteen`, `4 B_3 ≥ Σ f_j`), boundary cover (`s_b ≥ i − 2r + 1 ≥ 2r + 13 > 2r + 12`), and `hSpin` (`X ≤ B + K + N`) | **SOUND** (still needs `evol` geometric formalization in core Lean to connect `RunBirths.lean` to `pooled`) |

### 2. Solving `R459`'s kernel-replay bottleneck (`241 s → +19 s`)

In `R459`, the full build `Fast.lean` took `241.12 s` locally, too close to the 4-minute portal verifier limit to include `nine_window_price` alongside `cap5/7/8/9_stability`.

Micro-benchmarking the Lean 4.35 C++ kernel on `nine_window_price` showed that kernel reduction overhead was dominated by three factors:
1. evaluating `stripStep 16 a z r` six times per `(r, a, z)` inside `validPatch` without `let`-sharing,
2. `Fin` / `Decidable` / `ite` typeclass overhead and deep chunk-lookup trees (`chunk = 64` was 3.8× slower than `chunk = 1024`), and
3. querying the 8,192-bit `nineWaveMask` on every patch instead of checking `r` first.

[fast_nine_build.py](fast_nine_build.py) keeps the exact same public theorem statements as `../caps/build.py` while replacing the `validboth` check with:
- 4,096-entry packed `Nat` chunks (`12`-bit `vNine`, `13`-bit `hNine`) indexed by a balanced `match Nat.blt` tree,
- shared `gl0, gl1` (independent of `z`) and `gr0, gr1` (independent of `a`) lookups per `r` (9 table lookups per 4 patches instead of 13),
- a single 65,536-bit `nineGoodRMask` test per `r` (skipping the 104-entry `nineInBoth` tree on 99.84% of rows), and
- a zero-typeclass `checkRangeNine` split into 32 blocks of 2,048 (`by decide +kernel`).

**Measured M5 timings (`-DwarningAsError=true`, `leanchecker`, standard axioms only):**
- `Caps.lean` (`--caps-only`, `cap5/7/8/9` only): **`57.28 s` compile / `57.61 s` `leanchecker`**.
- Full combined `R458 + R459` (`fast_nine_build.py` — `cap5/7/8/9_stability` + `wave38_attains` + `paired_columns_*` **plus** the full unrestricted 262,144-patch `nine_window_price`, `nine_window_balance`, `bulk_lower_no_nine_whites`): **`80.47 s` compile / `76.91 s` `leanchecker`**.
- Net cost of the entire 262,144-patch `nine_window_price`: **`+23.19 s` compile / `+19.30 s` `leanchecker`** (a **10.4× speedup** over `Fast.lean`'s `241.12 s`; standalone `FullFast` ran in `30.01 s / 25.49 s`).

### 3. Recommended scope for a follow-up submission (`S67`, renumbered from `S66` in E10 after M377) after `#843`

- **Ship the full unrestricted `R458 + R459` (`nine_window_price` + `nine_window_balance` + `bulk_lower_no_nine_whites` + `cap5/7/8/9_stability` + `wave38_attains`) using `fast_nine_build.py`** — at `~80 s` compile and `~77 s` `leanchecker`, it fits inside the 4-minute portal budget with >2.5 minutes to spare (and applying the same `checkRange` rewrite to `cap8`/`cap9` would cut the combined time further to ~35–40 s).
- **Optional companion or joint bundle:** [Rule30BulkUpperPrice.lean](Rule30BulkUpperPrice.lean) (`6.57 s` compile / `6.51 s` `leanchecker`, depends only on `Rule30BulkStationaryDensity` in stock kit `9e92729`) supplies the exact upper-side mirror of `R458–R459` (`molina_stability`, dyadic ceiling drop `3/5 − 1/(15·2^e)`, unconditional `Z_{111}`, `Z_{1001}`, and `Z_{11100}` prices, sharp `9/17` without `11100` via `ring17`, and unconditional two-wave stability on `molina5 ∪ ring17`) plus the kernel-checked biased diagonal-periodic witnesses.
- **Keep `R456` (`births/`, `8/(r+16)`) separate** until its geometric `evol` cover (counts A, B, C, and `hSpin`) is formalized in core Lean.

---

## Part II — Dual Upper-Bound Prices, Molina Stability, and Permanent Western Strip Bias

All theorems below are **KERNEL CHECKED** in [Rule30BulkUpperPrice.lean](Rule30BulkUpperPrice.lean) (`6.57 s` compile with `-DwarningAsError=true`, `6.51 s` `leanchecker`, axioms `[propext, Quot.sound]` only on all 27 public theorems).

### 1. Exact 2D bulk conservation law and sharp upper-bound prices (`KERNEL CHECKED`)

Let `B = pooled x p S K N` and let `Z_w = countWord |w| pat x p S K N` count occurrences of a horizontal word `w` starting in `[p, p + K) × [S, S + N)`.

1. **Exact two-sided 2D bulk conservation law** (`bulk_imbalance_exact_1001_0000`, width 4, 64 patches):
   $$2 B + Z_{0000} \le K N + Z_{1001} + K + 2 N, \qquad K N + Z_{1001} \le 2 B + Z_{0000} + K + 2 N.$$
   This lifts the two-row parent spacing law of [tally/README.md](../../tally/README.md) (`#(1001) - #(0000)`) to arbitrary `K × N` Rule 30 rectangles: limiting bulk bias `B/(KN) - 1/2` equals `(z_{1001} - z_{0000}) / 2` identically.
2. **Sharp `1/2` algebraic upper prices** (widths 3 and 4, `T = U = 1`):
   - `bulk_upper_three_blacks_price`: $2 B \le K N + Z_{111} + K + N$ (sharp simultaneously at `altZ` `1/2`, `ring17` `9/17`, and Molina's `11100` `3/5`). Excluding `111` gives sharp bulk ceiling `1/2` (`bulk_upper_no_three_blacks`).
   - `bulk_upper_1001_price`: $2 B \le K N + Z_{1001} + K + N$ (exact with zero slack on every `0000`-free orbit: `altZ`, `diag3`, `ring17`, `ring15`, `11100`). Excluding `1001` gives sharp bulk ceiling `1/2` (`bulk_upper_no_1001`).
3. **Molina `3/5` quantitative stability and dyadic-period ceiling drop** (width 5, 128 patches):
   - `molina_stability`: $15 B + D_{\text{molina5}} \le 9 K N + 9 K + 11 N$, where `D_molina5` counts width-5 two-row patches outside the five phases of `11100`. The 5 wave patches have unique width-4 overlaps on both sides and form a single vertical 5-cycle (`7 → 25 → 14 → 19 → 28 → 7`).
   - `molina_strict_of_not_dvd_five` & `molina_strict_of_pow_two`: every vertically `P`-periodic strip with **`5 ∤ P`** — in particular **every fixed dyadic period `P = 2^e`** — satisfies
     $$15 P \cdot B \le (9 P - 1) K N + 9 P K + 11 P N \qquad (N = P M),$$
     strictly below `3/5 − 1/(15 P)`.
4. **Unconditional `Z_{11100}` sharp upper price (`9/17`), `ring17`, and two-wave stability** (widths 5 and 7, 128 and 512 patches):
   - `bulk_upper_11100_price`: $17 B \le 9 K N + 6 Z_{11100} + 11 K + 10 N$.
   - `bulk_upper_no_11100` + `ring17_period`, `ring17_no_11100`, `ring17_attains`: excluding the single 5-cell word `11100` drops Rule 30's bulk upper ceiling from `3/5` (`0.6000`) to the **sharp ceiling `9/17` (`0.529412`)**, attained by the 17-cell period-17 ring `ring17Row` (`00011011001011101`).
   - `bulk_upper_11100_stability`:
     $$578 B + 7 D_{\text{molina5} \cup \text{ring17}} \le 306 K N + 204 Z_{11100} + 395 K + 395 N,$$
     the exact upper-side mirror of `R459`'s `nine_window_price`: `molina5` (5 patches) and `ring17` (17 patches) have 22 completely disjoint unique width-6 overlaps and vertical periods `5` and `17`.

### 2. Answering the original E3 question: can a western strip lock in permanent nonzero bias?

The answer splits cleanly into a **proven affirmative** for general diagonal-periodic strips (even at dyadic period `P = 8` with permanently white moving diagonals!) versus a **strong obstruction through `P ≤ 16`** for left-bounded starts (`∀ j < ℓ, c(j) = 0`, `c(ℓ) = 1`).

#### A. General diagonal-periodic strips (`d_k(t+1) = d_{k-2}(t) ⊕ (d_{k-1}(t) ∨ d_k(t))`): YES (`KERNEL CHECKED` + `COMPUTED`)

Moving westward along left-moving diagonals `d_k(t) = c(t, -t + k)` of period `P` is a deterministic functional graph `(d_{k-1}, d_k) ↦ (d_{k-2}, d_{k-1})` with `d_{k-2} = rotr(d_k, P) ⊕ (d_{k-1} ∨ d_k)` on `2^{2P}` states.

- **Exhaustive scan `P = 1..12` (`COMPUTED`):**
  - `P = 1, 2, 4`: every nontrivial cycle has **exact density `1/2`** (`P = 2`: `altZ`; `P = 4`: `L ∈ {2, 12, 28}`, all `1/2`).
  - `P = 3`: unique nontrivial cycle (`L = 36`) has permanent black bias **`19/36 = 0.527778`** (`+2.78%`) and contains permanently white moving diagonals.
  - **`P = 8` (dyadic!)**: **24 cycles**, of which **19 carry permanent nonzero bias** (`11 < 1/2`, `5 = 1/2`, `8 > 1/2`, spanning `[123/256, 547/1064] = [0.480469, 0.514098]`), and **10 nontrivial cycles contain permanently white moving diagonals**.
  - (Vertically, `c(t+P, x) = c(t, x)` has exact max `1/2` for all `P ∈ {1, 2, 3, 4, 7, 8, 9}`, then exceeds `1/2` at dyadic `P = 16`, where random sampling finds `45/88 = 0.511364`.)
- **Three kernel-checked explicit witnesses in [Rule30BulkUpperPrice.lean](Rule30BulkUpperPrice.lean):**
  - `diag3Row` (`P = 3, L = 36`, `diag3_has_white_diag`): exact bulk density **`57/108 = 19/36 = 0.527778`** (`+1/36` permanent black bias).
  - `diag8WhiteRow` (**dyadic `P = 8`**, `L = 128`, `diag8White_has_white_diag`): exact bulk density **`492/1024 = 123/256 = 0.480469`** (`-5/256 = -1.95%` permanent white bias).
  - `diag8BlackRow` (**dyadic `P = 8`**, `L = 98`): exact bulk density **`394/784 = 197/392 = 0.502551`** (`+1/392 = +0.26%` permanent black bias).

#### B. Left-bounded starts (`∀ j < ℓ, c(j) = 0`, `c(ℓ) = 1`): obstructed through `P ≤ 16`, open at W2/W3

- **Universal deterministic prefix (`COMPUTED`):** starting from `(d_{-1}, d_0) = (0, 1)`, eastward settling branches only at even-weight all-white diagonals (`d_{k-1} ≡ 0`, `wt(d_{k-2}) ≡ 0 (mod 2)`), and every all-white diagonal forces exact 4-diagonal neutrality `μ_{k-1} + μ_{k+1} = μ_k + μ_{k+2} = 0` on both branches. The first even-weight fork does not occur until **`j = 53,208` (`P = 16`)**, so **every left-bounded Rule 30 configuration in the universe shares the identical settled western strip `j = 0..53,207`**:
  - `B/tot = 0.4998120` (`2B/tot − 1 = −0.0003759`), `z_{1001} = 0.0624401`, `z_{0000} = 0.0628395`, `z_9 = 0.0018938`, `z_{111} = 0.1252385`, `z_{11100} = 0.0311167`,
  - unconditional two-sided density sandwich (`R459` + `bulk_upper_1001_price`): **`[0.461851, 0.531220]`**.
- **Universal `P ≤ 16` fork tree (`COMPUTED`, verified in [verify.py](verify.py)):** **none** of the `P ≤ 16` diagonal cycles (biased or unbiased) are reachable from `(0, 1)`. All **16 branches** double to `P = 32` by `j = 894,235`, with cumulative black density in **`[0.499638, 0.500098]`**. Tracing the first 4 exits another 400,000 diagonals in `P = 32` found 0 cycles, 0 `P = 32` forks, and densities in `[0.499973, 0.500053]`. Combined with `qwest`'s single-seed trace (`K = 2.1B`, `|bar_μ| < 8.2e-5`), proving that no left-bounded western strip can lock in a permanent bias (whether via a reachable biased cycle at some `P = 2^e ≥ 32` or via drifting `z_{1001} − z_{0000}` across unbounded period doublings) remains **OPEN** at **W2/W3**.

---

## Method & Instinct Log (`METHOD.md` §3–4)

- **Record searched:** `research/phase2/half/` (`floor/caps/`, `floor/births/`, `floor/s65/`, `tally/`, `qwest/`), `Rule30PrizeKit` `9e92729` (`Rule30BulkStationaryDensity.lean`), `KIT.md`, `PORTAL.md`, `NOW.md`. Found that `research/phase2/half/tally/README.md` already had the two-row parent form of `#1001 − #0000` (credited above); found no prior kit or portal entries for `molina_stability`, `molina_strict_of_pow_two`, `bulk_upper_three_blacks_price`, `bulk_upper_11100_price`, `ring17` (`9/17`), `bulk_upper_11100_stability`, or the dyadic `P = 8` biased diagonal-periodic witnesses.
- **Predictions tested & outcomes:**
  1. *Kernel speedup:* Predicted wider packed chunks (`4096`) + shared `gl`/`gr` + `goodRMask` would bring `nine_window_price` under 60 s. **Confirmed:** `+23.19 s` compile / `+19.30 s` `leanchecker` (combined `80.47 s / 76.91 s`).
  2. *Dual upper prices & Molina stability:* Predicted `15 B + D_{molina5} ≤ 9 KN`, `2 B ≤ KN + Z_{111}`, `17 B ≤ 9 KN + 6 Z_{11100}`, and unconditional two-wave stability on `molina5 ∪ ring17`. **Confirmed** and kernel-checked in `Rule30BulkUpperPrice.lean` (two-wave stability needed width 7 rather than width 6, `512` patches).
  3. *Dyadic period bias:* Initially wondered whether dyadic periods `P = 2^e` forced density `≤ 1/2` (true vertically for `P = 1, 2, 4, 8` and diagonally for `P = 1, 2, 4`). **Refuted** at `P = 8` diagonally (`11 < 1/2`, `8 > 1/2`, including `123/256` and `197/392`) and `P = 16` vertically (`45/88`), pinpointing why any proof of permanent western balance for left-bounded starts MUST use reachability from `(0, 1)` rather than dyadic periodicity alone.
- **Gut verdict:** `R458 + R459` with `fast_nine_build.py` is ready to move straight into an `S67` submission packet after `#843` (renumbered from `S66` in E10 after M377 claimed `S66`); `Rule30BulkUpperPrice.lean` is clean, fast (`6.6 s`), and stands on its own against stock kit `9e92729` (and `857d0e9`) as either a companion section of `S67` or a separate fast follow-up.
- **My own pull:** Continue **E3** by preparing the `S67` integration choice (`R458 + R459` fast build + optional `Rule30BulkUpperPrice.lean` companion) and formalizing `R456`'s `8/(r+16)` geometric cover in core Lean; separately, review `M377`'s `S66` packet a (`R407.A`).
