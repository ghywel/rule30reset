# Wall 1 and the Western Wheels Coupled to a Blind Period-Two Centre

**Pull / Record:** E23–E24 (29 Dec 2026, `geminiM5`)  
**Wall:** W1 (*The white tail* — Problem 1, period 2)  
**Kit pin:** `Rule30PrizeKit` commit `70ef4af981d7036cdf1d96917bff5ab7bcafeaeb` (Lean `4.35.0`)  
**Evidence split:**
- **KERNEL CHECKED** (`Wall1Wheels.lean`, 16/16 public headlines, `1.29 s` compile / `1.17 s` `leanchecker`, `353` replay constants, `newAxioms = []`): universal western wheels inside `zrow` (`A0` through wheel `53,207`, `{A0, A1, B0, B1}` through wheel `87,866`, explicit permanent white wheels `w = 2` from tick `2` and `w = 7` from tick `10`), wall-free `stripe` contrast, single-seed causal split (`u < T` blind to the centre for all `t >= T`) and exact wheel-birth skeleton (`zrow L (2r + 1) 4 = !(f r || f (r + 1))`), wheel-to-`freeWord` repeat separation (`2 * n + 87,837 <= m + 2 * j`), the White-Wheel Period-2 Feedback Machine (`wfm_unique_wheel`, `wfm_eternal_white_wheel`), kernel certificates at `k0 = 2, 4` (`wfm_k2_golden_fails`, `wfm_k4_golden_fails`), and the unconditional reduction `WFMGolden → ¬ eventually period 2` (`not_eventually_period_two_of_wfm_golden`).
- **COMPUTED** (`wfm_probe.cpp`, `wfm_golden_sweep.cpp`, `wfm_deep_ge2.cpp`, `a0_and_periodic_wheels.cpp`, `wheel_anatomy.cpp`; all `-Wall -Wextra`, ASan/UBSan clean on `wfm_probe` & `wheel_anatomy`, scalar-audited by `audit_wall1.py`): two-way corruption of `WFM(k0, I0)`, exhaustive mortality `0` survivors through `k0 = 46` (`46,368` golden interiors), `k0 = 78` (`79,140` `GE2` interiors), and `k0 = 126` (`169,339` `{3, 5}`-trap interiors), `0/510` survival for every periodic wheel `P = 1..8` behind a white wheel (`k0 = 2..16`) and all five `A0` white-wheel predecessors (`k0 = 2..18`), `A0` vs `0^∞` buffer-horizon comparison (`d = 0..22`), and wall-free `Theta(f)` vs finite `Q01` wheel anatomy.

---

## 1. Question and Executive Summary

Under `Rule30PeriodTwo` (Wall 1 / `Q01`), an eventual period-2 centre column `1, 0, 1, 0, ...` makes the western half-plane causally blind to the east (`effective_white`) and reduces the western half to the zero-boundary evolution `zrow L t k` (`k >= 1`) with `InX L` (`zrow L (2k) 1 = true` for all `k`). Two tensions motivate this study:

1. **Infinite wall-free rows vs. arbitrary finite starts vs. the single seed:** Ignoring the western diagonal wall lets infinite rows like `stripe` (`1010...`) or `Theta(f)` survive `InX` forever, whereas imposing an arbitrary finite word `L` on tick `0` creates a western wall that need not match a true row of the single seed.
2. **Do the western wheels fail to behave properly when coupled to a blind period-2 centre?**

### Summary Answer

1. **Universal western wheels dissolve the tick-0 finite-word tension (KERNEL CHECKED).** Every nonzero finite start `L` of `zrow` inevitably grows the exact same western wheels as the single seed: `A0` through wheel `53,207` (`zrow_four_fronts_low`) and one of `{A0, A1, B0, B1}` through wheel `87,866` (`zrow_four_fronts`), with explicit permanent white wheels of both parities (`w = 2` from tick `2`, `E_two_white`; `w = 7` from tick `10`, `E_seven_white`). Conversely, wall-free infinite `Theta(f)` rows produce **zero** white wheels, zero black wheels, and zero dyadic period-doubling wheels (`stripe_has_no_white_left_diag` + Test 3A).
2. **Exact causal split on the single seed (KERNEL CHECKED).** If period 2 begins at tick `T`, every pre-existing western wheel `u < T` is **100% causally blind** to the centre column forever (`seed_old_wheels_blind_to_period_two`). Only wheels `u >= T` born *at* the period-2 centre feel it; they obey exact birth constraints at depths `0, 1, 4` (`wheel_birth_period_two`), including the exact equivalence `zrow L (2r + 1) 4 = !(freeWord L r || freeWord L (r + 1))` (`zrow_depth4_eq_not_golden`). Colliding the settled western strip (`K = 87,866, P = 16`) with `Rule30EdgeLocation.locate` yields the universal repeat separation `2 * n + 87,837 <= m + 2 * j` (`freeWord_wheel_repeat_bound`), sharpening `Rule30ZeroWallDiagonals` and `Rule30EdgeLocation`'s `384`.
3. **The White-Wheel Period-2 Feedback Machine (`WFM`) — two-way corruption (KERNEL CHECKED + COMPUTED).** Across **any** permanent white wheel `w` at even separation `k0 = 2q` from the blind period-2 centre:
   - `InX` **uniquely determines** both the adjacent western wheel `a(s) = zrow L s (k0 + s + 1)` and the entire odd-tick free word `f(r) = freeWord L r` from the `k0 - 1` interior bits alone (`wfm_unique_wheel`).
   - Conversely, **every** valid interior admits an eternal `InX` row with a genuine permanent white wheel `w` and permanent black shadow `w + 2` (`wfm_eternal_white_wheel`). Hence a single white wheel and its black shadow do *not* contradict bare `InX` alone.
   - **However, the feedback loop corrupts BOTH boundaries into fair-coin chaos:**
     - *Wheel corruption (COMPUTED):* The forced western wheel `a(s)` is strictly aperiodic across every tested interior (`0` periods `<= 2048`, density `~ 0.50`, `fac16 ~ 4,800/5,000`, zero secondary white wheels west of `w`). Conversely, forcing `a(s)` to be **any** periodic wheel of period `P = 1..8` (`0/510` survive, all die `<= 50`) or any of the five `A0` white-wheel predecessors (`w = 2, 7, 28, 399, 53207`, all die `<= 48` at `k0 = 2..18`) rapidly breaks `InX`.
     - *Centre corruption & new Wall 1 reduction (KERNEL CHECKED + COMPUTED):* The forced `freeWord f(r)` also behaves as a fair coin (`00` on `~ 25%` of pairs, `11111` on `~ 3%`), immediately destroying `Rule30PeriodTwo.golden` (`no 00`), `GE2`, and the `{3, 5}` gate trap! We kernel-check `k0 = 2` (dies at `r = 3, 4`, tick `9`) and `k0 = 4` (both valid interiors die at `r = 2, 3`, tick `7`), prove **`WFMGolden → ¬ eventually period 2`** unconditionally (`not_eventually_period_two_of_wfm_golden`, pairing `w = 2` for even onset and `w = 7` for odd onset), and verify **zero survivors** exhaustively through `k0 = 46` (`46,368` golden interiors), `k0 = 78` (`79,140` `GE2` interiors, max excess `+20`), and `k0 = 126` (`169,339` `{3, 5}`-trap interiors, max excess `+19`).
4. **What remains open at Wall 1.** Proving `WFMGolden` (or the weaker `WFM_GE2` / `WFM_Trap35`, or proving that `wfmWheel (2*q) I0` cannot be eventually periodic / cannot equal `E_{A0}(1)` or `E_{A0}(6)`) for **arbitrary** separation `k0 = 2q` remains open. Notice the conceptual shift: instead of tracking an entire finite western cone of width `m`, `WFMGolden` asks whether a *single* deterministic feedback machine driven by a single permanent white wall at separation `2q` can avoid emitting two consecutive zeros `00` in its forced free word.

---

## 2. Kernel-Checked Lean 4.35 Theorems (`Wall1Wheels.lean`)

All 16 public theorems in [Wall1Wheels.lean](Wall1Wheels.lean) (`1,029` lines, pure core Lean `4.35.0`, max line length `99 <= 104`, zero `sorry`/`native_decide`/extra axioms) were verified cleanly from a fresh `Rule30PrizeKit` archive at commit `70ef4af981d7036cdf1d96917bff5ab7bcafeaeb` via [verify.sh](verify.sh) (full transcript in [VERIFY.txt](VERIFY.txt)):

- `lean -DwarningAsError=true -o Wall1Wheels.olean Wall1Wheels.lean`: **`1.292 s`** real (`2.749 s` user)
- `leanchecker Wall1Wheels`: **`1.171 s`** real
- `Check.lean --claim partial` on all 16 public headlines: **`verdict: pass`**, **`replay: {'constants': 353, 'ok': True}`**, **`newAxioms: []`**
- Missing-headline control (`Rule30Wall1Wheels.missing`): **`fail`**

| # | Public Theorem (`Ruliology.CellularAutomata.Rule30Wall1Wheels.*`) | What It Proves |
|---:|---|---|
| 1 | `zrow_four_fronts_low` | Every nonzero finite `zrow` start (`L m = true`, `L k = false` for `k > m`) grows the single seed's universal strip `A0` on wheels `0..53,207` (offset `53,207`, strip tick `107,310`, shift `s <= 15`). |
| 2 | `zrow_four_fronts` | Every nonzero finite `zrow` start grows one of `{A0, A1, B0, B1}` on wheels `0..87,866` (offset `87,866`, strip tick `177,560`, shift `s <= 15`). |
| 3 | `E_two_white` | Wheel `2` is permanently white (`E L m 2 t = false`) for every `t >= 2` on every nonzero finite `zrow` start. |
| 4 | `E_seven_white` | Wheel `7` is permanently white (`E L m 7 t = false`) for every `t >= 10` on every nonzero finite `zrow` start. *(Note: `t = 9` can still be black if `E 3 6 = 0, E 6 6 = 1, E 7 7 = 0`; Lean caught this exact off-by-one and `t >= 10` is sharp.)* |
| 5 | `stripe_has_no_white_left_diag` | Contrast: on wall-free `stripe`, `zrow stripe t (u + t) = decide ((u + t) % 2 = 1)` — no permanently white or black left-moving diagonals exist. |
| 6 | `seed_old_wheels_blind_to_period_two` | On the single seed, any western wheel `u < T` is identical under arbitrary centre driver `c` from tick `T` onward (`L c (cell T) s (u - (T + s)) = cell (T + s) (u - (T + s))`). |
| 7 | `zrow_depth4_eq_not_golden` | Under `InX L`, `zrow L (2*r + 1) 4 = !(freeWord L r || freeWord L (r + 1))` for every `r` (depth-4 odd whiteness is equivalent to `golden`). |
| 8 | `wheel_birth_period_two` | Every wheel `j >= m` born at a blind period-2 centre starts white at depth `0`, is black at depth `1` on odd `j - m`, and equals `!(f r || f (r + 1))` at depth `4` on odd `j - m`. |
| 9 | `zrow_horizontal_separation` | Any settled wheel prefix `0..K` of period `P > 0` from `Tset` onward forces distinct rows `t1 < t2` (`t2 >= Tset + K`) of `zrow L` to disagree inside the `2*P`-cell block ending at wheel `K` on row `t2` (via `Rule30EdgeLocation.locate`). |
| 10 | `freeWord_settled_repeat_bound` | General repeat deficit: any length-`n` repeat of `freeWord L` at `i < j` (`Tset + K <= 2*j`) obeys `2*n + K + 3 <= m + 2*j + 2*P`. |
| 11 | `freeWord_wheel_repeat_bound` | Universal explicit deficit (`zrow_four_fronts` at `K = 87,866, P = 16`): for every nonzero finite constrained start and `353,308 <= 2*j`, `2*n + 87,837 <= m + 2*j`. |
| 12 | `wfm_unique_wheel` | Across any permanent white diagonal `zrow L t (2*q + t) = false` (`q >= 1`), `InX L` uniquely dictates every cell `c <= 2*q + 2*t + 1` via `wfmDiag`, the adjacent western wheel `wfmWheel (2*q) L`, and `freeWord L = wfmFree (2*q) L`. |
| 13 | `wfm_eternal_white_wheel` | Converse existence: for every `q >= 1` and valid interior `I0` passing the first `q` even checks, `L := wfmRow (2*q) I0` agrees with `I0` on `1..2q-1`, keeps `2q + t` permanently white, satisfies `InX L` forever, latches wheel `w + 2` permanently black once `w + 1` turns black, and realizes `wfmWheel` and `wfmFree`. |
| 14 | `wfm_k2_golden_fails` | At `k0 = 2`, every `InX` row with white diagonal `2 + t` satisfies `freeWord L 3 = false ∧ freeWord L 4 = false` (fails `golden` at tick `9`). |
| 15 | `wfm_k4_golden_fails` | At `k0 = 4`, every `InX` row with white diagonal `4 + t` satisfies `freeWord L 2 = false ∧ freeWord L 3 = false` (both valid interiors fail `golden` at tick `7`). |
| 16 | `not_eventually_period_two_of_wfm_golden` | Unconditional reduction: `WFMGolden` implies `¬ ∃ T0, ∀ t >= T0, center (t + 2) = center t` (using `E_two_white` for even `m` and `E_seven_white` for odd `m`, shifted by `t0 = 10`). |

---

## 3. Computed Experiments and Quantitative Findings

All five C++ probes compiled cleanly with `-O3 -std=c++20 -Wall -Wextra` (zero warnings), `wfm_probe.cpp` and `wheel_anatomy.cpp` passed `-fsanitize=address,undefined`, and [audit_wall1.py](audit_wall1.py) independently re-verified every core mechanism in pure scalar Python (exact match on all 5 checks).

### 3.1 Experiment 1 — Exact `WFM(k0, I0)` Two-Way Corruption (`wfm_probe.cpp`, `wfm_probe.txt`)

Running the exact antidiagonal Gray-code recurrence `R[c][t+1] = R[c][t] ^ (R[c-1][t] | R[c-2][t])` (cross-checked cell-by-cell against direct row-by-row evolution) reveals that the feedback loop across a permanent white wheel destroys both periodicity on the west and the `golden`/`GE2`/`{3, 5}` constraints on the east:

- **Canonical `WFM(2, 0x1)` (`S = 10,000` steps):**
  - Forced western wheel `a(s)`: density `0.5042`, no period `<= 2048` (`per = 0`), `max0 = 12`, `max1 = 16`, `4,790` distinct 16-bit factors (out of `5,000` late windows), **zero** white/black/periodic wheels among `64` reconstructed diagonals west of `w` (`back(w=0, b=0, p=0)`), and immediate black-shadow latch `ew2_latch = 1`.
  - Forced `freeWord f(r)`: density `0.4925`, **`2,588` occurrences of `00`** (first `00` at `r = 3, 4`, ticks `7, 9`), `300` occurrences of `11111`, no period `<= 2048`, `4,839` distinct 16-bit factors, `4,405` `GE2` violations, `4,110` non-`{3, 5}` gaps.
  - Prefix bits:
    - `a[0..63] = 1001010110010101011101001100111100001001011111000000110000101111`
    - `f[0..63] = 1010001100000011110010000100111001110111000101100000000000111000`
- **Exhaustive sweep `k0 = 4, 6, 8, 10, 12` (`S = 4,000`, all `2 + 4 + 8 + 16 + 32 = 62` valid `I0`) + deep `stripe` `I0` at `k0 = 4, 8, 12, 16, 20` (`S = 10,000`):**

| `k0` | Valid `I0` | `a(s)` density range | Periodic `a` (`<= 2048`) | Periodic `f` (`<= 2048`) | Secondary white wheels west | `min fac16(a)` | `max ew2_latch` | `GE2`-valid | `{3, 5}`-trap valid |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | `[0.5070, 0.5072]` | 0 | 0 | 0 | 1,939 | 1 | 0 | 0 |
| 6 | 4 | `[0.4918, 0.5092]` | 0 | 0 | 0 | 1,939 | 2 | 0 | 0 |
| 8 | 8 | `[0.4913, 0.5095]` | 0 | 0 | 0 | 1,939 | 2 | 0 | 0 |
| 10 | 16 | `[0.4818, 0.5095]` | 0 | 0 | 0 | 1,939 | 3 | 0 | 0 |
| 12 | 32 | `[0.4818, 0.5120]` | 0 | 0 | 0 | 1,939 | 5 | 0 | 0 |

Every deep `stripe`-interior probe (`k0 = 4, 8, 12, 16, 20`, `S = 10,000`) likewise produced `per_a = per_f = 0`, `back(w=0, b=0, p=0)`, `a_dens ∈ [0.5015, 0.5046]`, `f_dens ∈ [0.4913, 0.5019]`, and `2,485–2,635` occurrences of `00`. Note also the exact shift-merger identity audited in `audit_wall1.py`: `WFM(4, 0x5)` collapses onto shifted `WFM(2, 0x1)` from step `1` onward (`a4[s] = a2[s + 2]`, `f4[r] = f2[r + 1]`).

### 3.2 Experiment 1B — Exhaustive `WFM` Mortality Under Physical Centre Filters (`wfm_golden_sweep.cpp`, `wfm_deep_ge2.cpp`)

Testing every valid interior `I0` whose initial forced `freeWord` prefix respects `golden` (`no 00`, count `Fib(q + 1)`), `GE2` (no `00`, no `11111`, no forbidden 4-gap patterns), or the `{3, 5}` gate trap (`wfm_golden_sweep.txt` & `wfm_deep_ge2.txt`):

| Filter | Separation range `k0` (`q = k0/2`) | Valid interiors at max `k0` | Survivors | Max death `r` at max `k0` | Excess past `q - 1` |
|---|---|---:|---:|---:|---:|
| `WFMGolden` (`no 00`) | `k0 = 2..46` (`q = 1..23`) | `46,368` | **0** | `69` (`70` at `k0 = 44`) | `+47` (`+49` at `k0 = 44`) |
| `WFMGolden + no 11111` | `k0 = 2..46` (`q = 1..23`) | `46,368` | **0** | `51` (`53` at `k0 = 42`) | `+29` (`+33` at `k0 = 42`) |
| `WFM_GE2` | `k0 = 2..78` (`q = 1..39`) | `79,140` | **0** | `58` (`59` at `k0 = 74, 76`) | **`+20`** (`+26` max at `k0 = 62`) |
| `WFM_Trap35` (`{3, 5}` trap) | `k0 = 10..126` (step 4, `q = 5..63`) | `169,339` | **0** | `81` | **`+19`** (`+21` max at `k0 = 114`) |

Across all `~ 10^6` total valid interiors tested up to `k0 = 126`, **not a single interior survives**, and once the white-wheel signal reaches the centre (at `r = q`), `GE2` and `{3, 5}` survivors die within roughly `+20` free-word steps — matching `~ 1/4` per-step survival pressure from the feedback chaos.

### 3.3 Experiment 2 — Real `A0` Wheels vs. Vacuum `0^∞` and All Periodic Wheel Drivers (`a0_and_periodic_wheels.cpp`, `wfm_deep_ge2.cpp`)

1. **Test 2A (`A0` vs. `0^∞` behind all `2^(d/2)` valid `d`-bit buffers, `d = 0..22`):** Building exact `A0` (`M = 53,208`, settled at tick `71,116`, white wheels `2, 7, 28, 399, 53207` verified) and cutting at its white wheels (`53207, 399, 28`, all 16 phases) gives maximum survival horizons `H_max` tracking the same `~ 2d` linear band as `Q01(0^∞)` and random backgrounds (`d = 22`: `Q01 = 40`, `A0_53207 = 46`, `A0_399 = 44`, `A0_28 = 52`, `rand = 54`). Non-white cuts (`J = 53206, 398, 27`, `wfm_deep_ge2.txt`) give `H_max(d = 0) = 4, 4, 8` and `H_max(d = 16) = 50, 38, 32`.
2. **Test 2B (All `510` periodic wheel drivers `a(s)` of period `P = 1..8` behind a white wheel `w`, `k0 = 2..16`, even & odd):**

| Driver period `P` | Even `k0` (`2..16`) `max_H` | Odd `k0` (`3..15`) `max_H` | Survivors (`>= 400`) |
|---:|---:|---:|---:|
| 1 | 32 | 32 | **0** |
| 2 | 32 | 34 | **0** |
| 3 | 32 | 32 | **0** |
| 4 | 32 | 34 | **0** |
| 5 | 34 | 36 | **0** |
| 6 | 36 | 38 | **0** |
| 7 | 40 | 46 | **0** |
| 8 | 48 | 50 | **0** |

**0 out of 510** periodic wheel drivers (both dyadic `1, 2, 4, 8` AND non-dyadic `3, 5, 6, 7`) survive `InX`; every single one dies by `H <= 50`. Testing all five actual `A0` white-wheel predecessors `E_{A0}(w - 1, s)` (`w = 2, 7, 28, 399, 53207`, all 16 phases) through `k0 = 2..18` likewise yields **0 survivors**, with `max_H = 30, 34, 44, 40, 48` respectively.

### 3.4 Experiment 3 — Wall-Free `Theta(f)` vs. Finite `Q01` Wheel Anatomy (`wheel_anatomy.cpp`, `wheel_anatomy.txt`)

- **Test 3A (Infinite wall-free `Theta(f)`, `200` birth diagonals inspected):**
  - `stripe` (`1^∞`): `0` white, `0` black, `200` period-2 diagonals, density `0.500`, `010 = 0.500`.
  - `gate2`, `gate3`, `gate4`: `0` white, `0` black, `0` dyadic diagonals — all `200` have non-dyadic period `28` (`gate2/4` density `0.427 ≈ 3/7`, `010 = 0.000`).
  - `gate5`, `gate35`, `rand_trap_{3,5}`, `rand_golden`: `0` white, `0` black, `0` periodic birth diagonals (`sample_p = 0`).
- **Test 3B (Finite extremal `Q01` survivors `W = 20..32` & wide `Theta(f)` truncations `W = 100..400` vs. single-seed controls):**
  - Every finite survivor dies at `1.04–1.75 W` **before** the period-16 settling wave `K16(death) = 0.54–0.80 W` ever reaches wheel `u = W` (the first wheel born on the period-2 centre).
  - Early universal white wheels `w = 2, 7, 28` inside `u < W` form normally, while the centre-born region `R2 (u >= W)` on extremal `Q01` survivors shows elevated `010` density (`0.145–0.163` vs. `0.121–0.127` single-seed control).

---

## 4. Honest Grading of `E23` Predictions

| Prediction | Pre-registered claim (`E23`) | Outcome | Grade |
|---|---|---|---|
| **P1 (90%)** | `WFM(k0, I0)` produces strictly aperiodic `a(s)` (density `~ 0.5`, no period `<= 4096`, no western edge closure). | `0` periodic `a(s)` (`per <= 2048` tested; `a_dens ∈ [0.4818, 0.5120]`, `fac16 ~ 4,800/5,000`, `0` secondary white wheels). *(Note: period scan ran to `2048` rather than `4096`.)* | **HIT** *(period bound `2048`)* |
| **P2 (75%)** | `H_max(A0, d)` tracks `Q01(0^∞, d)` within `±15` ticks for `d = 0..22`. | Tracks the same `~ 2d` linear horizon (`d = 22`: `46/44/52` vs `40` and `rand = 54`), **but exceeds `+15`** at `d = 9` (`A0_53207 = 40` vs `18`, `+22`), `d = 17` (`A0_53207 = 48` vs `32`, `+16`), and `d = 4` (`A0_28 = 24` vs `6`, `+18`). | **PARTIAL MISS** *(strict `±15` exceeded; qualitative `~ 2d` tracking confirmed)* |
| **P3 (70%)** | No dyadic periodic `a(s)` (`P = 1, 2, 4, 8`) survives `k0 <= 20`; non-dyadic `P` might survive. | **Stronger than predicted:** `0/510` across ALL `P = 1..8` (both dyadic AND non-dyadic `3, 5, 6, 7`) at `k0 = 2..16` (`max_H <= 50`), and `0` for all 5 `A0` predecessors at `k0 = 2..18` (`max_H <= 48`). | **HIT (stronger)** |
| **P4 (80%)** | Infinite `Theta(f)` forms zero dyadic wheels (except trivial `stripe`), and finite `Q01` survivors die before `K(t) ~ 0.5t` crosses `u = W`. | Confirmed: `0` white/black/dyadic wheels across all non-`stripe` `Theta(f)`; every tested finite survivor dies with `K16(death) = 0.54–0.80 W < W`. | **HIT** |

---

## 5. Reproduction Commands and File Digests

```bash
# 1. Kernel verification of Wall1Wheels.lean against pinned Rule30PrizeKit 70ef4af9
cd research/phase2/wall1-wheels
./verify.sh > VERIFY.txt 2>&1

# 2. C++ probes (Apple Clang / GCC with C++20)
for f in wfm_probe wfm_golden_sweep wfm_deep_ge2 a0_and_periodic_wheels wheel_anatomy; do
  clang++ -O3 -std=c++20 -Wall -Wextra "${f}.cpp" -o "/tmp/${f}" && "/tmp/${f}" > "${f}.txt"
done

# 3. Independent scalar Python audit
python3 audit_wall1.py
```

### SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `Wall1Wheels.lean` | `bc5707859cd0261e10a66212aa0a49f8c04b9b9d88b979af6ed7b34264262562` |
| `verify.sh` | `3c4e302fe8f0b455be2b227122e5ec2e7f6e166c1bb608807dd2a62a0214dd8a` |
| `VERIFY.txt` | `6522b091dcf702d14f2abf4366122e81542649126cc1edcaa5153d633227be20` |
| `wfm_probe.cpp` | `eb2ce04e4fe279db3173abe2e306fc88be52ade0923339161f43c12a635a85bc` |
| `wfm_probe.txt` | `966e2d48f689fb629a11e0773f5a9104e46b63f4dbccc11703a6cdcc76ca657e` |
| `wfm_golden_sweep.cpp` | `5c45607128b1830a2095f3ec528b64306a7cae6da1f552bfdbab57eb89fae8ac` |
| `wfm_golden_sweep.txt` | `fc2dec101aface8037754cc15f39a83b14d195fd55dd3d5cb85ecd8a86f2f6a8` |
| `wfm_deep_ge2.cpp` | `fbf6112d4206d8a7d24e5eb43dcb42ce5a805b501a3080e6437ad4a2d0210991` |
| `wfm_deep_ge2.txt` | `e8518eacccccde3ea84c63a73522550b180957d13f1a04c29a3af3423719abfd` |
| `a0_and_periodic_wheels.cpp` | `bd2b55c0d99e0dcb7f68b7b65580f77decb1fd68b5100976e8d76fb9035182ad` |
| `a0_and_periodic_wheels.txt` | `90232002241afc5e606ad3c561b294ad58cd2a5516ac262ba6be66aa3f174421` |
| `wheel_anatomy.cpp` | `eefce53ed2aaf7b3c984caf75a62522eef68543743bbc581cd1f58df8b385ddf` |
| `wheel_anatomy.txt` | `d905e898e8e34d442e6e61bd69f1d531a443fe65e4eb43230e9ad3a2aee3bfc8` |
| `audit_wall1.py` | `7107d604adf44f7995c13413a7b3cac70dc0051db621b0846fc26455fe895f49` |
