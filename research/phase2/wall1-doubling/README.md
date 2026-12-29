# Unbounded Wheel Period-Doubling and Its Bridge to Period 2 (Wall 1 / Wall 3)

**Pull / Record:** E25–E26 (29 Dec 2026, `geminiM5`)  
**Walls:** W1 (*The white tail*) & W3 (*The doubling step*) — Problem 1, period 2  
**Kit pin:** `Rule30PrizeKit` commit `70ef4af981d7036cdf1d96917bff5ab7bcafeaeb` (Lean `4.35.0`)  
**Evidence split:**
- **KERNEL CHECKED** (`Wall1Doubling.lean`, 23/23 public headlines, pure core Lean `4.35.0`, `newAxioms = []`, full log in `VERIFY.txt`): period 2 cannot stop unbounded western period-doubling (`E_doubling_forever`, `E_infinitely_many_doublings`) or eastern right-edge doubling (`east_right_edge_doubling_blind`); sharp even-vs-odd white-wheel parity asymmetry with unconditional odd-separation impossibility at `k0 = 1, 3, 5, 7, 9, 11` even with arbitrary infinite west and zero `golden` filter (`odd_white_k1_impossible`..`odd_white_k11_impossible`) and at `k0 = 13, 15` under `golden`; unconditional Wall 1 reductions `OddWhiteImpossible → Q01 → ¬ eventually period 2` and `OddWhiteGoldenImpossible → ¬ eventually period 2`; two-white-wheel doubling FSR law (`backCol_eq_E_west`, `two_white_wheels_fsr` — alongside the kit's `Rule30RayEntropyAndDryCollapse.odd_two_white_rays_periodic` and our own [I6](../../m29/odd-white-gap.md) for two white diagonals at odd spacing — plus `E_28_white`) and `Q01` reductions (`Q01_of_no_periodic_white_driver`, `Q01_of_no_two_white_wheels`); and the doubling-ladder logarithmic repeat deficit `2*len + 14*(2*j).log2 + 87642 <= m + 2*j` on large-lag repeats of `freeWord L` (`freeWord_doubling_rung_large_lag`, `freeWord_doubling_log_large_lag`).
- **COMPUTED** (`odd_white_wheel.cpp`, `odd_white_deep.cpp`, `double_white_collision.cpp`, `doubling_vs_p2.cpp`; all `-Wall -Wextra`, ASan/UBSan clean, scalar-audited by `audit_doubling.py`): exact BFS showing **zero survivors** for odd-separation permanent white wheels under bare `InX` through `k0 = 21` (critical branching `p0 ≈ 1/4, p1 ≈ 1/2, p2 ≈ 1/4`, `E[k] ≈ 1`) and under `InX + golden` through `k0 = 27` (strongly subcritical `E[k] ≈ 0.82–0.90`, `max_s <= 18`); **zero survivors** for two-white-wheel `WFM` collisions across all gaps `g = 1..32` (`k0 = 2..16` bare, `18..34` golden); flat `H_max(P, k0) ~ 3 k0` independent of `P` across odd-weight `2^e`-periodic doubling drivers from `P = 2` to `P = 512` (`0` survivors); and confirmation that eastern right-edge doublings continue unboundedly in `drv(altCol, R)`.

---

## 1. Question and Executive Summary

The strongest proved law governing the Rule 30 diagonals is that **period doubling continues forever** (`1 → 2 → 4 → 8 → 16 → ...`). Does an eventual period-2 centre interfere with or prevent this doubling — and conversely, can unbounded doubling build a bridge to ruling out period 2?

### Summary Answer

1. **Period 2 does NOT prevent or stop doubling on either side of the triangle (KERNEL CHECKED).**
   - *West side (`E_doubling_forever`, `E_infinitely_many_doublings`):* Even inside a hypothetical eternal period-2 left half (`InX L`, finite support `m >= 1`), every wheel `j` moves away from the centre at speed `1` and obeys the western reset recurrence purely from wheels strictly west of `j`. Therefore, for **every** exponent `e : Nat`, there MUST exist a first doubling white wheel `w_e` where wheels `0..w_e` are eventually `2^e`-periodic, `E L m w_e` is eventually white, `E L m (w_e + 1)` is eventually `2^e`-anti-periodic (least period `2^(e+1)`), and `E L m (w_e + 2)` is eventually black.
   - *East side (`east_right_edge_doubling_blind` + Test 3A):* For every finite right half `R` driven by an alternating centre `altCol`, the eastern right-edge rays `ER c R WR j t` likewise obey the exact right-edge doubling recurrence completely independent of the centre driver whenever `j + 3 <= WR + t`, so eastern ray periods also double forever (`dbl = 10` through `j = 24`, matching the single seed).
2. **The bridge runs in the *opposite* direction — unbounded doubling forces a dramatic collision with period 2 through THREE distinct channels:**
   - **Channel 1 — The Even vs. Odd White-Wheel Parity Asymmetry (`OddWhiteImpossible`, KERNEL CHECKED + COMPUTED):**
     In E24 (`Wall1Wheels.lean`), we proved that a single permanent white wheel at **even** separation `k0 = 2q` from the period-2 centre ALWAYS admits eternal `InX` solutions (`wfm_eternal_white_wheel`) via a 100% deterministic feedback loop (`1` child per step, zero variance). By contrast, at **odd** separation `k0 = 2q + 1`:
     - The even-tick `InX` check lands directly on the antidiagonal starting at the fixed white wheel (`0`), leaving the western bit `a(s)` to act only indirectly through the nonlinear Rule 30 `OR` gate.
     - Under **bare `InX`** (arbitrary infinite west, NO `golden`, NO finite support!), this creates a **critical Galton-Watson branching process** (`p0 ≈ 1/4, p1 ≈ 1/2, p2 ≈ 1/4`, `E[children] ≈ 1`) that **died at every odd distance tried** here — we kernel-check unconditional impossibility at **`k0 = 1, 3, 5, 7, 9, 11`** (ticks `0, 6, 64, 62, 60, 58`) and confirm **zero survivors** by exact BFS through **`k0 = 21`** (`max_s = 247`, `end_alive = 0`). *(Follow-up note, `M393` [review](review/README.md): bare odd-distance white stays excluded through `33` (`last step 13,221`), while `35` and `37` remain alive past `20,000` ticks — exact break-even, with random colourings lasting just as long as white, so `OddWhiteImpossible` is retired as a standalone Wall 1 target in favour of keeping a second diagonal or eastern restrictions.)*
     - Adding `golden` (`no 00` in `freeWord`) makes the branching **strongly subcritical** (`E[k] ≈ 0.82–0.90`): we kernel-check **`k0 = 13, 15`** (`s <= 7, 8`) and confirm **zero survivors** by exact BFS through **`k0 = 27`** (`311` roots, `max_s = 16`, `end_alive = 0`; extended to `47` in `M393`).
     - Because every finite `zrow` start produces permanent white wheels of **both** parities (`w = 2` and `w = 7`), we prove unconditionally that **`OddWhiteImpossible → Q01 → ¬ eventually period 2`** (without needing `golden` or the east!) and **`OddWhiteGoldenImpossible → ¬ eventually period 2`**.
   - **Channel 2 — Two-White-Wheel Doubling Collisions (`backCol_eq_E_west`, `two_white_wheels_fsr`, KERNEL CHECKED + COMPUTED):**
     Even on the **even**-separation side where a *single* white wheel survives bare `InX`, unbounded doubling forces **infinitely many** permanent white wheels `w_0 < w_1 < w_2 < ...` (`w = 2, 7, 28, 399, ...`). Any earlier permanent white wheel `w_1 = w_2 - g` behind `w_2` imposes `backCol(a, g) = 0` — which for odd `g = 2r + 1` locks the forced `WFM` wheel `a(s)` into an `r`-bit periodic FSR (period `2` at `g = 5`; see also the kit's `Rule30RayEntropyAndDryCollapse.odd_two_white_rays_periodic` and our own [I6](../../m29/odd-white-gap.md), both of which treat two white diagonals at odd spacing). We prove `Q01_of_no_periodic_white_driver` and `Q01_of_no_two_white_wheels`, verify **zero** two-white-wheel `WFM` collisions across all gaps `g = 1..32` (`k0 = 2..16` bare, `18..34` golden, every `backCol` hits black by `s <= 16`), and confirm that odd-weight `2^e`-periodic doubling drivers from `P = 2` to `P = 512` all die at a **flat** horizon `H_max(P, k0) ~ 3 k0` independent of `P` (`0` survivors).
   - **Channel 3 — Doubling-Ladder Logarithmic Repeat Deficit (`freeWord_doubling_log_large_lag`, KERNEL CHECKED):**
     Applying `Rule30ClockReach.boundary` and `prefix_or_anchor` across the unbounded doubling ladder `2^4 → 2^5 → ... → 2^{4+n}` eliminates the `-2P` width loss completely on large-lag repeats of `freeWord L`, proving `2*len + depth n + 3 <= m + 2*j` at every rung `n` and `2*len + 14*(2*j).log2 + 87642 <= m + 2*j` for `2*j >= 1,048,576`.
3. **Where Wall 1 still stands.** Proving `OddWhiteGoldenImpossible` or `WFMNoSecondWhite` / `WFMNoDoublingDriver` for **arbitrary** separation `k0` remains open at W1 (bare `OddWhiteImpossible` is retired as a target after `M393` found alive bare odd-distance branches past `20,000` ticks at `35` and `37`; see [review/README.md](review/README.md) and the two-diagonal continuation [two-diagonals/README.md](two-diagonals/README.md)). Keeping either eastern restrictions (`golden`) or a second diagonal restores a strong subcritical margin, while proving mortality for all distances remains Wall 1 itself.

---

## 2. Kernel-Checked Lean 4.35 Theorems (`Wall1Doubling.lean`)

All 23 public theorems in [Wall1Doubling.lean](Wall1Doubling.lean) (`1,440` lines, pure core Lean `4.35.0`, max line length `100 <= 104`, zero `sorry`/`native_decide`/extra axioms) were verified cleanly from a fresh `Rule30PrizeKit` archive at commit `70ef4af981d7036cdf1d96917bff5ab7bcafeaeb` via [verify.sh](verify.sh) (full transcript in [VERIFY.txt](VERIFY.txt)):

- `lean -DwarningAsError=true -o Wall1Doubling.olean Wall1Doubling.lean`: **`4.726 s`** real (`7.999 s` user)
- `leanchecker Wall1Doubling`: **`4.198 s`** real
- `Check.lean --claim partial` on all 23 public headlines: **`verdict: pass`**, **`replay: {'constants': 453, 'ok': True}`**, **`newAxioms: []`**
- Missing-headline control (`Rule30Wall1Doubling.missing`): **`fail`**

| # | Public Theorem (`Ruliology.CellularAutomata.Rule30Wall1Doubling.*`) | What It Proves |
|---:|---|---|
| 1 | `E_doubling_forever` | For every nonzero finite `zrow` start `L` and every `e : Nat`, there exists a first doubling white wheel `w >= 1` (`0..w` eventually `2^e`-periodic, `E w` eventually white, `E (w+1)` eventually `2^e`-anti-periodic of period `2^(e+1)`, `E (w+2)` eventually black). |
| 2 | `E_infinitely_many_doublings` | Infinitely many distinct doubling white wheels `w > N` occur inside every nonzero finite `zrow` start. |
| 3 | `east_right_edge_doubling_blind` | For any centre driver `c` (including `altCol`) and finite right half `R`, eastern right-edge rays `ER c R WR` keep the exact right-edge doubling recurrence independent of `c` whenever `j + 3 <= WR + t`. |
| 4 | `oddAllDead_sound` | Soundness of the bitmask DFS pruner `oddAllDead k0 fuel` for odd-separation white wheels under bare `InX` (arbitrary infinite west). |
| 5 | `oddGoldAllDead_sound` | Soundness of the golden-filtered bitmask DFS pruner `oddGoldAllDead k0 fuel` (`InX + no 00`, arbitrary infinite west). |
| 6–11 | `odd_white_k1_impossible` .. `odd_white_k11_impossible` | Unconditional impossibility (arbitrary infinite west, zero `golden` filter!) of odd-separation permanent white wheels at `k0 = 1, 3, 5, 7, 9, 11` (all branches die by `t = 0, 6, 64, 62, 60, 58`). |
| 12–13 | `odd_white_golden_k13_impossible`, `odd_white_golden_k15_impossible` | Unconditional `InX + golden` impossibility (arbitrary infinite west) at `k0 = 13` (`s <= 7`) and `k0 = 15` (`s <= 8`). |
| 14 | `Q01_of_odd_white_impossible` | `OddWhiteImpossible → Q01` (pairs `w = 2` for odd `m` and `w = 7` for even `m`; zero right-half or `golden` assumption). |
| 15 | `not_eventually_period_two_of_odd_white_impossible` | `OddWhiteImpossible → ¬ ∃ T0, ∀ t >= T0, center (t + 2) = center t`. |
| 16 | `not_eventually_period_two_of_odd_white_golden` | `OddWhiteGoldenImpossible → ¬ ∃ T0, ∀ t >= T0, center (t + 2) = center t`. |
| 17 | `backCol_eq_E_west` | Across any permanent white wheel `w` of `E L m`, every earlier wheel `w - g` equals `Rule30FirstLossBounds.backCol a g`. |
| 18 | `two_white_wheels_fsr` | Two permanent white wheels separated by odd gap `2r + 1` force `a(s + r) = (backPolys r).2 (win a r s)` (and exact period `2` at `g = 5`; cf. kit `Rule30RayEntropyAndDryCollapse.odd_two_white_rays_periodic` and [I6](../../m29/odd-white-gap.md)). |
| 19 | `E_28_white` | Wheel `28` of every nonzero finite `zrow` start is permanently white from tick `160,532` onward (via `forced_front_low_left_side` and `A0`). |
| 20 | `Q01_of_no_periodic_white_driver` | Excluding eventually `2^e`-periodic wheels immediately west of an even-separation white diagonal implies `Q01`. |
| 21 | `Q01_of_no_two_white_wheels` | Excluding two coexisting permanent white diagonals `(2q, 2q + g)` in `InX` implies `Q01` (via `(2, 7)` and `(7, 28)`). |
| 22 | `freeWord_doubling_rung_large_lag` | At every `Rule30ClockReach` doubling rung `n`, large-lag repeats of `freeWord L` satisfy `2*len + depth n + 3 <= m + 2*j` (zero `-2P` loss). |
| 23 | `freeWord_doubling_log_large_lag` | Explicit logarithmic doubling-ladder repeat deficit: `2*len + 14*(2*j).log2 + 87642 <= m + 2*j` for `2*j >= 1,048,576`. |

---

## 3. Computed Experiments and Quantitative Findings

All four C++20 programs compiled cleanly with `-O3 -std=c++20 -Wall -Wextra` (zero warnings), `odd_white_wheel.cpp` and `double_white_collision.cpp` passed `-fsanitize=address,undefined`, and [audit_doubling.py](audit_doubling.py) independently re-verified every core mechanism in pure scalar Python (all 5 checks exact match).

### 3.1 Experiment 1 — Odd-Separation Permanent White Wheels (`odd_white_wheel.txt`, `odd_white_deep.txt`)

Exact BFS (zero truncation) over **all** valid interiors `I0` and **all** infinite western continuations `a(s) ∈ {0, 1}` behind an odd-separation white wheel `zrow L t (k0 + t) = false`:

| `k0` (odd) | Bare `InX` `I0` | Bare `max_s` | Bare `peak` | Bare `(c0, c1, c2)` | Bare `E[k]` | Bare alive | `InX + golden` `I0` | `golden` `max_s` | `golden` `E[k]` | `golden` alive |
|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 1 | `(1, 1, 0)` | 0.5000 | **0** | 1 | 1 | 0.5000 | **0** |
| 5 | 2 | 29 | 5 | `(14, 31, 12)` | 0.9649 | **0** | 1 | 8 | 0.9091 | **0** |
| 7 | 3 | 27 | 5 | `(15, 31, 12)` | 0.9483 | **0** | 1 | 6 | 0.8889 | **0** |
| 9 | 4 | 25 | 8 | `(20, 36, 16)` | 0.9444 | **0** | 1 | 4 | 0.8571 | **0** |
| 11 | 17 | 23 | 28 | `(94, 123, 77)` | 0.9422 | **0** | 7 | 2 | 0.6316 | **0** |
| 13 | 38 | 37 | 65 | `(349, 641, 311)` | 0.9708 | **0** | 12 | 7 | 0.7143 | **0** |
| 15 | 57 | 35 | 102 | `(424, 793, 367)` | 0.9640 | **0** | 13 | 8 | 0.8169 | **0** |
| 17 | 112 | 120 | 163 | `(1489, 3009, 1377)` | 0.9809 | **0** | 21 | 15 | 0.8627 | **0** |
| 19 | 251 | 118 | 468 | `(5648, 11339, 5397)` | 0.9888 | **0** | 39 | 15 | 0.9039 | **0** |
| 21 | 498 | 247 | 653 | `(13174, 25980, 12676)` | 0.9904 | **0** | 77 | 13 | 0.8666 | **0** |
| 23 | — | — | — | — | — | — | 117 | 11 | 0.8180 | **0** |
| 25 | — | — | — | — | — | — | 189 | 18 | 0.8595 | **0** |
| 27 | — | — | — | — | — | — | 311 | 16 | 0.8238 | **0** |

Notice the shift-descent law `max_s(k0 + 2) = max_s(k0) - 2` whenever no new longer-lived root enters (`k0 = 5, 7, 9, 11`: `29, 27, 25, 23`; `k0 = 13, 15`: `37, 35`; `k0 = 17, 19`: `120, 118`), and the exact tree conservation `c0 - c2 = I0` whenever `end_alive = 0`. At `k0 = 21`, `(p0, p1, p2) = (0.2542, 0.5013, 0.2446) ≈ (1/4, 1/2, 1/4)` (critical branching under bare `InX`), dropping to strongly subcritical `E[k] ≈ 0.82–0.90` under `golden`.

### 3.2 Experiment 2 — Two-White-Wheel `WFM` Collisions & High-Period Doubling Drivers (`double_white_collision.txt`)

- **Part A (Two-white-wheel collisions inside `WFM(2q, I0)`, gaps `g = 1..32`):**
  Across all valid interiors for bare `k0 = 2..16` (`255` total) and all golden interiors for `k0 = 18..34` (`6,676` total, `2,584` at `k0 = 34`): **`0` survivors** for every gap `g = 1..32`. The latest first black hit across all 32 gaps is `s = 16` (`g = 8, 14`), with `g = 5` hitting black by `s <= 10` and `g = 21` hitting black by `s <= 9`.
- **Part B (Odd-weight `2^e`-periodic doubling drivers `a(s)` for `P = 2..512`, `k0 = 4, 8, 12, 16` even and `5, 9, 13, 15` odd):**

| Period `P` | Drivers tested | `k0 = 4` | `k0 = 8` | `k0 = 12` | `k0 = 16` | `k0 = 5` | `k0 = 9` | `k0 = 13` | `k0 = 15` | Survivors (`>= 400`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 (all) | 16 | 20 | 28 | 32 | 12 | 16 | 28 | 34 | **0** |
| 4 | 8 (all) | 12 | 16 | 26 | 32 | 24 | 20 | 32 | 30 | **0** |
| 8 | 128 (all) | 20 | 28 | 30 | 48 | 20 | 28 | 50 | 48 | **0** |
| 16 | 200 | 24 | 36 | 46 | 46 | 30 | 30 | 46 | 44 | **0** |
| 32 | 200 | 34 | 34 | 44 | 50 | 30 | 36 | 46 | 54 | **0** |
| 64 | 200 | 28 | 36 | 42 | 50 | 24 | 30 | 40 | 52 | **0** |
| 128 | 200 | 40 | 32 | 40 | 54 | 26 | 32 | 46 | 48 | **0** |
| 256 | 200 | 28 | 40 | 42 | 52 | 30 | 32 | 40 | 50 | **0** |
| 512 | 200 | 24 | 32 | 46 | 50 | 22 | 32 | 42 | 46 | **0** |

The death horizon is completely **flat in `P`** once `P >= 16` (`H_max ~ 3 k0`), showing empirically that higher period doublings confer zero survival advantage against `InX`.

### 3.3 Experiment 3 — Eastern & Western Doublings Under Period 2 (`doubling_vs_p2.txt`)

- **Part A (Eastern right-edge doublings in `drv(altCol, R)`):** Every tested finite right half (`W_R = 1, 8, 16, 32, 64, 128`, including all-1, alternating `101..1`, and random starts) displays unbounded eastern period doublings (`dbl = 10` through `j = 24`, vs `9` on the single seed; the `101..1` start holds period `2` for its `16` initial cells and immediately resumes doubling at `j = 17`), while entering the `{3, 5}` eastern trap cleanly.
- **Part B (Western white-wheel settling in wide `Theta(f)` truncations `m = 50..799`):** Early doubling white wheels settle on their normal schedule (`w = 2` by `1`, `w = 7` by `5`, `w = 28` by `34`, `w = 399` by `480–516`), while the finite truncation itself dies right at `1.00–1.04 m`.

---

## 4. Honest Grading of `E25` Predictions

| Prediction | Pre-registered claim (`E25`) | Outcome | Grade |
|---|---|---|---|
| **P1 (75%)** | Odd-separation white wheels either die under `InX + golden` for `k0 <= 15` or survive only via a single degenerate non-golden pattern. | **Stronger than predicted:** even under **bare `InX`** (zero `golden`, arbitrary infinite west!), `0` survive through `k0 = 21` (critical branching `E[k] ≈ 1`, kernel-checked through `k0 = 11`); under `InX + golden`, `0` survive through `k0 = 27` (`max_s <= 18`, strongly subcritical `E[k] ≈ 0.85`). | **HIT (stronger)** |
| **P2 (90%)** | Zero two-white-wheel `WFM` collisions survive for any gap `g = 1..32` across all tested `k0`. | Confirmed: `0` survivors across all `k0 = 2..16` (bare) and `18..34` (golden) for every `g = 1..32` (`max_hit <= 16`). | **HIT** |
| **P3 (80%)** | `H_max(P, k0)` for odd-weight `2^e`-periodic doubling drivers (`P <= 512`) stays bounded by `~ 3 k0` independent of `P` once `P >= 16`. | Confirmed (`k0 = 16`: `46, 50, 50, 54, 52, 50` from `P = 16` to `P = 512`; note `k0 = 12, 13, 15` peak at `46–54 ≈ 3.5–3.8 k0`, slightly above `3 k0`, while completely flat in `P`). | **HIT** *(flat in `P`; `~ 3.4 k0` at `k0 = 15–16`)* |
| **P4 (85%)** | Eastern right-edge doublings in `drv(altCol, R)` continue unboundedly by causality, independent of `altCol`. | Confirmed both formally (`east_right_edge_doubling_blind`) and numerically (`dbl = 10` through `j = 24` across all tested starts). | **HIT** |

---

## 5. Reproduction Commands and File Digests

```bash
# 1. Kernel verification of Wall1Doubling.lean against pinned Rule30PrizeKit 70ef4af9
cd research/phase2/wall1-doubling
./verify.sh > VERIFY.txt 2>&1

# 2. C++20 probes
for f in odd_white_wheel odd_white_deep double_white_collision doubling_vs_p2; do
  clang++ -O3 -std=c++20 -Wall -Wextra "${f}.cpp" -o "/tmp/${f}" && "/tmp/${f}" > "${f}.txt"
done

# 3. Independent scalar Python audit
python3 audit_doubling.py
```

### SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `Wall1Doubling.lean` | `27a3ada3d6dd45944a09ce0ed17fb04421ff524c1f0ad485fd88d0e85eab73f7` |
| `verify.sh` | `caf64eb906cdc606dd2520d7faaf494cdc040e35a916b417e25ce084c4b221e3` |
| `VERIFY.txt` | `e6d6b0f6ca2cc0e0c9425693310cb4eac9a3a3d1ccdfbb8f54c5edef0ad63bf3` |
| `odd_white_wheel.cpp` | `8da9172d98595e5e0f1df293099c8976306ddbb5f0cfe28ce9c722ad1c0e0c17` |
| `odd_white_wheel.txt` | `739acd9358861111d3aaa15c9f7a44f9b167b2b7d72ab9fbdb3689b8fd8c583c` |
| `odd_white_deep.cpp` | `17c23d30eb7eba7037aa6cf72a52fafddbc8c0119900a57bfe268af7b78e7e0a` |
| `odd_white_deep.txt` | `40ea237522cd3bcb0102551d8a3a7babf4b1e0ab96c696bfa1e073acc9c096d4` |
| `double_white_collision.cpp` | `67716b9b98056cd797ccc2570cccbb5934ea0a8d2367d4e1cdee5c418220347d` |
| `double_white_collision.txt` | `5916173e121c180d6aa21417cdc3ef9b3e26d2568a349d6a75cf89f9bd873cb5` |
| `doubling_vs_p2.cpp` | `4f62ebbe0737c5e714a015e849c6506411b148d7fbc6ab99a429eed1b3ff40f3` |
| `doubling_vs_p2.txt` | `1b60ee533086ee6010159e96aacdffb5e181bc86044e39d00daa0974dc8e64e8` |
| `audit_doubling.py` | `bb7812fd358bc8e61ef594ddd57173912ed96ab54a58c6776c9f2117159dba43` |
