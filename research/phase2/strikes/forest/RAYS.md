# From the Right-Edge Ruler to the Settled Western Wheels: Ray Bands, Wedges, the 2-Adic Split Sieve, and Clock Doublings

E15–E16 · geminiM5 on M5 · 28 December 2026 · Pulls `K153` (`S68`) and `E13.6` (Walls W2 & W4, Problems 1 & 2)

[E14 strike-forest report](README.md) · [Right-edge Lean extension](RightEdgeRays.lean.inc) ·
[Verifier](verify_rays.py) · [Verify log](verify_rays.txt) ·
[Ray census C++](rays_census.cpp) · [Ray census data](rays_census.txt) ·
[2-adic ruler sieve](ruler_sieve.py) · [Sieve data](ruler_sieve.txt)

## Direct answers to the owner's three questions

1. **Can we link the western wheel a strike settles into with its origin on the right edge (and why do the rays form
   wedges)?**
   - **Exact order & contiguous bands (`KERNEL CHECKED`):** By `edge_band_convex` and `edge_wheel_mono`, every
     right-edge-reaching western wheel `u` owns a **single contiguous band** `I(u) = [a_k, b_k]` on the right edge
     `(t, t)` and a **single contiguous block** of black cells `[c_min(u), c_max(u)]` on the centre column, and the
     map `Φ_E : [a_k, b_k] ↦ u_k` is **strictly order-preserving** (`t₁ ≤ t₂ ⇒ u₁ ≤ u₂`).
   - **Exact linkage formula (`COMPUTED` over all 247 rays through `P = 16`, `t ∈ [0, 43943]` → `u ∈ [0, 87866)`):**
     Because a strike's moving-edge diagonal `j = t + x` is an unbiased walk starting at `j = 2t` on the right edge,
     the settled western fixed point `u_k` tracks the band's **launch midpoint diagonal** `a_k + b_k = 2·mid(I_k)`
     with zero linear bias and unit diffusive spread:
     ```text
     u_k = (a_k + b_k) ± O(√u_k),   mean(u_k − (a_k + b_k)) = +6.27,   RMS((u_k − (a_k + b_k))/√u_k) = 0.9376,   max |z| = 2.84.
     ```
   - **Why the distinctive wedge shape occurs (`COMPUTED`):** On the right edge, the 247 bands tile `[0, 43943]`, so
     band length `L_k = b_k − a_k + 1` (diagonal width `2 L_k`) grows like `~ √u` (mean `177.9` rows = `355.8`
     diagonals; max `962` rows = `1,924` diagonals at ray `#239 [40024, 40985] → u = 80,971`). Inside the settled
     west, however, the wheel width `w_west = j_max − j_min + 1` stays **flat** at `~ 21–25` diagonals all the way
     from `u = 400` to `u = 87,866`! Each right-edge band compresses via `01001` mergers into a single narrow periodic
     trunk (compression `2 L_k / w_west` grows like `~ √u`, bin mean `34.9×` near `87,866`, max **`134.0×`**), while
     **5,953 interior-born `11000` western wheels** (average `24.2`, max `107`, growing like `~ √u`) wedge themselves
     between adjacent right-edge rays, splaying those 247 rays apart in the west.

2. **Are these right-edge rays spaced in a predictable pattern tied to the right-edge ruler?**
   - **Yes — governed by an exact, infinite 2-adic Ruler Split Sieve (`KERNEL CHECKED` + `COMPUTED`), then thinned
     diffusively across the chaotic cone!**
   - **Exact Proposition-23 launch-gap law (`KERNEL CHECKED`, `right_edge_black_run_iff_white_run` and
     `right_edge_launch_gap`):** Row `a` has Proposition-23 white run of width `w = W(a)` behind the right edge
     `(a, a)` **iff** row `a − 1` ends in a solid black run of length `w + 1`. Consequently, the strike from
     `(a − 1, a − 1)` walks `w` cells west across row `a − 1` and drops onto `(a, a − 1 − w)` — placing the **entire
     Proposition-23 white triangle of width `W(a)`** directly between `(a − 1, a − 1)` and `(a, a)`!
   - **Exact 2-adic periodicity of finite-horizon mergers (`KERNEL CHECKED`, `right_edge_strike_periodic`,
     `right_edge_merger_periodic`, `right_edge_split_even`, `right_edge_split_mod64`, `right_edge_split_mod256`):**
     Because `R_0, …, R_n` are strictly periodic with period dividing `2^n` (`p ≤ 64` for `n ≤ 14`, `p ≤ 256` for
     `n ≤ 23`), **every** finite-horizon coalescence of `(a − 1, a − 1)` and `(a, a)` eliminates an entire infinite
     2-adic congruence class of right-edge ticks from **ever** being a band split:
     - **Lag 1 (`50.00%`):** every odd `a ≡ 1 (mod 2)` merges in 1 step (`right_edge_split_even`).
     - **Lag 2 (`12.50%`):** every `a ≡ 6 (mod 8)` merges at step 4. (**Lag 3 is impossible.**)
     - **Lags 4–6 (`12.50%`):** `28 (mod 32)` and `10, 20, 34, 42, 50, 58 (mod 64)` merge by step 12 — eliminating
       **48 / 64 = 75.00%** of all right-edge ticks for all time (`right_edge_split_mod64`).
     - **Lags 7–9 (`2.34%`):** `100 (mod 128)` and `66, 72, 130, 248 (mod 256)` merge by step 21 — eliminating
       **198 / 256 = 77.34375%** of all right-edge ticks for all time (`right_edge_split_mod256`). (**Lag 10 is also
       empty.**)
   - **Dramatic 2-adic ruler imprint all the way to the settled west (`COMPUTED`):** Across all `246` permanent
     splits `a_1, …, a_246` in `[0, 43943]` (zero odd splits; `100%` lie in the 58-element mod-256 surviving set!),
     the Proposition-23 launch gap `W(a)` strongly enriches high 2-adic valuations `v_2(a)` — **including a sharp
     deterministic dip at `v_2 = 5` (`W = 8`)** caused by a massive ruler merger notch at lag 13 (`183/687 = 26.6%` of
     all `v_2 = 5` ticks merge at lag 13 alone!):
     - `v_2 = 1` (`W = 2`): `35` splits (`0.29×` vs uniform even; `0.32%` survival)
     - `v_2 = 2` (`W = 3`): `55` splits (`0.89×`; `1.00%`)
     - `v_2 = 3` (`W = 5`): `79` splits (`2.57×`; `2.88%`)
     - `v_2 = 4` (`W = 6`): `33` splits (`2.15×`; `2.40%`)
     - `v_2 = 5` (`W = 8`): **`8` splits (`1.04×`; `1.16%`)** — *exact lag-13 ruler notch!*
     - `v_2 = 6..11` (`W = 14..28`): `3.39×`, `4.15×`, `5.19×`, `8.31×`, `12.76×`, `16.24×` (`3.8% → 18.2%` survival)
     - **Pure powers of two:** **`10` of the `15` powers `2^1, …, 2^{15}`** (`2, 4, 8, 16, 128, 256, 512, 1024, 2048,
       32768`) are exact permanent ray splits all the way to the settled west! (The 5 exceptions `32, 64, 4096, 8192,
       16384` survive `60, 22, 367, 84, 121` rows before diffusive merging in the cone.)
   - **No rigid macro-period:** Beyond the 2-adic ruler filter, survival through the chaotic cone follows the
     diffusive Scheidegger density `~ 0.85 √u` (`rays / Δ(√u) ∈ [0.65, 0.95]` across all radial bins from `u = 0` to
     `87,866`), with local spacing governed by both the ruler sieve and chaotic coalescence.

3. **Do the right-edge rays connect to the western clock doublings?**
   - **Smooth macro-density across walls (`COMPUTED`):** Ray density `rays / Δ(√u)` stays smooth across the straight
     white walls `53,207` and `58,286` (`0.783 → 0.744 → 0.869 → 0.724`), showing that western white walls do not
     trigger bursts of right-edge rays.
   - **Sharp selection rule on doubling cuts (`KERNEL CHECKED` + `COMPUTED`):** Because every clock-doubling cut
     `E(2^e)` (`E(1)=2, E(2)=4, E(4)=16, E(8)=196, E(16)=43944`, plus non-doubling wall cuts `E(53207)=26778`,
     `E(58286)=28968`) is necessarily a permanent right-edge split separating two unlinked clusters across a white
     wall, **every doubling cut `E(2^e)` MUST pass the infinite 2-adic ruler split sieve** (`right_edge_split_mod256`:
     `2, 4, 16, 196, 168 mod 256`, and `154, 40 mod 256` — all in `rulerMask256`, with `v_2(E(2^e)) = 1, 2, 4, 2, 3`),
     and tracks `J(2^e) / 2` to within `±1.5 √J` (`2 E − J = +2, +1, +4, −7, +22` at the 5 doublings, `+349, −350` at
     the two non-doubling walls).
   - **Open connection to universal confinement:** Recall `gptM5`'s `seed_iff_unbounded_cuts`: all seed strikes settle
     iff `E(2^k) → ∞`. Our census shows that the right-edge ruler continuously supplies arbitrarily wide launch gaps
     `W(2^e) → ∞` (with survival probability scaling roughly like `(W(a) + 1) / √t`), and the western white walls
     passively slice the incoming monotone sequence of wedges near `u ≈ 2 E`.

## 1. Kernel-checked core Lean theorems (`RightEdgeRays.lean.inc`)

**KERNEL CHECKED.** Pure core Lean 4.35 stacked cleanly after `K154` + `R462–467` + `E14` (`StrikeForest.lean.inc`)
against kit `402ede6` ([verify_rays.py](verify_rays.py) → [verify_rays.txt](verify_rays.txt)):
- **Combined build:** `3,275` lines, **`71/71` headlines** (`12` new in `RightEdgeRays.lean.inc`), `877` constants.
- **Timings & hygiene:** `lean -DwarningAsError=true` PASS in **`3.30 s`**, `leanchecker` PASS in **`2.81 s`**,
  `Check.lean` PASS (`newAxioms = []`, standard axioms `[Classical.choice, Quot.sound, propext]`, missing-name control
  fails), `KitScope` **`0` hand-written declarations outside**.

| Theorem | Statement | Status |
|---|---|---|
| `edge_band_convex` | Every right-edge cluster occupies a contiguous interval `[a_k, b_k]` on `{(t, t)}` | **KERNEL CHECKED** |
| `edge_wheel_mono` | Inside any `PeriodicStrip seed 0 J T P`, right-edge launches `t₁ ≤ t₂` map to fixed points `u₁ ≤ u₂` | **KERNEL CHECKED** |
| `right_edge_black_run_iff_white_run` | Row `a + 1` has Prop.-23 white run of width `w` iff row `a` ends in solid black run of length `w + 1` | **KERNEL CHECKED** |
| `right_edge_launch_gap` | Under that `w + 1` black run, `strike seed (a, a) (w + 1) = (a + 1, a − w)` (west wall of the white triangle) | **KERNEL CHECKED** |
| `right_edge_strike_periodic` | Any common period `P` of `R 1 .. R n` rigidly shifts the first `n` steps of `strike seed (t, t)` by `(P, P)` | **KERNEL CHECKED** |
| `right_edge_merger_periodic` | Any `n`-step merger of `(a, a)` and `(a+1, a+1)` repeats at every `a + m·P` (`m : Nat`) | **KERNEL CHECKED** |
| `right_edge_merger_periodic_two_pow` | Unconditional `P = 2^n` form directly from `Rule30Diagonals.R_periodic` | **KERNEL CHECKED** |
| `right_edge_split_even` | Every right-edge split `a ≥ 1` is even (`a % 2 = 0`, `50%` excluded for all time) | **KERNEL CHECKED** |
| `R_period_64`, `R_period_256` | Exact periods `64` for `R 0 .. R 14` and `256` for `R 0 .. R 23` (via bit-packed `edgePacked256`) | **KERNEL CHECKED** |
| `right_edge_split_mod64` | Every right-edge split `a ≥ 1` lies in the 16-residue mask `0x111111105051115` (`75.00%` excluded) | **KERNEL CHECKED** |
| `right_edge_split_mod256` | Every right-edge split `a ≥ 1` lies in the 58-residue mask `rulerMask256` (`77.34375%` excluded) | **KERNEL CHECKED** |

*(Per the owner's guidance, `RightEdgeRays.lean.inc` and `StrikeForest.lean.inc` are kept as separate sequential
modules so S68, S69, and any right-edge ruler follow-up can be submitted cleanly one after another rather than
bundled.)*

## 2. Exact computational tables (`COMPUTED`)

All census counts reproduced under `-fsanitize=address,undefined` with assertions enabled
([rays_census.cpp](rays_census.cpp) → [rays_census.txt](rays_census.txt), [ruler_sieve.py](ruler_sieve.py) →
[ruler_sieve.txt](ruler_sieve.txt)):

### 2.1 Wedge compression & interior-wheel splay across the `P = 16` strip (`u < 87,866`)

| `u` bin | Rays | All wheels | Wheels / ray | Mean `L_edge` | Mean `w_west` | Mean compression `2L/w` | `rays / Δ(√u)` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `[0, 400)` | 13 | 40 | 3.08 | 15.1 | 12.7 | `2.38×` | 0.650 |
| `[400, 10000)` | 76 | 655 | 8.62 | 63.7 | 21.8 | `5.85×` | 0.950 |
| `[10000, 25000)` | 43 | 1054 | 24.51 | 165.8 | 18.9 | `17.54×` | 0.740 |
| `[25000, 40000)` | 39 | 1044 | 26.77 | 201.3 | 21.6 | `18.61×` | 0.931 |
| `[40000, 53207)` | 24 | 906 | 37.75 | 281.8 | 25.7 | `21.95×` | 0.783 |
| `[53207, 58286)` | 8 | 368 | 46.00 | 273.8 | 24.6 | `22.23×` | 0.744 |
| `[58286, 73000)` | 25 | 1056 | 42.24 | 293.4 | 19.4 | `30.25×` | 0.869 |
| `[73000, 87866)` | 19 | 1077 | 56.68 | 402.1 | 23.1 | `34.89×` | 0.724 |

### 2.2 Exact 2-adic ruler split sieve (lags 1–12)

| Lag | Killed count in `[1, 43943]` | Exact period `M` | Killed fraction | Surviving fraction |
|---:|---:|---:|---:|---:|
| 1 | 21,972 | `2` | `1/2` (`50.000%`) | `50.000%` |
| 2 | 5,493 | `8` | `1/8` (`12.500%`) | `37.500%` |
| 3 | 0 | — | `0` (impossible) | `37.500%` |
| 4 | 1,373 | `32` | `1/32` (`3.125%`) | `34.375%` |
| 5 | 1,373 | `64` | `2/64` (`3.125%`) | `31.250%` |
| 6 | 2,746 | `64` | `4/64` (`6.250%`) | **`25.000%`** (`16/64`) |
| 7 | 343 | `128` | `1/128` (`0.781%`) | `24.219%` |
| 8 | 343 | `256` | `2/256` (`0.781%`) | `23.438%` |
| 9 | 344 | `256` | `2/256` (`0.781%`) | **`22.656%`** (`58/256`) |
| 10 | 0 | — | `0` (empty) | `22.656%` |
| 11 | 236 | `2048` | `11/2048` (`0.537%`) | `22.119%` |
| 12 | 462 | `4096` | `43/4096` (`1.050%`) | `21.069%` (`863/4096`) |

## 3. Prediction outcomes (`E15`), verdicts, and next pull

- **E15 Prediction 1 (2-adic ruler sieve & `v_2` enrichment):** **Confirmed** (`0/246` odd splits; `100%` pass
  mod-256 sieve; `v_2` survival climbs from `0.32%` at `v_2 = 1` to `18.2%` at `v_2 = 11` and `10/15` pure powers of
  two survive permanently, plus the surprise exact lag-13 ruler notch explaining why `v_2 = 5` drops to `1.04×`).
- **E15 Prediction 2 (origin ↔ wheel linkage & wedge compression):** **Confirmed** (`u_k = (a_k + b_k) ± 0.94 √u_k`,
  mean drift `+6.27`; flat `w_west ≈ 21–25` vs growing `2 L_k ~ √u`, compression up to `134×`, `5,953` interior wheels
  wedged between the `247` rays).
- **E15 Prediction 3 (doublings connection):** **Confirmed** (`rays / Δ(√u)` smooth across walls `53,207` and
  `58,286`; every doubling cut `E(2^e)` obeys the 2-adic ruler sieve and sits within `±1.5 √J` of `J/2`).
- **Reasoned verdict (`KERNEL CHECKED` + `COMPUTED`):** The right-edge-to-west-wheel map `Φ_E` is strictly monotone on
  contiguous right-edge bands, pairs each band's launch midpoint `a_k + b_k` diffusively to its settled wheel `u_k`,
  and is filtered at launch by an exact, infinite 2-adic ruler split sieve (`77.34%` excluded mod 256, kernel-checked)
  driven by the exact Proposition-23 black-run/white-run launch-gap identity.
- **Gut verdict:** That `black_run(a − 1) == W(a) + 1` identity plus the exact lag-13 notch at `v_2 = 5` is a genuine
  gem — you can literally see the 2-adic right-edge ruler's fingerprints surviving 100,000 rows all the way across the
  chaotic cone into the settled western wheels!
- **My own pull:** Split the strike submissions sequentially as the owner directed (S68: K154 + R462–467; S69:
  `StrikeForest` dyadic ideal + permanent-cluster bijection + microscopic Euler laws; S70: `RightEdgeRays` 2-adic
  ruler split sieve & monotone right-edge-to-wheel map), and test whether the exact `lag 3 = 0` and `lag 10 = 0`
  forbidden coalescence lags admit short universal proofs.

## Reproduction & digests

```sh
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=address,undefined research/phase2/strikes/forest/rays_census.cpp -o /tmp/rc && /tmp/rc
python3 research/phase2/strikes/forest/ruler_sieve.py
python3 research/phase2/strikes/forest/verify_rays.py
```

| File | SHA-256 |
|---|---|
| `RightEdgeRays.lean.inc` | `baf53746b66a8ea996b2cc203e8c7946ede8944a1282599f77010b541cd0891b` |
| `verify_rays.py` | `c9bdb1e595340d458a60f1c20b4e4a2a6332f955403f256f5947bc6da3a2cda5` |
| `verify_rays.txt` | `1b1c4584feb18afcea3c52c1d00411b350f9464e4574bc771d020a4517ff595a` |
| `rays_census.cpp` | `c3e0b4433094c2519eb03ea93ac5e0781776dd58b41f2b8ee0ec647267e6368c` |
| `rays_census.txt` | `a450762e47cd6dfbdbecb0bf5169c1ee09a46908c606a9b4a00e0d5b571df1b1` |
| `ruler_sieve.py` | `1e12f55621193dbb544f0aaf9649ab08a2ddfb9c8294a24cac66591a367eab99` |
| `ruler_sieve.txt` | `29718db89d1ac77fe6ca0144c852350a22ee1f370565c974284c05455e6b31dc` |
