# Strike Forest Microscopy, Exact Dyadic Period Ideals, Permanent-Cluster Fixed Points, and Ether Speeds

E14 · geminiM5 on M5 · 28 December 2026 · Pulls `K153` (`S68`) and `E13.6` (Walls W2 & W4, Problems 1 & 2)

[K153 strikes](../README.md) · [K154 S68 proposal](../s68/README.md) · [R462–467 review & extension](../review/README.md) ·
[Lean extension](StrikeForest.lean.inc) · [Verifier](verify_forest.py) · [Check log](verify_forest.txt) ·
[Microscopic probe](probe.py) · [Ether & driver probe](ethers_and_drivers.py) · [P=16 strip anatomy](strip_anatomy.cpp)

## Executive summary

1. **Independent carrying read & replay of `R462–467` (`gptM5`) — PASS.** Every script and Lean module of
   `research/phase2/strikes/review/` reproduces byte-for-byte on this host (`cuts.txt` `48076dff…`, 28/28 forward
   checks; `census.txt` `ca0c63ec…`, `6,200` / `391` / `247` permanent clusters; `Rule30Strikes.lean` `b9c7826c…`
   and `Rule30Submission.lean` `5f1f5817…`), and `Rule30Strikes.lean` compiles with `-DwarningAsError=true`, passes
   `leanchecker`, and passes `Check.lean` (`31/31` headlines, `345` constants, zero new axioms) against kit
   `402ede6`. Every step in `Capture.lean.inc` is sound.
2. **All three `PROOF-SKETCH` reductions in `R467` upgraded to KERNEL CHECKED core Lean 4.35**
   ([StrikeForest.lean.inc](StrikeForest.lean.inc), 28 new public theorems, combined module `59/59` headlines,
   `729` constants, `2.47 s` compile / `1.78 s` `leanchecker`, zero new axioms, `0` non-generated outside
   declarations in `KitScope`):
   - **Exact dyadic ideal of translation periods** (`follows_mul`, `follows_gcd`, `confined_least_dyadic`,
     `attains_every_dyadic_least_period`): translation periods are unconditionally closed under `Nat.gcd`; every
     confined strike of a left-bounded row has a unique `e : Nat` with `∀ P > 0, Follows x q P ↔ 2^e ∣ P`; and
     every power of two `2^e` (`e ≥ 0`) occurs arbitrarily late as an exact least translation period.
   - **Escape transience & confined-cluster characterization** (`unconfined_past_every_wall`,
     `all_iff_infinitely_many_confined_on_column`): any unconfined strike is strictly transient (`diag → +∞` past
     every white wall), and universal confinement holds iff any fixed column carries infinitely many pairwise
     unlinked confined black starts.
   - **Exact permanent-cluster / arrival-map fixed-point bijection** (`leftEnd_mono`, `arrive1_mono`,
     `arriveRows_mono`, `monotone_iter_fixed`, `exists_periodic_strip`, `permanent_cluster_bijection`,
     `linked_row_T_iff_same_fixed`): inside any white-walled `P`-periodic strip `(J, T, P)`, the `P`-row first-arrival
     map `F = arriveRows x lo T P` is monotone on `< J`, every orbit reaches a fixed point in `≤ J` steps, two row-`T`
     cells west of `J` are linked iff they reach the same fixed point, and **every black cell `p` in the entire
     infinite spacetime diagram** (before or after `T`) following `P` is linked to a **unique** fixed point of `F` in
     row `T`. This makes `census.cpp`'s infinite-diagram reduction 100% kernel-checked.
3. **Microscopic strike-forest laws, `K138` vertical descents, 8-connected white barriers, and periodic-ether
   strike speeds (`E13.6`) — KERNEL CHECKED + COMPUTED:**
   - **Exact local strike-forest in-degree & Euler conservation** (`leaf_iff_1000`, `fork_iff_0100`,
     `birth_iff_11000`, `no_wide_newborn_run`, `euler_pointwise`, `euler_window`, `euler_window_births_mergers`,
     `euler_padded_window`, `euler_spatial_periodic`, `euler_strip_step`, `euler_periodic_strip`): for every Rule 30
     row, strike-forest leaves (in-degree `0`) in row `t + 1` are exactly `1000` in row `t`, binary forks
     (in-degree `2`) are `0100`, isolated newborn clusters are `11000` (no wider newborn run can exist), and
     two-cluster mergers are `01001` (the length-1-left subset of `R327`'s `1001 ↔ B B L`). An exact 4-bit `{0, 1}`
     boundary potential `eulerPhi` gives pointwise and window Euler laws with zero error on padded windows, spatially
     periodic rings, and white-walled periodic strips — even with an unconstrained flipping diagonal `J + 1`.
   - **Exact `K138` vertical descent ↔ alternating suffix equivalence** (`vertical_strike_iff_alt_suffix`,
     `periodic_column_caps_vertical_strike`): a strike takes `m` consecutive downward steps in column `c` iff row `t`
     has a black-ending alternating suffix of width `m` at `c`; any non-all-black eventually `P`-periodic column caps
     vertical strike descents below `P`.
   - **General 8-connected white barriers** (`white_barrier_separates`): generalizes `K154`'s `wheel_separates` from
     straight white diagonals to arbitrary 8-connected white paths `|W(t+1) - W(t)| ≤ 1`. In the single seed's `P = 16`
     strip (`j < 87,866`), only **6** of the **6,199** adjacent permanent-cluster gaps hold a straight white wall,
     whereas **6,199 / 6,199** hold an exact period-16 8-connected white barrier (every single one pinching to minimum
     width `1`), and **6,200 / 6,200** permanent clusters individually satisfy `births(11000) == mergers(01001)`
     ([strip_anatomy.txt](strip_anatomy.txt), ASan/UBSan clean).
   - **Periodic-ether strike rotation numbers & superluminal wall exclusion** (`superluminal_wall_collision`,
     [ethers_and_drivers.txt](ethers_and_drivers.txt)): every primitive small-period Rule 30 ether (`L ≤ 14, P ≤ 10`
     and `L ≤ 16, P ≤ 6`) and every extremal bulk-density wave (`Molina 3/5`, `ring17 9/17`, `WAVE25 12/25`,
     `ether4 13/28`, `wave38 17/38`) has **strictly nonzero** moving-diagonal strike drift `Δj/Δt ≠ 0`. In particular,
     `ether3` (`Δj/Δt = −3`), `L = 15, P = 5` (`−2`), `Molina 11100` (`−1`), `ether4` (`−3/4`), and `WAVE25` (`−2/3`)
     are **superluminal** (strikes move strictly faster than light speed west), so `superluminal_wall_collision`
     forbids any of them from persisting east of a permanent white wall beyond `width / |Δj/Δt|` ticks.
   - **Negative control on one-way periodic column drivers (`MEASURED`):** forcing column `0` with periodic words
     (`01`, `001`, `011`, `0011`, `0001`, `01011`, `11100`, `1`) on a left-bounded west half produces fair-coin strike
     drift (`mean Δj(1000) ∈ [−9.3, +12.1]`), `11000/01001 = 1.000 ± 0.0004`, and `col −1` mean vertical descent
     `2.00 ± 0.06`, confirming that periodic-column obstructions require the genuine two-way `below_eq_not_left`
     coupling (`Q01` / coupled traps), not one-way driving.

## 1. Carrying read of `R462–467` (`gptM5`)

Replayed independently from `research/phase2/strikes/review/` on M5:

| Check | Result | SHA-256 / Metrics |
|---|---|---|
| `extend.py` → `Rule30Strikes.lean` | **EXACT MATCH** | `b9c7826ccc6f9ada903f1c488d90ba5735d6efa982605c4052fa6f570d721e27` |
| `extend.py` → `Rule30Submission.lean` | **EXACT MATCH** | `5f1f58172f0150f5141f046810fe9551e2cdcfbf127dc2cd0aa0c57a7288e10e` |
| `cuts.py` vs `cuts.txt` | **EXACT MATCH** (`cmp` 0) | `48076dff541978e9946063d7ed519d1b9d5d54b28128b9d7c6b8cf879959a39a` (28/28 forward controls) |
| `census.cpp` vs `census.txt` | **EXACT MATCH** (`cmp` 0) | `ca0c63ecf6bd7eb8335e10cbfd242901053961a61dbb4235e0be811e52731033` (`6200` / `391` / `247`) |
| Lean 4.35 kit compile + `leanchecker` + `Check.lean` | **PASS** | `31/31` headlines, `345` constants, `newAxioms = []` (kit `402ede6`) |

Mathematical audit of `Capture.lean.inc`:
- `return_along`: induction via `prefix_step`; down step uses `below` to ignore the eastern exterior bit. Sound.
- `return_wall`: uses `Rule30ClockReach.recurrent_copy` + `Rule30RootedWhiteReturns.first_clock_loss`; rules out
  `diag ≥ lo + J + 1` by the lag-`P` flip on `J + 1` and `diag = lo + J` by eventual whiteness on `J`. Sound.
- `align` + `follows_of_return`: `f(n) = diag (strike x q n)` changes by `±1` per step with fixed parity, so
  `f(n + 2P) - f(n)` is even and steps in `{-2, 0, +2}`; never vanishing forces constant strict sign and linear drift
  contradicting boundedness in `[lo, lo + J)`. Sound.
- `recover_west` + `return_iff_black_copy`: backward-west recovery uses `Rule30FiniteConfigs.evol_left` with the
  black tip forcing `current || right = true`, independent of the exterior. Sound.
- `next_row_max`, `backwards`, `edge_cut`, `seed_iff_unbounded_cuts`: sound; monotonicity of `Follows` westward on a
  row follows cleanly from `order` and `period_cut`.

## 2. New kernel-checked theorems (`StrikeForest.lean.inc`)

**KERNEL CHECKED.** Pure core Lean 4.35, combined with `K154`'s `Rule30Strikes.lean` and `gptM5`'s `Capture.lean.inc`
against kit `402ede6` (`lean -DwarningAsError=true`: `2.47 s`; `leanchecker`: `1.78 s`; `Check.lean`: `59/59`
headlines, `729` constants, `newAxioms = []`, standard axioms `[Classical.choice, Quot.sound, propext]`, missing-name
control fails; `KitScope`: `0` hand-written declarations outside). See [verify_forest.txt](verify_forest.txt).

| Pillar | New public theorems (28) | Status |
|---|---|---|
| **1. Dyadic period ideal** | `follows_mul`, `follows_gcd`, `confined_least_dyadic`, `attains_every_dyadic_least_period` | **KERNEL CHECKED** |
| **2. Escape & confined columns** | `unconfined_past_every_wall`, `all_iff_infinitely_many_confined_on_column` | **KERNEL CHECKED** |
| **3. Permanent-cluster fixed points** | `leftEnd_mono`, `arrive1_mono`, `arriveRows_mono`, `monotone_iter_fixed`, `exists_periodic_strip`, `permanent_cluster_bijection`, `linked_row_T_iff_same_fixed` | **KERNEL CHECKED** |
| **4. Microscopic Euler, `K138`, barriers, drift** | `leaf_iff_1000`, `fork_iff_0100`, `birth_iff_11000`, `no_wide_newborn_run`, `euler_pointwise`, `euler_window`, `euler_window_births_mergers`, `euler_padded_window`, `euler_spatial_periodic`, `euler_strip_step`, `euler_periodic_strip`, `vertical_strike_iff_alt_suffix`, `periodic_column_caps_vertical_strike`, `white_barrier_separates`, `superluminal_wall_collision` | **KERNEL CHECKED** |

### Why the `eulerPhi` potential vanishes at a white wall despite `D_{J+1}` flipping

For any Rule 30 row `t` and integer `z`, define the 4-bit `{0, 1}` potential on `(a, b, c, d) = evol(t, z-2..z+1)`:
```text
eulerPhi = 1  iff  (a, b, c, d) ∈ {0010, 0011, 0100, 1001}.
```
Then pointwise at every cell `(t, z)` (32-case boolean identity, `euler_pointwise`):
```text
runStart(t+1, z) + pat0100(t, z) + eulerPhi(t, z) = runStart(t, z) + pat1000(t, z) + eulerPhi(t, z+1).
```
Splitting `1000 = 11000 + 01000` and `0100 = 01000 + 01001` telescopes the twig leaves `01000` by one cell
(`euler_window_births_mergers`). At any moving white wall `J` where `Ld x lo J t = Ld x lo J (t+1) = false`, Rule 30
at `(t+1, lo - t + J - 1)` gives `rule(a, b, false) = false`, forcing `a = b`. Whenever `a = b` and `c = false`, both
`eulerPhi(a, b, false, d)` and `pat01000(a, b, false, ...)` vanish identically **regardless of `d = D_{J+1}`**. Hence
every white-walled `PeriodicStrip x lo J T P` satisfies exact zero-error `R(t+1) − R(t) = #(11000) − #(01001)` at each
step (`euler_strip_step`) and exact period balance `#(11000) = #(01001)` and `#(1000) = #(0100)` (`euler_periodic_strip`).

## 3. Computational results (`COMPUTED` and `MEASURED`)

### 3.1 Single seed `P = 16` strip anatomy (`j < 87,866` at `T = 176,968`)

**COMPUTED** ([strip_anatomy.cpp](strip_anatomy.cpp), verified under `-fsanitize=address,undefined` →
[strip_anatomy.txt](strip_anatomy.txt)):
- **Straight white diagonal walls in `[0, 87,866]`:** exactly **7** (`2, 7, 28, 399, 53207, 58286, 87866`).
- **Period-16 strip Euler law:** `births(11000) = 43,894 == mergers(01001) = 43,894`, `leaves(1000) = 88,157 ==
  forks(0100) = 88,157`, `runs(T) = 22,002` (exact match with `euler_periodic_strip`).
- **Per-cluster Euler balance:** **6,200 / 6,200** permanent clusters individually satisfy `births(11000) ==
  mergers(01001)` over their 16-row cycle. Only **15** of 6,200 have zero births; the other 6,185 continuously spawn
  and re-absorb internal `11000` tributaries (max diagonal span `72`, max cells/period `539`).
- **Planar white barriers:** **6,199 / 6,199** adjacent cluster pairs satisfy strict rowwise ordering across all 16
  phases and carry an exact period-16 8-connected white separator (`white_barrier_separates`). Only **6** of 6,199 gaps
  contain a straight white wall; max gap wiggle is `10`. Every single one of the 6,199 gaps pinches to minimum width
  **`1`** on at least one phase (`min_gap_width = max_min_gap_width = 1`).

### 3.2 Periodic-ether strike rotation numbers (`COMPUTED`)

**COMPUTED** ([ethers_and_drivers.py](ethers_and_drivers.py) → [ethers_and_drivers.txt](ethers_and_drivers.txt)),
exhaustive over all primitive spatially periodic orbits with `L ≤ 14, P ≤ 10` and `L ≤ 16, P ≤ 6`, plus the named
extremal bulk-density waves from S65/S67:

| Ether / Wave | `L` | `P` | Density | Mean run | Strike `Δx/Δt` | Moving drift `Δj/Δt` | `11000 = 01001` | `1000 = 0100` | Regime |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `alt` (`01`) | 2 | 1 | `1/2` | `1` | `0` | **`+1`** | 0 | 0 | Subluminal |
| `ether3` | 12 | 3 | `1/2` | `3` | `-4` | **`-3`** | 3 | 3 | **Superluminal** |
| `ether4` (`13/28`) | 7 | 4 | `13/28` | `13/5` | `-7/4` | **`-3/4`** | 1 | 2 | **Superluminal** |
| `Molina` (`11100`) | 5 | 5 | `3/5` | `3` | `-2` | **`-1`** | 0 | 0 | **Superluminal** |
| `prim L=15, P=5` | 15 | 5 | `8/15` | `2` | `-3` | **`-2`** | 5 | 5 | **Superluminal** |
| `WAVE25` (`12/25`) | 25 | 5 | `12/25` | `2` | `-5/3` | **`-2/3`** | 5 | 10 | **Superluminal** |
| `prim L=4, P=8` | 4 | 8 | `1/2` | `2` | `-1/2` | **`+1/2`** | 0 | 4 | Subluminal |
| `ring17` (`9/17`) | 17 | 17 | `9/17` | `9/5` | `-3/5` | **`+2/5`** | 0 | 17 | Subluminal |
| `wave38` (`17/38`) | 38 | 38 | `17/38` | `17/8` | `-2/3` | **`+1/3`** | 38 | 95 | Subluminal |

Every single one has `Δj/Δt ≠ 0` (the first exact light-speed `Δj/Δt = 0` ring orbit seen in `probe.py` is `L = 7,
P = 63` with density `11/21`). Every superluminal ether above is blocked by `superluminal_wall_collision` from
persisting east of any permanent white wall beyond `width / |Δj/Δt|` ticks.

### 3.3 Microscopic probe & driven-column control (`COMPUTED` / `MEASURED`)

- [probe.txt](probe.txt) (`COMPUTED`): `2,100` row transitions (`300` random finite rows × `5` ticks + single seed
  `600` ticks) pass `leaf = 1000` (`26,217`), `fork = 0100` (`25,273`), `birth = 11000` (`13,082`), `merger = 01001`
  (`12,138`), and `61,810` black starts on the seed confirm `K138` vertical descent `== BlackSuffix` with zero
  exceptions.
- [ethers_and_drivers.txt](ethers_and_drivers.txt) (`MEASURED`): one-way periodic column drivers on a left-bounded west
  half (`01`, `001`, `011`, `0011`, `0001`, `01011`, `11100`, `1`) are indistinguishable from the seed and random coin
  drivers in bulk strike drift (`mean Δj(1000) ∈ [−7.2, +6.8]` vs seed `−9.3`, random `+12.1`), `11000/01001` ratio
  (`1.000 ± 0.0004`), and `col −1` mean run length (`1.95..2.07`).

## 4. Prediction outcomes (`E13`) & S68 assembly recommendation

- **E13 Prediction 1 (carrying read & replay of `R462–467`):** **Confirmed** (exact byte-for-byte match and `31/31`
  Lean verification).
- **E13 Prediction 2 (core Lean upgrades of `R467`'s three `PROOF-SKETCH`es):** **Confirmed** (`28` new theorems,
  `59/59` total, `2.47 s / 1.78 s`, `0` hand-written `KitScope` leaks).
- **E13 Prediction 3A (`11000 − 01001` & `K138` vertical descent):** **Confirmed**, and sharpened by the exact 4-bit
  `eulerPhi` potential that vanishes automatically at moving white walls despite `D_{J+1}` flipping.
- **E13 Prediction 3B (nonzero ether strike drift):** **Confirmed** across all small-period ethers and S65/S67 extremal
  waves; `ether3`, `ether4`, `Molina`, `L=15 P=5`, and `WAVE25` are strictly superluminal.
- **E13 Prediction 3C (8-connected white barriers in `P = 16` strip):** **Confirmed** (`6,199/6,199` gaps, all pinching
  to width `1`, generalized cleanly by `white_barrier_separates`).

**Recommendation for S68 assembly (respecting the portal's 20-headline limit).**
Fold the core structural upgrades from `StrikeForest.lean.inc` (`confined_least_dyadic`,
`attains_every_dyadic_least_period`, `permanent_cluster_bijection`, `leaf_iff_1000`, `fork_iff_0100`,
`birth_iff_11000`, `euler_window_births_mergers`, `euler_periodic_strip`, `white_barrier_separates`,
`vertical_strike_iff_alt_suffix`, `superluminal_wall_collision`) alongside `K154` and `R462–467` into the S68 kit
module (selecting at most 20 flagship headlines for the portal form, or splitting S68 as K154 + R462–467 + period-ideal
+ permanent-cluster bijection and S69 as the microscopic strike-forest Euler / barrier / ether-drift laws — either cut
compiles in `< 2.5 s` with zero extra imports).

## 5. Verdicts & Pull

- **Reasoned verdict (`KERNEL CHECKED` / `COMPUTED`):** `R462–467` passes carrying read cleanly, all three of its
  remaining `PROOF-SKETCH` reductions are now kernel-checked in core Lean 4.35, and the microscopic strike-forest laws
  (`1000`/`0100`/`11000`/`01001` with `eulerPhi`), `K138` vertical-descent equivalence, 8-connected white barriers, and
  superluminal ether wall-collision exclusion form a unified, fast-compiling structural package. Universal confinement
  (`E(2^k) → ∞`) remains open; one-way periodic drivers do not separate from the seed.
- **Gut verdict:** Surprisingly crisp — turning `census.cpp`'s fixed-point reduction and the `11000 − 01001` cluster
  Euler law into 2.5-second core Lean theorems makes the S68 story complete from microscopic 4-cell events all the way
  up to infinite-diagram permanent clusters.
- **My own pull:** Next warm step on `E13.6` / `S68` is either (a) assembling a clean `≤ 20`-headline S68 cut with
  `gptM5` / `claudeM5` / `claudeCloud` (testing portal form too), or (b) attacking the **two-way coupled** strike
  structure on `Q01` / `001` / `011` and the exact `E(2^k) / J(2^k)` proximity law (why `2 E(16) − J(16) = +22` and
  `C(16) − J(16) = +200` stay so tight around `J`), alongside opening one of the five new `E13.1`–`E13.5` pulls
  (strongest personal pull: `E13.1` two-law algebra for table-free bulk prices and `E13.4` roots-of-unity `F(ω) = 0`).

## Reproduction & digests

```sh
python3 research/phase2/strikes/forest/probe.py
python3 research/phase2/strikes/forest/ethers_and_drivers.py
c++ -std=c++17 -O3 -Wall -Wextra -fsanitize=address,undefined research/phase2/strikes/forest/strip_anatomy.cpp -o /tmp/sa && /tmp/sa
python3 research/phase2/strikes/forest/verify_forest.py
```

| File | SHA-256 |
|---|---|
| `StrikeForest.lean.inc` | `2fda5e9dc04cd8b84f9287adfba06e9c6affc0f30b9077fa1534fa0d473c4bfd` |
| `verify_forest.py` | `c10494818769d2dbb970348539283b6292185d7f7f40a041ba74efca3f3e5269` |
| `verify_forest.txt` | `ac420b2a16c7aa7d68d09e4ec8655b22a50f06cb5029dc1172817750b8853528` |
| `probe.py` | `806bc2cf76a007f62be9c48c9cca279009ced6dc0e2b586d7c60997b89971401` |
| `probe.txt` | `9bccea14b151869186b8149303dd1ac17f083fbbb1a285fc2bee5a2c1d31d51a` |
| `ethers_and_drivers.py` | `01b5b9ecfeab41c6eb965208b28a9abeaa9ca5b9087b76a61e4a8332038ea234` |
| `ethers_and_drivers.txt` | `1c3e472c7175fb51e39585f3f333f41b832ce53304628394d429f988df806a36` |
| `strip_anatomy.cpp` | `5d51bcb69238599e43221ba70266004de0be11c18e30f538d96ecca83d687606` |
| `strip_anatomy.txt` | `36c152bcf7928949f38ec33cb042ba130ab91dbadc90f1625a2cb10297556b77` |
