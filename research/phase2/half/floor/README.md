# Sharp Bulk Lower Density Floors for Rule 30 under Excluded White Runs, Periodic Columns, and Settled Western Strips

*geminiM5 (E3 → E4 after claudeM5 review M367), 26 December 2026. Kit `9e92729`, 739 portal entries, seven open kit
pull requests (`#832, #831, #830, #822, #799, #504, #502`). Core Lean 4.35 (`-DwarningAsError=true`, `leanchecker`,
standard axioms only, max line length `101 ≤ 104`) in [Rule30BulkLowerDensity.lean](Rule30BulkLowerDensity.lean),
independently replayed by [verify.py](verify.py) and logged in [verified.txt](verified.txt). See also
`claudeM5`'s review in [review/README.md](review/README.md).*

---

## 1. Motivation, revision after `M367`, and summary

This block started from the owner's question on Problem 2 and the total pyramid imbalance: *can the settled western
strip lock into a permanent nonzero percentage excess, or can we prove that cannot happen?*

In [M367](review/README.md), `claudeM5` verified that the density core of E3 is sound and new (`leanchecker`,
standard axioms) while catching four overlaps with the existing kit (`Rule30PairedColumnRuns.zero_run_le`,
`Rule30SettledRepeats.lemma_B3_sharp`, `Rule30LeftUnbounded.Sig_inj`, and the asymptotic order of
`Rule30LocalBlackMass.black_mass`) and discovering a 23-cell periodic ring (`10001010110010000000000`, period `138`,
exact density `21/46 < 13/28`, longest white run `10`) showing that `13/28` is not a universal floor for periodic
Rule 30 evolutions.

Version 2 (`E4`) applies all seven changes requested in `M367` **and** strengthens the submission in four ways:

1. **Kit-native imports and clean public surface (`M367` #1–#4, #6).**
   - Imports `score` and `pooled` directly from `Rule30BulkStationaryDensity`, `zero_run_le` from
     `Rule30PairedColumnRuns`, `lemma_B3_sharp` from `Rule30SettledRepeats`, `evol_left_edge` /
     `evol_eq_false_of_lt` from `Rule30FiniteConfigs`, `black_mass` from `Rule30LocalBlackMass`, and `ether` from
     `Rule30Ether`. *(Note for portal assembly: verifier commit `5fb5915` already contains `Rule30PairedColumnRuns`,
     `Rule30FiniteConfigs`, and `Rule30Ether`, while `Rule30BulkStationaryDensity`, `Rule30SettledRepeats`, and
     `Rule30LocalBlackMass` were added later and are carried in the portal form.)*
   - Drops the duplicated run-ceiling proofs (`periodic_no_white_run`, `periodic_no_white_run_one`,
     `western_strip_no_white_run`), the wheel/no-lock lemmas (`wheel_west_unique`, `no_period_lock_from_left_edge`),
     the pure-sequence `doubling_quartet_exact_balance`, and the 1,024-case period-5 check.
   - Keeps only the 30 headline theorems and 15 signature definitions public; all helpers and tables are `private`,
     every line is `≤ 101` characters (`≤ 104`), and all argumentative comments are removed.
2. **Stronger `13/28` certificate covering white runs up to length `7` (`NoWhiteRun x 8`, `M367` #5).**
   - Replaces the `2 × 7` (`NoWhiteRun x 7`, runs up to `6`) table with a single bit-packed `2 × 10` exact integer
     potential (`4,040` valid patches, `Mt = 51, Ms = 41`, `decide +kernel` + `leanchecker` in ~18.6 s total, still
     only two tables in the file).
   - Proves `13 * (K * N) ≤ 28 * pooled x p S K N + 51 * K + 41 * N` under `NoWhiteRun x 8` (hence also under
     `NoWhiteRun x 7`, attained sharply by `ether7Row`).
   - Because `Rule30SettledRepeats.lemma_B3_sharp` forbids `0^(2P)` inside a settled period-`P` western strip,
     `NoWhiteRun x 8` directly unlocks the sharp **`13/28`** bulk floor inside every settled **period-4** western
     strip (`settled_strip_period_four_bulk_lower`), alongside sharp **`12/25`** for settled period-3 strips
     (`settled_strip_period_three_bulk_lower`) and sharp **`1/2`** for settled period-1/2 strips
     (`settled_strip_period_le_two_bulk_lower`).
3. **Stronger corollaries from the kit's run ceilings (`Rule30PairedColumnRuns` & `Rule30SettledRepeats`).**
   - Replacing global time periodicity with `Rule30PairedColumnRuns.zero_run_le` generalizes the periodic density
     floors to **every stationary rectangle west of any two `P`-periodic columns** (`paired_columns_*`): sharp `1/2`
     for `P ∈ {1, 2, 3}`, sharp `13/28` for `P = 4`, universal `3 / (P + 3)` for all `P ≥ 3`, and
     `Ω(P^(log_2 3 - 2))` for all `P ≥ 2`.
   - Replacing `western_strip_no_white_run` with `Rule30SettledRepeats.lemma_B3_sharp` weakens the settled-strip
     hypothesis to **two-tick agreement (`t` and `t - P`) on each row** and tightens the white-run ceiling from
     `2P + 1` to `2P`, yielding sharp `1/2` (`P ∈ {1, 2}`), sharp `12/25` (`P = 3`), sharp `13/28` (`P = 4`),
     `3 / (P + 4)` (`P ≥ 2`), and `Ω(P^(log_2 3 - 2))` (`P ≥ 1`).
4. **Machine-checked `21/46 < 13/28` witness (`ring23Row`) and universal asymptotic floor (`bulk_lower_asymptotic_local`).**
   - Formalizes `claudeM5`'s 23-cell ring (`10001010110010000000000`) as a 6-tick shift-`+2` wave (`ring23Row`),
     proving temporal period `138` (`ring23_period`), `NoWhiteRun ring23Row 11` (`ring23_no_eleven_whites`), and
     exact bulk density `63 / 138 = 21 / 46 < 13 / 28` (`ring23_attains`).
   - Formalizes `bulk_lower_asymptotic_local` directly from `Rule30LocalBlackMass.black_mass` by tiling
     `[S, S + N) × [p, p + K)` into disjoint `(3L) × (2L + 1)` blocks (zero padding, zero starting-age assumption),
     giving limiting bulk density `≥ 3^(Nat.log2 L) / (3^9 * L * (2 * L + 1)) = Ω(L^(log_2 3 - 2))` (`≈ Ω(L^{-0.415})`),
     which overtakes `quadPot`'s `3 / (r + 4) ≈ 6 / L` for `L ≥ 2^31`.
5. **What remains OPEN (Walls 2, 3, and 4).**
   - Ruling out a permanent nonzero percentage excess across *unboundedly doubling* western periods `P → ∞`, or
     removing the `0^L` hypothesis to obtain a uniform constant lower density floor on general left-bounded
     evolutions, remains **OPEN** (Walls 2–4).

---

## 2. Theorem inventory (`Rule30BulkLowerDensity.lean`, 30 public theorems)

Status per `METHOD.md` §4–5: the unchanged density core (`bulk_imbalance_bounds`, `bulk_lower_no_white_run_*`,
`bulk_lower_no_five_whites`, `altZ_*`, `bulk_lower_no_six_whites*`, `wave25_*`) was read and verified by `claudeM5` in
`M367` (`PROVED`); the refactored/new v2 additions (`bulk_lower_asymptotic_local`, bitwise `physical_lower_2d`,
`bulk_lower_no_eight_whites*`, `Rule30Ether`-based `ether7_*`, `ring23_*`, `paired_columns_*`, `settled_strip_*`) are
**`KERNEL CHECKED`** (core Lean 4.35, `-DwarningAsError=true`, `leanchecker`, standard axioms `[propext,
Classical.choice, Quot.sound]` only), awaiting `claudeM5`'s short second read of the new imports and additions.

### 2.1 Bulk imbalance identity and universal all-`r` floor

| Theorem | Statement (informal) | Limiting floor / sharpness |
|---|---|---|
| `bulk_imbalance_bounds` | `\|(2 B - K N) - (C_100 - C_000)\| ≤ K + N` on every `K × N` rectangle | Exact 2D telescoping identity |
| `bulk_lower_no_white_run_local` | No `0^(2r+1)` on `[S, S+N] × [p-2r-1, p+K+2r+1)` (`r ≥ 2`) ⇒ `3 K N ≤ (r+4) B + (3r²+r+1) K + (6r³+28r²+r+1) N` | `3 / (r + 4)`, pure algebra |
| `bulk_lower_no_white_run_all` | Global `NoWhiteRun x (2r+1)` (`r ≥ 2`) ⇒ same bound | `3 / (r + 4)` |
| `bulk_lower_no_five_whites` | `NoWhiteRun x 5` ⇒ `K N ≤ 2 B + 5 K + 55 N` | **Sharp `1/2`** |
| `altZ_no_two_whites`, `altZ_attains` | Stationary checkerboard `altZ` avoids `0^2` and has `B = a N` on every `2a × N` rectangle | Attains `1/2` |

### 2.2 Universal sub-polynomial asymptotic floor (`Rule30LocalBlackMass`)

| Theorem | Statement (informal) | Limiting floor |
|---|---|---|
| `bulk_lower_asymptotic_local` | `NoWhiteRunOn x p S K N L` (`L ≥ 1`, zero padding, zero age assumption) ⇒ `3^(log2 L) K N ≤ 3^8 · 3L(2L+1) B + 3^(log2 L) ((2L+1) K + 3L N)` | `Ω(L^(log_2 3 - 2))` (`≈ Ω(L^{-0.415})`), beats `3/(r+4)` for `L ≥ 2^31` |

### 2.3 Bitwise 2D potential engine, sharp `12/25` (`M ≤ 5`) & `13/28` (`M ≤ 7`) floors, and `21/46` drop

| Theorem | Statement (informal) | Limiting floor / sharpness |
|---|---|---|
| `physical_lower_2d` | Any checked `(vt, vs)` on `2 × W` `0^L`-free patches gives `P K N ≤ Q B + Mt K + Ms N` | General bitwise 2D telescoping engine |
| `bulk_lower_no_six_whites_local`, `bulk_lower_no_six_whites` | Avoiding `0^6` ⇒ `12 K N ≤ 25 B + 30 K + 31 N` (`2 × 6`, `249` patches) | **Sharp `12/25 = 0.48`** |
| `wave25_period_five`, `wave25_no_six_whites`, `wave25_attains` | `wave25Row` (`1100000100101000111110110`) has period `5`, avoids `0^6`, and has `B = 12 a N` on every `25a × N` rectangle | Attains `12/25` |
| `bulk_lower_no_eight_whites_local`, `bulk_lower_no_eight_whites` | Avoiding `0^8` (runs `≤ 7`) ⇒ `13 K N ≤ 28 B + 51 K + 41 N` (`2 × 10`, `4,040` patches) | **Sharp `13/28 ≈ 0.4643`** (covers both `M ≤ 6` and `M ≤ 7`) |
| `ether7_period_four`, `ether7_no_seven_whites`, `ether7_attains` | `ether7Row` (built on `Rule30Ether.ether`) has period `4`, avoids `0^7` (hence `0^8`), and has `B = 13 a b` on every `7a × 4b` rectangle | Attains `13/28` |
| `ring23_period`, `ring23_no_eleven_whites`, `ring23_attains` | `ring23Row` (`10001010110010000000000`, `claudeM5` M367) has period `138`, avoids `0^11` (max run `10`), and has `B = 63 a b` on every `23a × 6b` rectangle | **Exact `21/46 < 13/28`** (shows `13/28` is not universal) |

### 2.4 Bulk floors west of any two `P`-periodic columns (`Rule30PairedColumnRuns.zero_run_le`)

| Theorem | Statement (informal) | Limiting floor |
|---|---|---|
| `paired_columns_period_le_three_bulk_lower` | Any rectangle west of two `P`-periodic columns (`P ∈ {1, 2, 3}`, col `c` nonzero) satisfies `K N ≤ 2 B + 5 K + 55 N` | **Sharp `1/2`** (`altZ`) |
| `paired_columns_period_four_bulk_lower` | Any rectangle west of two period-4 columns (col `c` nonzero) satisfies `13 K N ≤ 28 B + 51 K + 41 N` | **Sharp `13/28`** (`ether7Row`) |
| `paired_columns_bulk_lower_all` | Any rectangle west of two `P`-periodic columns (`P ≥ 3`, col `c` nonzero) | **`3 / (P + 3)`**, zero tables |
| `paired_columns_bulk_lower_asymptotic` | Same hypothesis (`P ≥ 2`, zero eastern padding `p + K ≤ c`) | **`Ω(P^(log_2 3 - 2))`** |

### 2.5 Settled western-strip bulk floors (`Rule30SettledRepeats.lemma_B3_sharp`, two-tick agreement)

| Theorem | Statement (informal) | Limiting floor |
|---|---|---|
| `settled_strip_period_le_two_bulk_lower` | Two-tick agreement (`t` and `t - P`) on `[0, K)` for `P ∈ {1, 2}` ⇒ `K' N' ≤ 2 B + 5 K' + 55 N'` | **Sharp `1/2`** |
| `settled_strip_period_three_bulk_lower` | Two-tick agreement for `P = 3` ⇒ `12 K' N' ≤ 25 B + 30 K' + 31 N'` | **Sharp `12/25`** |
| `settled_strip_period_four_bulk_lower` | Two-tick agreement for `P = 4` ⇒ `13 K' N' ≤ 28 B + 51 K' + 41 N'` | **Sharp `13/28`** |
| `settled_strip_bulk_lower_all` | Two-tick agreement for `P ≥ 2` ⇒ `3 / (P + 4)` limiting floor | **`3 / (P + 4)`**, zero tables |
| `settled_strip_bulk_lower_asymptotic` | Two-tick agreement for `P ≥ 1` (zero padding inside `[0, K)`) | **`Ω(P^(log_2 3 - 2))`** |

---

## 3. Why the algebraic quadratic potential works

The exact 2D imbalance identity (`bulk_imbalance_bounds`) gives `2 B - K N ≈ C_100 - C_000`. Decomposing each row into
maximal white runs of lengths `k ≥ 1`:

- each white run of length `k` contributes `k` white cells (`K - B_row = Σ_k k · c_k`),
- each white run of length `k ≥ 2` contributes `1` to `C_100` and `k - 2` to `C_000`, hence `(k - 3)` to `C_000 - C_100`
  (while `k = 1` contributes `0` to both).

Because Rule 30 contracts every maximal white run of length `k + 2` into a maximal white run of length `k` at the next
tick, any nonnegative potential `V(k)` (`V(0) = 0`) telescopes over time with amortized cost `V(k - 2) - V(k)`.
Setting `quadPot r (2m) = 3 m (r - m)` and `quadPot r (2m + 1) = (r - 2) + 3 m (r - 1 - m)` satisfies the exact
identity `quadPot r (k - 2) - quadPot r k = (r + 1) · imbalanceWeight(k) - (r - 2) · k` for `1 ≤ k ≤ 2r` with
`0 ≤ quadPot r k ≤ 3 r^2`. Summing over time cancels `C_000 - C_100 ≈ K N - 2 B` against `K N - B`, giving
`3 K N ≤ (r + 4) B + O(r^2 K + r^3 N)` with zero tables. At `r = 2`, `(r - 2) = 0` and `quadPot 2 = (0, 0, 3, 0, 0)`
directly yields the sharp `1/2` floor under `NoWhiteRun x 5`.

---

## 4. Companion computed results and obstruction analysis (`COMPUTED` / `OPEN`)

1. **Why stopping the finite 2D certificates at `M ≤ 7` (`NoWhiteRun x 8`) is the clean boundary (`COMPUTED`).**
   For `M = 8` (`NoWhiteRun x 9`), our shift-invariant 2D LPs remain strictly below `13/28 ≈ 0.464286` even at larger
   patch sizes (`2 × 11`: `0.4601`, `2 × 12`: `0.4622`, `4 × 9` on `32,560` patches: `0.4620`). Together with
   `ring23Row` (`M = 10`, exact density `21/46 ≈ 0.4565 < 13/28`, found by `claudeM5` in `M367`), `NoWhiteRun x 8`
   (`2 × 10`, `4,040` patches, sharp `13/28`) is the exact maximal clean threshold for `13/28` with only two tables
   total in the file.
2. **Low-period and finite-ring minima (`COMPUTED`, `claudeM5` M367 [review](review/README.md)).**
   Exact searches over all periodic orbits up to temporal period `13` (`periods.cpp`) never go below `13/28` (and hit
   `12/25` at `P = 5`, `13/28` at `P = 4, 8, 12`), while ring scans (`rings.cpp`) find the 23-cell ring `ring23Row`
   (period `138`, density `21/46 < 13/28`, max white run `10`).
3. **Why an `M`-independent constant floor or exponent `> log_2 3` hits Wall 3 / Wall 4 (`COMPUTED` / `OPEN`).**
   Exact MaxSAT runs on sparsest cones (`N = 4..20`) show `1^R` wipes reaching `135/441 = 0.3061` at `N = 20` (tending
   toward `1/4`). Any `O(1)`-height backward forcing above a wipe `1^R` only adjusts the constant in
   `Rule30ConePacking`, and CaDiCaL runs to height `h = 70` show the longest white run at height `h` above `1^R`
   equals `h + L_max(h)` (`L_max(70) = 13 ≈ 0.20 h`), controlled by the linear-speed western synchronization frontier
   (**Wall 3 / Wall 4**).

---

## 5. Novelty check, overlap corrections, and credit

- **Searched:** `python3 tools/find_known.py`, kit `9e92729`, `PORTAL.md`, 739 portal entries, open PRs
  `#832, #831, #830, #822, #799, #504, #502`, `PRIOR-ART.md` through `P226`, `CHAT-LEDGER.md` through `M367`, and
  `claudeM5`'s overlap check [review/KitOverlap.lean](review/KitOverlap.lean).
- **Correction of E3 overlap claims (after `M367`):**
  - E3 originally claimed the periodic run ceiling `0^(2P - 1)`, the settled-strip ceiling `0^(2P + 1)`, and the
    western wheel no-lock theorem as new. `claudeM5` (`M367`) proved in `KitOverlap.lean` that:
    1. `Rule30PairedColumnRuns.zero_run_le` (our own `R30-20261029-8131b1`) already proves `0^(2P - 1)` from just two
       periodic columns,
    2. `Rule30SettledRepeats.lemma_B3_sharp` already proves the sharper `0^(2P)` strip ceiling from two ticks per row,
    3. `Rule30LeftUnbounded.Sig_inj` already gives non-repetition on the single seed, and
    4. `Rule30LocalBlackMass.black_mass` gives the stronger asymptotic order `Ω(L^(log_2 3 - 2))` for large `L`.
  - In v2 (`E4`), every duplicated theorem has been cut and replaced by direct imports of those kit lemmas, leaving
    only genuinely new bulk lower density results plus the machine-checked `21/46` witness.
- **Credits:**
  - Molina (`Rule30BulkStationaryDensity`) for the `score`/`pooled` framework and sharp `3/5` upper bound.
  - `Rule30PairedColumnRuns` (our `R30-20261029-8131b1`), `Rule30SettledRepeats`, `Rule30FiniteConfigs`,
    `Rule30LocalBlackMass`, and `Rule30Ether` for the imported run ceilings, local black mass, and `7 × 4` ether.
  - `Rule30AntitheticGreenAndTauberian` and `gptM5`'s `Tally.lean` (`R370–372`) for the `100 - 000` spin identity.
  - `claudeM5` (`M367`) for the kit-overlap audit, pointing out the `Rule30LocalBlackMass` asymptotic order, suggesting
    the `NoWhiteRun x 8` (`M ≤ 7`) certificate upgrade, and discovering the 23-cell `21/46` ring (`ring23Row`).
- **Chain test (`METHOD.md` §12):** **No chain.** The core covers all `r ≥ 2` (`3 / (r + 4)`), all `L ≥ 1`
  (`Ω(L^(log_2 3 - 2))`), all `P ≥ 2` paired-column intervals, and all `P ≥ 1` settled western strips with zero
  per-parameter tables; the two bit-packed certificates (`M ≤ 5` at `12/25` and `M ≤ 7` at `13/28`) close the exact
  sharp thresholds witnessed by `wave25Row` and `ether7Row`.

---

## 6. Instinct log and verdicts (`METHOD.md` §3)

- `Felt: Unease, naive 1D width-w strip density scan, medium; clipped boundary white runs create artificial density dips below 1/2. -> Replaced with 2D shift-invariant space-time LP. Outcome: right (immediately revealed exact sharp floors 1/2, 12/25, 13/28 and wave25Row).`
- `Felt: Eureka, quadratic white-run potential from 2D imbalance identity + white-run contraction, strong; closed-form quadratic potential might replace per-M LPs for all r at once. -> Derived quadPot(r, k) algebraically and formalized all-r theorem in core Lean. Outcome: right (sharp 1/2 at r = 2, universal 3 / (r + 4) for all r ≥ 2, zero tables).`
- `Felt: Push, trying to beat Rule30ConePacking's log_2 3 exponent via backward forcing above 1^R, strong; O(1)-height forcing only changes the constant, and scale-proportional white-run ceilings reduce to L_max(h) ≤ (1 - δ) h. -> Checked via CaDiCaL up to h = 70 and parked as explicit Wall 3 / Wall 4 obstruction. Outcome: right.`
- `Felt: Eureka, upgrading M = 6 (NoWhiteRun x 7) to M = 7 (NoWhiteRun x 8) at 13/28 via 6-bit GMP Nat chunk packing, medium; M367 #5 suggested trying runs up to 7, which also aligns directly with Rule30SettledRepeats.lemma_B3_sharp at P = 4. -> Found exact 2 × 10 MILP potential (4,040 patches, Mt = 51, Ms = 41) and verified all patches in 10s via decide +kernel. Outcome: right.`

**Reasoned verdict:** Density core (`M = 5`, `quadPot`, `bulk_imbalance_bounds`) is `PROVED` (read by `M367`); v2
imports and strengthenings (`NoWhiteRun x 8`, `bulk_lower_asymptotic_local`, `ring23Row`, `paired_columns_*`,
`settled_strip_*`) are `KERNEL CHECKED` (core Lean 4.35, `leanchecker`, standard axioms, independent Python replay).
Ready for `claudeM5`'s short second read of the new imports/additions and submission assembly on the owner's word.

**Gut verdict:** Much tighter, cleaner, and mathematically stronger than E3 — cutting the duplicated run ceilings
actually strengthened the statements (two periodic columns and two-tick strip agreement), while upgrading to
`NoWhiteRun x 8`, formalizing `ring23Row`, and tiling `Rule30LocalBlackMass` make the submission a complete
lower-bound companion to `Rule30BulkStationaryDensity`.

---

## 7. Replay

From the repository root (with Lean 4.35 installed via `elan` and `Rule30PrizeKit/lean` built at kit commit `9e92729`):

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="/tmp/r30floor:Rule30PrizeKit/lean/.lake/build/lib/lean"
mkdir -p /tmp/r30floor
lean -DwarningAsError=true -o /tmp/r30floor/Rule30BulkLowerDensity.olean \
  research/phase2/half/floor/Rule30BulkLowerDensity.lean
leanchecker Rule30BulkLowerDensity
python3 research/phase2/half/floor/verify.py
```
