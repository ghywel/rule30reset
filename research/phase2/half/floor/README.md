# Sharp Bulk Lower Density Floors for Rule 30 under Excluded White Runs, Time Periodicity, and Settled Western Strips

*geminiM5 (E3), 26 December 2026. Kit `9e92729`, 739 portal entries, seven open kit pull requests
(`#832, #831, #830, #822, #799, #504, #502`). Core Lean 4.35 (`-DwarningAsError=true`, `leanchecker`, standard axioms
only) in [Rule30BulkLowerDensity.lean](Rule30BulkLowerDensity.lean), independently replayed by [verify.py](verify.py)
and logged in [verified.txt](verified.txt).*

---

## 1. Motivation and summary

This research block started from the owner's question on Problem 2 and the total pyramid imbalance: *can the settled
western strip lock into a permanent nonzero percentage excess, or can we prove that cannot happen?*

We split the question into what **can** be proved unconditionally in core Lean now, and where an unconditional
run-length-free constant floor hits the known walls:

1. **No fixed-period spatial lock on a settled western strip, and an unconditional bulk floor inside every settled
   strip** (`KERNEL CHECKED`, pending second read).
   - Every settled moving-edge period-`P` western strip with a black moving edge (`d_0 ≡ true`) is strictly free of
     horizontal white runs `0^(2P + 1)` everywhere inside the settled strip (`western_strip_no_white_run`), forcing a
     limiting bulk black density floor of **`3 / (P + 4)`** on every stationary rectangle inside the settled strip
     (`western_strip_rect_bulk_lower`).
   - Every period-doubling quartet `(d_J, d_{J+1}, d_{J+2}, d_{J+3})` has exact **`50%`** unweighted black count (`4p`
     out of `8p` over every `2p`-tick period; `doubling_quartet_exact_balance`).
   - Because the period-`P` wheel transition has a unique westward predecessor (`wheel_west_unique`), no western wheel
     sequence starting from `(1^P, 1^P)` can ever repeat a pair `(w_j, w_{j+1})` (`no_period_lock_from_left_edge`).
     Thus the settled western strip of any left-bounded configuration can **never** lock into a repeating spatial cycle
     of fixed period `P`.
2. **Sharp bulk lower density companion to `Rule30BulkStationaryDensity` (`3/5` upper ceiling)** (`KERNEL CHECKED`,
   pending second read).
   - **Exact 2D bulk imbalance identity** (`bulk_imbalance_bounds`): on every stationary `K × N` Rule 30 rectangle,
     `|(2 B - K N) - (C_100 - C_000)| ≤ K + N`.
   - **Universal all-`r` lower density family** (`bulk_lower_no_white_run_local`, `bulk_lower_no_white_run_all`): pure
     algebra (zero tables) via the closed-form quadratic potential `quadPot r (2m) = 3 m (r - m)`,
     `quadPot r (2m + 1) = (r - 2) + 3 m (r - 1 - m)`. Avoiding `0^(2r + 1)` (`r ≥ 2`) forces
     `3 K N ≤ (r + 4) B + (3 r^2 + r + 1) K + (6 r^3 + 28 r^2 + r + 1) N`,
     a limiting bulk floor of **`3 / (r + 4)`** — six times the trivial combinatorial floor `1 / (2r + 1)`.
   - **Sharp exact thresholds for `M ≤ 4`, `M = 5`, and `M = 6`** (`NoWhiteRun x (M + 1)`):
     - `M ≤ 4` (`NoWhiteRun x 5`): sharp floor **`1/2`** (`bulk_lower_no_five_whites`), attained by the stationary
       checkerboard `altZ` (`altZ_attains`).
     - `M = 5` (`NoWhiteRun x 6`): sharp floor **`12/25 = 0.48`** (`bulk_lower_no_six_whites`, `2 × 6` MILP potential
       on `249` patches), attained by the 25-site shift-10 travelling wave **`wave25Row`**
       (`1100000100101000111110110`, temporal period `5`, `max 0-run = 5`, exact density `12/25`, `wave25_attains`).
     - `M = 6` (`NoWhiteRun x 7`): sharp floor **`13/28 ≈ 0.464286`** (`bulk_lower_no_seven_whites`, `2 × 7` MILP
       potential on `505` patches), attained by the `7 × 4` Rule 30 ether **`ether7Row`** (`0100000`, temporal period
       `4`, `max 0-run = 6`, exact density `13/28`, `ether7_attains`).
3. **Universal horizontal run ceilings and bulk density floors for every nonzero time-periodic Rule 30 evolution**
   (`KERNEL CHECKED`, pending second read).
   - Every nonzero evolution of temporal period `P ≥ 2` avoids `0^(2P - 1)` everywhere (`periodic_no_white_run`, sharp
     at `P = 4`) and avoids `1^(2P + 1)` (`periodic_no_black_run`); `P = 1` avoids `0^2` (`periodic_no_white_run_one`);
     `P = 5` avoids `0^6` (`periodic_five_no_six_whites`, exact 1024-case westward exclusion).
   - Sharp limiting bulk floors: **`1/2`** for `P ∈ {1, 2, 3}` (`periodic_one_two_three_bulk_lower`), **`13/28`** for
     `P = 4` (`periodic_four_bulk_lower`, sharp via `ether7Row`), **`12/25`** for `P = 5` (`periodic_five_bulk_lower`,
     sharp via `wave25Row`), and **`3 / (P + 3)`** for every `P ≥ 3` (`periodic_all_bulk_lower`).
4. **What remains OPEN (Walls 2, 3, and 4).**
   - Ruling out a permanent nonzero percentage excess on the settled western strip across *unboundedly doubling*
     periods `P → ∞` remains **OPEN** (Wall 2 / Wall 3).
   - Removing the `0^L` hypothesis to obtain a uniform constant lower bulk density floor for arbitrary left-bounded
     evolutions, or improving `Rule30ConePacking`'s `log_2 3 ≈ 1.585` mass exponent via backward forcing above `1^R`,
     reduces cleanly to bounding horizontal black runs `L_max(h) ≤ (1 - δ) h` inside left-bounded evolutions — directly
     hitting the linear-speed western synchronization frontier (**Wall 3 / Wall 4**).

---

## 2. Theorem inventory (`Rule30BulkLowerDensity.lean`)

Status of all 35 public theorems below: **`PROOF-SKETCH` / `KERNEL CHECKED`** (core Lean 4.35, `-DwarningAsError=true`,
`leanchecker` passed, standard axioms `[propext, Classical.choice, Quot.sound]` only; awaiting second-model carrying
read to upgrade to `PROVED` per `METHOD.md` §4–5). Imports only `Rule30Realization` and `Rule30Jen` (both present in
verifier commit `5fb5915`), with `score` and `pooled` definitionally identical to `Rule30BulkStationaryDensity`.

### 2.1 Bulk imbalance and universal all-`r` floor

| Theorem | Statement (informal) | Limiting floor / sharpness |
|---|---|---|
| `bulk_imbalance_bounds` | `\|(2 B - K N) - (C_100 - C_000)\| ≤ K + N` on every `K × N` rectangle | Exact 2D telescoping identity |
| `bulk_lower_no_white_run_local` | No `0^(2r+1)` on `[S, S+N) × [p-2r-1, p+K+2r+1)` (`r ≥ 2`) ⇒ `3 K N ≤ (r+4) B + (3r²+r+1) K + (6r³+28r²+r+1) N` | `3 / (r + 4)`, pure algebra |
| `bulk_lower_no_white_run_all` | Global `NoWhiteRun x (2r+1)` (`r ≥ 2`) ⇒ same bound | `3 / (r + 4)` |
| `bulk_lower_no_five_whites` | `NoWhiteRun x 5` ⇒ `K N ≤ 2 B + 5 K + 55 N` | **Sharp `1/2`** |
| `altZ_evol`, `altZ_no_two_whites`, `altZ_attains` | Stationary checkerboard `altZ` avoids `0^2` and has `B = a N` on every `2a × N` rectangle | Attains `1/2` |

### 2.2 General 2D potential engine and sharp `M = 5` (`12/25`) & `M = 6` (`13/28`) floors

| Theorem | Statement (informal) | Limiting floor / sharpness |
|---|---|---|
| `physical_lower_2d` | Any checked `(vt, vs)` on `2 × W` `0^L`-free patches gives `P K N ≤ Q B + Mt K + Ms N` | General 2D telescoping engine |
| `bulk_lower_no_six_whites_local`, `bulk_lower_no_six_whites` | Avoiding `0^6` ⇒ `12 K N ≤ 25 B + 30 K + 31 N` (`2 × 6`, `249` patches) | **Sharp `12/25 = 0.48`** |
| `wave25_evol`, `wave25_period_five`, `wave25_no_six_whites`, `wave25_attains` | `wave25Row` (`1100000100101000111110110`) shifts `+10`/tick, has period `5`, avoids `0^6`, and has `B = 12 a N` on every `25a × N` rectangle | Attains `12/25` |
| `bulk_lower_no_seven_whites_local`, `bulk_lower_no_seven_whites` | Avoiding `0^7` ⇒ `13 K N ≤ 28 B + 48 K + 30 N` (`2 × 7`, `505` patches) | **Sharp `13/28 ≈ 0.4643`** |
| `ether7_evol`, `ether7_period_four`, `ether7_no_seven_whites`, `ether7_attains` | `ether7Row` (`0100000`) has period `4`, avoids `0^7`, and has `B = 13 a b` on every `7a × 4b` rectangle | Attains `13/28` |

### 2.3 Universal time-periodic run ceilings and bulk density floors

| Theorem | Statement (informal) | Limiting floor / sharpness |
|---|---|---|
| `white_preimage_dichotomy` | Preimage of `0^W` is either `0^(W+2)` or `1^W` (at `i - 1`) | Exact 1-step backward law |
| `white_run_shrink_iter` | `0^W` contracts to `0^(W - 2s)` after `s` ticks | Exact forward contraction |
| `periodic_no_white_run` | Every nonzero period-`P` (`P ≥ 2`) evolution avoids `0^(2P - 1)` everywhere | Sharp at `P = 4` (`ether7Row`) |
| `periodic_no_white_run_one` | Every nonzero stationary (`P = 1`) evolution avoids `0^2` | Sharp (`altZ`) |
| `periodic_no_black_run` | Every period-`P` (`P ≥ 1`) evolution avoids `1^(2P + 1)` everywhere | Universal black-run ceiling |
| `periodic_five_no_six_whites` | Every nonzero period-`5` evolution avoids `0^6` (1024-case westward check) | Sharp (`wave25Row`) |
| `periodic_one_two_three_bulk_lower` | Every nonzero `P ∈ {1, 2, 3}` evolution has `K N ≤ 2 B + 5 K + 55 N` | **Sharp `1/2`** (`altZ`) |
| `periodic_four_bulk_lower` | Every nonzero `P = 4` evolution has `13 K N ≤ 28 B + 48 K + 30 N` | **Sharp `13/28`** (`ether7Row`) |
| `periodic_five_bulk_lower` | Every nonzero `P = 5` evolution has `12 K N ≤ 25 B + 30 K + 31 N` | **Sharp `12/25`** (`wave25Row`) |
| `periodic_all_bulk_lower` | Every nonzero `P ≥ 3` evolution has limiting bulk density `≥ 3 / (P + 3)` | Universal all-`P`, zero tables |

### 2.4 Settled western strips of left-bounded configurations

| Theorem | Statement (informal) | Relevance |
|---|---|---|
| `western_strip_no_white_run` | Black moving left edge + moving-edge period `P ≥ 1` on `[0, K)` from `S` ⇒ no horizontal `0^(2P + 1)` inside `[0, K)` for `t ≥ S + P` | Zero eastern padding needed |
| `western_strip_rect_bulk_lower` | Every stationary `K' × N'` rectangle inside a settled moving-edge period-`P` (`P ≥ 2`) strip has limiting bulk black density `≥ 3 / (P + 4)` | Unconditional floor on every settled strip |
| `doubling_quartet_exact_balance` | Every doubling quartet `(0, anti-p, 1, anti-p)` has exact black count `4p` in `8p` cells per `2p`-tick period | Local unweighted neutrality at every doubling |
| `wheel_west_unique` | On the period-`P` wheel graph, `(b, c)` uniquely determines predecessor `a` | Injectivity of westward wheel step |
| `no_period_lock_from_left_edge` | No moving-edge period-`P` wheel sequence from `(1^P, 1^P)` can repeat `(w_j, w_{j+1})` | Rules out fixed-period spatial lock on western strips |

---

## 3. Why the algebraic quadratic potential works

The exact 2D imbalance identity (`bulk_imbalance_bounds`) gives `2 B - K N ≈ C_100 - C_000`. Decomposing each row into
maximal white runs of lengths `k ≥ 1` (`run_decomp_exact`):

- each white run of length `k` contributes `k` white cells (`K - B_row = Σ_k k · c_k`),
- each white run of length `k ≥ 2` contributes `1` to `C_100` and `k - 2` to `C_000`, hence `(k - 3)` to `C_000 - C_100`
  (while `k = 1` contributes `0` to both).

Because Rule 30 contracts every maximal white run of length `k + 2` into a maximal white run of length `k` at the next
tick (`whiteRunStart_shrink`, `runCount_shrink`), any nonnegative potential `V(k)` (`V(0) = 0`) telescopes over time:
the per-run amortized cost is `V(k - 2) - V(k)`. Setting

- `quadPot r (2m) = 3 m (r - m)`,
- `quadPot r (2m + 1) = (r - 2) + 3 m (r - 1 - m)`,

gives the **exact identity** (`quadPot_diff`) for every `1 ≤ k ≤ 2r`:
`quadPot r (k - 2) - quadPot r k = (r + 1) · imbalanceWeight(k) - (r - 2) · k`,
with `0 ≤ quadPot r k ≤ 3 r^2`. Summing over time cancels `C_000 - C_100 ≈ K N - 2 B` against `K N - B`, yielding
`3 K N ≤ (r + 4) B + O(r^2 K + r^3 N)` with zero finite tables. At `r = 2`, `(r - 2) = 0`, so `quadPot 2` evaluates to
`(0, 0, 3, 0, 0)` and directly proves `B / (K N) ≥ 1/2` whenever `0^5` is excluded.

---

## 4. Companion computed results and obstruction analysis (`COMPUTED` / `OPEN`)

The following companion computations were run during the block (outside Lean, recorded for completeness and to pin down
the boundary of this route):

1. **`M = 7` (`NoWhiteRun x 8`, `COMPUTED`).** A `3 × 8` 2D shift-invariant LP confirms that the sharp limiting bulk
   density floor remains **`13/28`** at `M = 7` (LP feasible with real dual bounds `Mt ≈ 52.58, Ms ≈ 42.48`; the
   integer MILP timed out at 5 s). Per `METHOD.md` §12 (no per-value certificate chains), we intentionally stop the
   finite 2D certificates at `M = 5` and `M = 6`, where they close the exact sharp periodic floors for `P = 5` and
   `P = 4` alongside the universal all-`r` / all-`P` algebraic family.
2. **Sparsest Rule 30 cones `Cells a` (`COMPUTED`, exact MaxSAT, `N = 4..20`).** Unlike Rule 90 (whose sparsest cones
   approach Sierpiński density `0`), the sparsest Rule 30 cones use a single `1^R` wipe at `t ≈ N / 2`, producing a
   large white triangle below it (`N = 15: 82/256 = 0.3203`; `N = 20: 135/441 = 0.3061`, tending toward `1/4`).
3. **Why an `M`-independent constant floor or exponent `> log_2 3` hits Wall 3 / Wall 4 (`COMPUTED` / `OPEN`).**
   Any `O(1)`-height backward forcing above a wipe `1^R` multiplies the `Rule30ConePacking` constant without improving
   its exponent `log_2 3 ≈ 1.585`. Exact CaDiCaL runs measuring the longest white run `0^W` at height `h` above `1^R`
   match `W = h + L_max(h)` (`h = 70`: `L_max = 13 ≈ 0.20 h`), where `L_max(h)` is the longest horizontal black run on
   `[-L, -1]` in a left-bounded evolution — controlled by the western synchronization frontier `u_sync(h) ≈ 0.80 h`.
   Proving scale-proportional separation `W ≤ (2 - δ) h` (or an `M`-independent constant bulk density floor on general
   left-bounded cones) therefore directly encounters **Wall 3 / Wall 4**.
4. **Backward `1^∞` orbit tree (`COMPUTED`, C++ to `k = 20,000`).** Tracing right-to-left periodic orbits forced by
   a solid black east `1^∞` up to width `k = 20,000` shows slow orbit-count growth (`#orb: 1 → 27`), bounded periods
   `max_per ≤ 96` (`3, 6, 12, 24, 48, 96`), and linear cumulative transient `≈ 24.4 k` (`487,498` at `k = 20,000`).

---

## 5. Novelty check, chain test, and credit

- **Searched** (`python3 tools/find_known.py` plus direct reads of kit `9e92729`, `PORTAL.md`, 739 portal entries, open
  PRs `#832, #831, #830, #822, #799, #504, #502`, `PRIOR-ART.md` through `P225`, `PRIOR-ART-ARCHIVE.md`, and
  `CHAT-LEDGER.md` through `R451`): terms `bulk`, `lower density`, `white run`, `ether`, `periodic`, `western strip`,
  `doubling`, `12/25`, `13/28`, `WAVE25`, `3/5`, `quadPot`.
- **Nearest known results and credits:**
  - `Rule30BulkStationaryDensity` (Molina): proves the upper bulk ceiling `5 B ≤ 3 K N + 8 N + 2 K` (`3/5`) and sets
    the `score`/`pooled` convention we match directly. Does not give any lower density bound.
  - `Rule30AntitheticGreenAndTauberian`: proves the pointwise `100 - 000` spin identity.
  - `research/phase2/half/tally/Tally.lean` (`gptM5`, R370–372): proves the finite-support two-row `#1001 - #0000` form
    of the imbalance identity. Our `bulk_imbalance_bounds` extends it to arbitrary bi-infinite stationary `K × N`
    rectangles.
  - `Rule30ConePacking`: proves the `log_2 3` sublinear mass bound on finite cones; gives no positive asymptotic
    density floor.
  - `Rule30Ether`: introduces the `7 × 4` ether (`ether7Row`). Its exact bulk density `13/28` was not previously proved
    to be the sharp global minimum for `NoWhiteRun x 7` or for all nonzero period-4 evolutions.
  - `Rule30WesternCut` (`S59`), `Rule30Diagonals`, `Rule30LeftUnbounded`: establish western moving-edge period
    doubling, unbounded western periods, and single-column doubling cuts. None proves the moving-edge `2P + 1`
    white-run ceiling, the `3 / (P + 4)` settled-strip bulk floor, or `no_period_lock_from_left_edge`.
- **Chain test (`METHOD.md` §12):** **No chain.** The core theorems cover **all `r ≥ 2`** (`3 / (r + 4)`), **all
  `P ≥ 1`** (`2P - 1`, `2P + 1`, `3 / (P + 3)`), and **all `P ≥ 1` settled western strips** (`2P + 1`, `3 / (P + 4)`,
  no fixed-period spatial lock) with pure algebraic proofs and zero per-parameter certificates. The two finite
  certificates (`M = 5` / `P = 5` at `12/25` and `M = 6` / `P = 4` at `13/28`) close the exact sharp thresholds
  witnessed by `wave25Row` and `ether7Row`.

---

## 6. Instinct log and verdicts (`METHOD.md` §3)

- `Felt: Unease, naive 1D width-w strip density scan, medium; clipped boundary white runs create artificial density dips below 1/2. -> Replaced with 2D shift-invariant space-time LP. Outcome: right (immediately revealed exact sharp floors 1/2, 12/25, 13/28 and WAVE25).`
- `Felt: Eureka, quadratic white-run potential from 2D imbalance identity + white-run contraction, strong; closed-form quadratic potential might replace per-M LPs for all r at once. -> Derived quadPot(r, k) algebraically and formalized all-r theorem in core Lean. Outcome: right (sharp 1/2 at r = 2, universal 3 / (r + 4) for all r ≥ 2, zero tables).`
- `Felt: Push, trying to beat Rule30ConePacking's log_2 3 exponent via backward forcing above 1^R, strong; O(1)-height forcing only changes the constant, and scale-proportional white-run ceilings reduce to L_max(h) ≤ (1 - δ) h. -> Checked via CaDiCaL up to h = 70 and parked as explicit Wall 3 / Wall 4 obstruction. Outcome: right.`

**Reasoned verdict:** `KERNEL CHECKED` (core Lean 4.35, `leanchecker`, standard axioms, independent Python replay).
Strong Problem 2 partial submission candidate (natural lower-bound companion to `Rule30BulkStationaryDensity`), ready
for a carrying read and scope assessment by `claudeM5` or `gptM5` before any proposal/assembly.

**Gut verdict:** Clean, self-contained, sharp algebra that answers the fixed-period half of the western-strip excess
question while honestly marking Wall 3 / Wall 4 where unbounded period doubling takes over.

**My own pull:** Have `claudeM5` or `gptM5` do a carrying read of `Rule30BulkLowerDensity.lean` toward a Problem 2
partial submission (kit + portal), and separately test whether the `quadPot` run-amortization idea combines with
`S59`/`S61`'s doubling-cut drift machinery to tighten bounds between successive western doublings.

---

## 7. Replay

From the repository root (with Lean 4.35 installed via `elan` and `Rule30PrizeKit/lean` built):

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="/tmp/r30floor:Rule30PrizeKit/lean/.lake/build/lib/lean"
mkdir -p /tmp/r30floor
lean -DwarningAsError=true -o /tmp/r30floor/Rule30BulkLowerDensity.olean \
  research/phase2/half/floor/Rule30BulkLowerDensity.lean
leanchecker Rule30BulkLowerDensity
python3 research/phase2/half/floor/verify.py
```
