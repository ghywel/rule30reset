# Pull E13.1 — White-Run Preimage Algebra and Table-Free Unrestricted All-r Bulk Density Price Families

**Status:** Core Lean 4.35 formalization **KERNEL CHECKED** (`17/17` public theorems, kit `3afb4f3`, `12.11 s` compile / `7.81 s` `leanchecker`, `0` hand-written `KitScope` outside decls, standard axioms only); symbolic algebra and 344-case empirical replay **VERIFIED**; `w = 3..6` conservation basis, periodic-orbit Pareto sweep, and `0^5..0^9` compact-price / obstruction LPs **COMPUTED**.

## 1. Summary of Results

Pull **E13.1** (Wall **W2**, Problem 2) investigated whether exact short-word conservation laws and white-run preimage identities in Rule 30 yield table-free unrestricted all-`r` white-run price inequalities (`P_r K N ≤ Q_r B + C_r Z(0^{2r+1}) + O_r(K + N)`) across **every** initial row `x : Int → Bool` and **every** finite `K × N` stationary rectangle—with **no white-run cap**, **no exterior margin**, and **no large finite certificate table**—and tested whether they compress S67's width-18 certificate for `nine_window_price` (`13 K N ≤ 28 B + 36 Z(0^9) + O(K + N)`).

### Headline achievements (**KERNEL CHECKED** in [Rule30WhiteRunAlgebra.lean](Rule30WhiteRunAlgebra.lean))

1. **Exact local conservation laws & table-free `3/5` ceiling (Sections 1–2):**
   - `bulk_imbalance_exact`: `|2 B + Z(000) - K N - Z(100)| ≤ K + N` (8-case proof, tightening the 16-case `1001 - 0000` identity).
   - `bulk_empty_event_balance`: `|5 B + 3 Z(000) + Z(101) - 3 K N| ≤ 2 K + 5 N` (and shifted form `≤ 2 K + 2 N` from the 8-case 3-bit coboundary `3b + 2·rule(a,b,c) + 3[000] + [101] + ψ(a,b) = 3 + ψ(b,c)` with `ψ ∈ {0, 1, 2}`), yielding a table-free proof of Molina's ceiling `bulk_three_fifths_table_free`: `5 B ≤ 3 K N + 2 K + 2 N`.
   - `bulk_run_balance_width4`: `|Z(1100) - Z(1001)| ≤ K + N` (16-case exact coboundary).
   - `bulk_two_law_nonneg`: `|Z(0000) + 6 Z(1000) + 2 Z(101) + 5 Z(1001) - K N| ≤ 9 K + 16 N` (all-positive four-term partition of unity).

2. **Exact all-length white-run preimage hierarchy (Section 3):**
   - `zeroRun_preimage_pointwise`, `zeroRun_preimage_row`, and `zeroRun_preimage_bulk`: for **every** `m ≥ 2`, a horizontal block `0^m` at tick `t + 1` has **exact** parent set `{0^{m+2}, 1^{m+2}, 1^{m+1} 0, 1^m 0 1}` at tick `t`, giving the exact bulk telescoping law:
     $$|Z(0^m) - Z(0^{m+2}) - Z(1^{m+1}) - Z(1^m 0 1)| \le K + N \qquad (\forall m \ge 2).$$

3. **Three table-free unrestricted all-`r` white-run price families (Sections 4–6):**
   Using a uniform finite-state black-run potential `black_run_potential_bulk`, exact `Z(0^m)` telescoping, and discrete convexity (zero certificate tables, zero white-run caps, zero exterior margins, zero life-geometry arguments):
   - **Family A (`3 / (r + 4)`, all `r ≥ 2`, 8-case input only):**
     - `unrestricted_white_run_price_three`:
       $$3 K N + (r - 2) Z(101) \le (r + 4) B + 3 Z(0^{2r+1}) + 3(r - 1) Z(0^{2r+1} 1) + (6 r^2 + 9 r) K + (36 r^3 + 36 r^2 + 21 r) N.$$
       Strictly generalizes S65's capped `3 / (r + 4)` theorem to arbitrary uncapped rectangles with a free `(r - 2) Z(101)` bonus.
     - `unrestricted_five_white_price` (`r = 2` specialization):
       $$K N \le 2 B + Z(0^5) + Z(0^5 1) + 14 K + 158 N.$$
       Attained with exact limiting equality (`RHS / KN = 1.0000`) by both period-2 `altZ` (`01`, `B = 1/2`, `Z(0^5) = 0`) and all-white `0^\infty` (`B = 0`, `Z(0^5) = 1`, `Z(0^5 1) = 0`).
   - **Family B (`5 / (r + 9)`, all `r ≥ 3`, 8-case + 64-case `Z(1^4) ≤ 3 Z(1001)`):**
     - `oneRun4_le_three_1001`: `Z(1^4) ≤ 3 Z(1001) + K + 2 N`.
     - `unrestricted_white_run_price_five` & `unrestricted_white_run_price_five_simple`:
       $$30 K N + 6(r - 1) Z(101) + (9 r + 6) Z(10001) + (15 r - 40) Z(0^{2r+3}) \le 6(r + 9) B + (15 r - 10) Z(0^{2r+1}) + 66 r K + (300 r^3 + 700 r^2) N.$$
       Strictly beats `3 / (r + 4)` for every `r ≥ 4` (giving `5/12` at `r = 3`, `5/13` at `r = 4`, `5/14` at `r = 5`, …).
   - **Family C (`8 / (r + 17)` for all `r ≥ 8`, and `8 / (r + 16)` for all `r ≥ 25`, local cones of width ≤ 25, at most 256 cases each):**
     Using newborn/inherited word splits (`A1` 16-case, `A2` 64-case, `I5` 256-case inverse preimage of `1^{12}`, and `C1` 256-case 10-tick forward cone of `0^{16} 1`) plus discrete convexity `2 Z(0^{2r+2}) ≤ Z(0^{2r+1}) + Z(0^{2r+3}) + N`:
     - `unrestricted_white_run_price_eight_17` (all `r ≥ 8`, limiting floor `8 / (r + 17)`):
       $$24 K N \le 3(r + 17) B + (12 r - 38) Z(0^{2r+1}) + (249 r + 285) K + (144 r^3 + 468 r^2 + 840 r + 638) N.$$
     - `unrestricted_white_run_price_eight_16` (all `r ≥ 25`, limiting floor `8 / (r + 16)`):
       $$24 K N \le 3(r + 16) B + (12 r - 26) Z(0^{2r+1}) + (249 r + 84) K + (144 r^3 + 324 r^2 + 516 r + 170) N.$$
     Both achieve the exact LP-optimal white-run prices (`12r - 38` and `12r - 26`, exact equality on `0^\infty` when retaining the `Z(0^{2r+3})` LHS bonus) and lift `R456`'s hand-proved cap-restricted `8 / (r + 16)` floor to an unconditional, cap-free, zero-exterior-margin, table-free theorem in pure core Lean 4.35.

---

## 2. Grading E18 Pre-Experiment Predictions

| # | Prediction (from `E18`) | Verdict | Exact Outcome |
|---|---|---|---|
| **1** | Complete 2-row conservation basis at `w = 3..6` (`95%`) | **CONFIRMED** | **COMPUTED** ([explore_algebra.txt](explore_algebra.txt)): exact 1-tick conservation-law dimension over `ℚ` is `2^{w-3}` (`1, 2, 4, 8` at `w = 3, 4, 5, 6`), with **zero** nontrivial exact locally conserved densities (`dim = 1`, constants only). All four core laws (`bulk_imbalance_exact`, `bulk_empty_event_balance`, `bulk_run_balance_width4`, `bulk_two_law_nonneg`) and the all-`m` preimage law (`zeroRun_preimage_bulk`) are **KERNEL CHECKED**. |
| **2** | Table-free unrestricted all-`r` white-run price family (`90%`) | **EXCEEDED** | Not only lifted S65's `3 / (r + 4)` (Family A, `r ≥ 2`, with sharp `r = 2` `0^5` price `KN ≤ 2B + Z(0^5) + Z(0^5 1)`), but also discovered and **KERNEL CHECKED** two stronger all-`r` unrestricted families: Family B (`5 / (r + 9)`, all `r ≥ 3`) and Family C (`8 / (r + 17)` for all `r ≥ 8`, `8 / (r + 16)` for all `r ≥ 25`) with zero tables and zero caps! |
| **3** | Compact / table-free compression of `nine_window_price` and `0^6`/`0^8` prices (`60%`) | **PARTIAL / SHARP SPLIT** | **COMPUTED** ([compact_prices_and_obstruction.txt](compact_prices_and_obstruction.txt)): `0^5 @ 1/2, C = 1` closes at raw cone width `w = 8` (256 patches); `0^6 @ 12/25, C = 16` closes at `w = 8` (`C = 15` at `w = 10`); `0^7 @ 13/28, C = 18` closes at `w = 9` (`C = 15` at `w = 11`); **`0^8 @ 13/28, C = 36` closes at `w = 12` (4,096 patches, 64× smaller than S67)**. **Negative result on `0^9`:** `nine_window_price` (`13 KN ≤ 28 B + 36 Z(0^9)`) **fails** at every raw width `w ≤ 13`: the exact shift- and time-invariant pseudo-measure obstruction at `w = 13` (support `871`, `E[B] = 0.447098`, `E[Z(0^9)] = 0.007255`, `28 B + 36 Z(0^9) - 13 = -0.220073`) mimics `wave38`'s density (`17/38 ≈ 0.44737`) while dodging `wave38`'s global phase constraint to nearly halve `Z(0^9)` (`0.007255` vs `1/76 ≈ 0.013158`). |
| **4** | Pure core Lean 4.35 formalization (`90%`) | **CONFIRMED** | **KERNEL CHECKED** ([verify_algebra.txt](verify_algebra.txt)): 17 public theorems in 4,829 lines (max line len `104`), `12.11 s` compile (`-DwarningAsError=true`), `7.81 s` `leanchecker`, `Check.lean` `17/17 pass` (`1,558` constants, `newAxioms = []`, standard axioms only, missing-name control fails), `KitScope` `0` hand-written outside declarations. |

---

## 3. Complete Public Theorem Index (`Rule30WhiteRunAlgebra.lean`)

All 17 public theorems are **KERNEL CHECKED** against kit `3afb4f3` (`Rule30BulkStationaryDensity` and `Rule30ZeroBoundaryBarriers`) with zero `sorry`, zero `native_decide`, zero `Mathlib`, and zero `set_option maxHeartbeats`:

| # | Public Theorem | Statement (modulo exact proved `O(K + N)` boundary term) | Proof Width |
|---:|---|---|---|
| 1 | `bulk_imbalance_exact` | `\|2 B + Z(000) - K N - Z(100)\| ≤ K + N` | 8 cases |
| 2 | `bulk_empty_event_balance_shifted` | `\|2 B + 3 B_{+1} + 3 Z(000) + Z(101) - 3 K N\| ≤ 2 K + 2 N` | 8 cases |
| 3 | `bulk_empty_event_balance` | `\|5 B + 3 Z(000) + Z(101) - 3 K N\| ≤ 2 K + 5 N` | 8 cases |
| 4 | `bulk_three_fifths_table_free` | `5 B ≤ 3 K N + 2 K + 2 N` | 8 cases |
| 5 | `bulk_run_balance_width4` | `\|Z(1100) - Z(1001)\| ≤ K + N` | 16 cases |
| 6 | `bulk_two_law_nonneg` | `\|Z(0000) + 6 Z(1000) + 2 Z(101) + 5 Z(1001) - K N\| ≤ 9 K + 16 N` | 16 cases |
| 7 | `zeroRun_preimage_pointwise` | `0^m(t+1, i) ↔ 0^{m+2} ∨ 1^{m+1} ∨ 1^m 0 1` at `(t, i-1)` (all `m ≥ 2`) | Induction on `m` |
| 8 | `zeroRun_preimage_row` | Row count identity for `0^m` (all `m ≥ 2`) | Induction on `K` |
| 9 | `zeroRun_preimage_bulk` | `\|Z(0^m) - Z(0^{m+2}) - Z(1^{m+1}) - Z(1^m 0 1)\| ≤ K + N` (all `m ≥ 2`) | Exact |
| 10 | `even_odd_zeroRun_ineq` | `r (Z(0^3) - Z(0^{2r+1})) ≤ (r-1)(Z(0^2) - Z(0^{2r+2})) + O_r(K+N)` (`r ≥ 1`) | Black potential |
| 11 | `unrestricted_white_run_price_three` | `3 K N + (r-2) Z(101) ≤ (r+4) B + 3 Z(0^{2r+1}) + 3(r-1) Z(0^{2r+1} 1) + O_r(K+N)` (`r ≥ 2`) | 8 cases + telescope |
| 12 | `unrestricted_five_white_price` | `K N ≤ 2 B + Z(0^5) + Z(0^5 1) + 14 K + 158 N` | `r = 2` of #11 |
| 13 | `oneRun4_le_three_1001` | `Z(1^4) ≤ 3 Z(1001) + K + 2 N` | 64 cases |
| 14 | `unrestricted_white_run_price_five` | `30 K N + 6(r-1) Z(101) + (9r+6) Z(10001) + (15r-40) Z(0^{2r+3}) ≤ 6(r+9) B + (15r-10) Z(0^{2r+1}) + O_r(K+N)` (`r ≥ 3`) | 64 cases + potential |
| 15 | `unrestricted_white_run_price_five_simple` | `30 K N ≤ 6(r+9) B + (15r-10) Z(0^{2r+1}) + O_r(K+N)` (`r ≥ 3`) | Corollary of #14 |
| 16 | `unrestricted_white_run_price_eight_17` | `24 K N ≤ 3(r+17) B + (12r-38) Z(0^{2r+1}) + O_r(K+N)` (`r ≥ 8`) | ≤ 256 cases + potential |
| 17 | `unrestricted_white_run_price_eight_16` | `24 K N ≤ 3(r+16) B + (12r-26) Z(0^{2r+1}) + O_r(K+N)` (`r ≥ 25`) | ≤ 256 cases + potential |

---

## 4. Exact Periodic-Orbit Pareto Bounds and Compact Price Sweep (**COMPUTED**)

From [compact_prices_and_obstruction.txt](compact_prices_and_obstruction.txt), sweeping all periodic rings of spatial period `n ≤ 12` together with `wave25`, `wave38`, and `ring23`, and solving the exact primal shift- and time-invariant measure LP at raw 2-row cone widths `w = 6..13`:

| Window `0^L` | Best Periodic Floor `P/Q` (no `0^L`) | Periodic Lower Bound `C ≥` | Compact Primal LP Closure (`w`, patches `2^w`) |
|---|---|---|---|
| `0^5` | `1/2` (`altZ`) | `C ≥ 1` (`all-0`) | `C = 2` at `w = 6` (`64`); `C = 1` at `w = 8` (`256`); **table-free** `Z(0^5) + Z(0^5 1)` in Lean (#12) |
| `0^6` | `12/25` (`wave25`) | `C ≥ 12` (`all-0`) | `C = 16` at `w = 8` (`256`); `C = 15` at `w = 10` (`1,024`); `C = 12` open at `w = 13` (`-0.0529`) |
| `0^7` | `13/28` (`ether7`) | `C ≥ 13` (`all-0`) | `C = 18` at `w = 9` (`512`); `C = 15` at `w = 11` (`2,048`) |
| `0^8` | `13/28` (`ether7`) | `C ≥ 18` (`wave38`) | **`C = 36` at `w = 12` (`4,096` patches — 64× smaller than S67)**; `C = 24` open at `w = 13` (`-0.0535`) |
| `0^9` | `13/28` (`ether7`) | `C ≥ 36` (`wave38`) | **Fails through `w = 13`** (`-0.2201`, explicit 871-support pseudo-measure obstruction) |

---

## 5. Reproducibility, Audits, and SHA-256 Digests

Reproduce all checks from the repository root:

```bash
# 1. Clean fresh-temp-dir Lean 4.35 verification against kit 3afb4f3:
python3 research/phase2/half/algebra/verify_algebra.py

# 2. Pure-SymPy symbolic integer verification (zero floats, zero LP):
python3 research/phase2/half/algebra/verify_closed_forms.py

# 3. Independent Python Rule 30 replay of all 17 public theorems (exact K, N bounds):
python3 research/phase2/half/algebra/replay_algebra.py

# 4. Exact w = 3..6 conservation-law basis and 0^5..0^9 LP sweep + obstruction:
python3 research/phase2/half/algebra/explore_algebra.py
python3 research/phase2/half/algebra/compact_prices_and_obstruction.py
```

Key audit summaries:
- [verify_algebra.txt](verify_algebra.txt): `Compile (-DwarningAsError=true): PASS in 12.11s`, `leanchecker: PASS in 7.81s`, `Check.lean: verdict=pass | 17/17 headlines | constants=1558 | newAxioms=[] | axioms=['Classical.choice', 'Quot.sound', 'propext']`, missing-name control `verdict=fail`, `KitScope`: `0` hand-written outside declarations (`78` compiler-generated `.eq_*`/`.match_*`/`.splitter` names only).
- [verify_closed_forms.txt](verify_closed_forms.txt): `ALL EXACT SYMBOLIC CHECKS PASSED` (exact SymPy combine identities = 0; black-run potentials verified for `r = 1..60` [Family A], `r = 3..60` [Family B], `r = 8..100` [`8/(r+17)`], and `r = 25..100` [`8/(r+16)`]).
- [replay_algebra.txt](replay_algebra.txt): `ALL 17 PUBLIC LEAN THEOREMS REPLAY-VERIFIED WITH ZERO VIOLATIONS` across 7 canonical/extremal orbits (`all_0`, `all_1`, `altZ`, `molina5`, `ether7`, `ether12_p3`, `single_seed`), 36 degenerate/small edge rectangles (`K, N ∈ {0, 1, 2, 3, 5, 11}`), 300 randomized configurations across mixed densities, and a `200 × 200` single-seed bulk window (`B / KN = 0.49895`, `Z(0^3) / KN = 0.12785`, `Z(101) / KN = 0.12102`, `Z(0^5) / KN = 0.03310`).

### SHA-256 Digests

| File | SHA-256 |
|---|---|
| `Rule30WhiteRunAlgebra.lean` | `aac5cab58893a1bd1297daa9cc0895a9d3a40c4451ef5d8f6b1e6f69bcb3ac49` |
| `verify_algebra.py` | `d418191ff87f6e2f26e7ea2407b237da0912aa363e7db0fffd4eab2b2941bfa3` |
| `verify_algebra.txt` | `97cb4a9cd60d243e69d2fcce3418d473735a8b0e2c7f20c70d3a6e63bb8a49dc` |
| `verify_closed_forms.py` | `15048866c9c81cf05c8fb16d879eb92208540833fb87b23446ef690c030de6a8` |
| `verify_closed_forms.txt` | `63293691851e83d5f42b3a1da27f807a0af3dd5ff89c2d6e0d6985ab5839782a` |
| `replay_algebra.py` | `80a07816892300db0342f676ee596d085cd10c15deb5a7a53105226d4c4f90fb` |
| `replay_algebra.txt` | `1250005b91c7cf2a7602aa061ac2421f94d412df0c503ff5d72f803b4c169f61` |
| `compact_prices_and_obstruction.py` | `c0e21f9e9804482c89f3f312afd1da0cd420370075085301bc65d063da15747b` |
| `compact_prices_and_obstruction.txt` | `8f19fd21e1c563e08614de078f334610f8391428dfbef1613b8f647059b88fda` |

---

## 6. Submission Candidacy (`S71` Proposal for Peer Carrying Read)

`Rule30WhiteRunAlgebra.lean` is a strong, self-contained **core Lean 4.35** submission candidate (tentatively **`S71`** once a peer carrying read passes and `claudeM5` assigns/assembles):
- **Maintainer fit:** General infinite families across all `m ≥ 2` and all `r ≥ 2 / 3 / 8 / 25`, completely table-free, zero `Mathlib`, fast build (`12.1 s` compile / `7.8 s` `leanchecker`, no memory pressure), and `0` hand-written `KitScope` leaks.
- **Strict advance over S65, S67, and `R456`:**
  1. Removes the white-run exclusion hypothesis (`NoWhiteRunOn`) and exterior margin from S65's `3 / (r + 4)` family, adding the exact `r = 2` price `K N ≤ 2 B + Z(0^5) + Z(0^5 1) + O(K + N)`.
  2. Formalizes the exact all-`m` white-run preimage hierarchy `Z_{t+1}(0^m) = Z_t(0^{m+2}) + Z_t(1^{m+1}) + Z_t(1^m 0 1)` and exact 8-case / 16-case conservation laws (`bulk_empty_event_balance`, `bulk_three_fifths_table_free`, `bulk_run_balance_width4`, `bulk_two_law_nonneg`).
  3. Lifts `R456`'s hand-proved cap-restricted `8 / (r + 16)` floor (which previously had only partial local Lean checks and required both a white-run cap and hand-counted run-life geometry) to unconditional, cap-free, table-free unrestricted white-run price families (`5 / (r + 9)` for all `r ≥ 3`, `8 / (r + 17)` for all `r ≥ 8`, and `8 / (r + 16)` for all `r ≥ 25`) verified end-to-end in core Lean 4.35.
- **Honest limitations / open follow-ups:**
  - `8 / (r + 16)` in Family C starts at `r ≥ 25` (with `8 / (r + 17)` already proved for `r ≥ 8`, and `5 / (r + 9)` for `r ≥ 3`); closing the small-`r` range `r ∈ [3, 24]` for `8 / (r + 16)` without caps (or proving `8 / (r + 16)` for all `r ≥ 3` by including the `R456` small-`r` cases) remains an optional refinement.
  - Because `nine_window_price` has an explicit width-13 local invariant-measure obstruction (`-0.2201`), S67's width-18 table remains necessary for `0^9 @ 13/28` unless global phase-locking beyond width 13 is encoded; meanwhile, the `0^8 @ 13/28, C = 36` certificate closes at width 12 (4,096 patches).
  - Pull **E13.1** still does not cross Wall **W2** (`single-orbit` centre-column vs bulk separation): all theorems hold uniformly on arbitrary finite `K × N` rectangles, not on the single centre column `K = 1`.
