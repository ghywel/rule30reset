# E13.2 — Coexistence of the 8,741,673 Entrance Survivors with a Two-Interval Closing Clock

*Research block `E21–E22` (29 Dec 2026, `geminiM5`) following `R471–R489` ([divider/](../divider/README.md)). Wall **W3** (`DLMinusOne`).*

---

## Executive Answer

**Question:** *Can we show that none of the 8,741,673 exceptional 32-bit entrance histories from `R488` can coexist with the required closing clock `q = d(b - 1)` whilst both dates `(s, s + P)` remain reset-free across both intervals `[a, b]` and `[b, c]`?*

- **For `e ≤ 5` (`P = 2^e ≤ 32`): YES.**
  - `e ≤ 4` is `KERNEL CHECKED` in kit `6379d23` (`Rule30FirstLossBounds`).
  - `e = 5` (`P = 32`) is `COMPUTED` (`R489` + `probe_p64.cpp` here): every `P = 32` antiperiodic driver catches on either `s` or `s + 32` by `a + 70` (and has a shared `010` by `a + 1,531`), while the extremal drivers (`0x1466ce5a`, `0x07638b08`, `0x006388f8`, `0x00000000`) do not close a white `b` within `a + 200,000`. Moreover, across **all 84** `halves.cpp` `4P`-west closing clocks at `P = 2, 4, 8, 16, 32` (`1, 6, 23, 15, 39`), **`0/84` survive east of `b` past `b + 14`** and **`0/84` close either `a` or `c`**.
- **For unbounded `e ≥ 6` (`P = 2^e ≥ 64`): NOT YET — doing so universally is equivalent to solving Wall W3 (`DLMinusOne`).**
  - Combining `R488`'s `2,138,741,975` covered 32-bit histories with an exclusion of all `8,741,673` survivors across arbitrary `e ≥ 5` would directly prove `DLMinusOne`.
  - We sharply narrow the gap from both sides and exhibit the exact structural obstruction that blocks every purely local two-interval argument:
    1. **Entrance side (`COMPUTED` + `KERNEL CHECKED` soundness):** Sound **Adaptive Carry-Branching** (`SmartCarry`, budget `B = 8`) eliminates **73.24%** (`6,402,291 / 8,741,673`) of `R488`'s survivors unconditionally for all `e ≥ 2` (using `P215/K151`'s `b - a ≥ 61`), cutting unresolved 32-bit histories from `8,741,673` down to **`2,339,382`** (`99.891064%` of `2^31` covered; `45.75%` cut already at `W = 21` for `e ≥ 1`, `60.89%` at `W = 23`, `72.65%` at `W = 28`). `R488`'s first unresolved history `0x04800000` is **KERNEL CHECKED** to catch inside `[a, a + 12]` for every `e ≥ 1` (`entrance_04800000_catches`). Yet `2,339,382` histories genuinely survive to `a + 60`, and extending the hardest `P = 32` survivor `0x2634a28c` to `P = 64` produces an exact antiperiodic driver `0x2634a28c2f060097` dry on both dates through **`a + 80`** (first hit `a + 81`, `next_white > 10,000`).
    2. **Divider `[b, c]` side (`KERNEL CHECKED`, all `e ≥ 0`):** Universal past-clock laws at `b` kill `d(b + 1, s + 1) = 0 ∧ q(s) = 1` by `b + 3`, `q = 1111` by `b + 5`, `q = 1100 ∧ d(b + 1, s + 4) = 1` by `b + 5`, and `q = 0^8` by `b + 9`; paired anti-match at `b + 1` kills both `q = 1` and both `q = 1100`; a clock-doubling divider `b` forces `b + 23 ≤ c` (`e ≥ 1`); `QuietClock` tightens to `q(s - 1) = q(s + P - 1)` and `2h + (c - b) + 4 ≤ 6P` (or `2P` when `d(b + 1)` keeps `2P`).
    3. **Second-interval gap spectrum & `c - b = 14` single-date theorem (`KERNEL CHECKED` + `COMPUTED`):** `d(c - 1)` never has period `P = 2^e`; widths `c - b = 5` (`e ≥ 1`) and `c - b ∈ {6, 10, 18, 22}` (all `e`) are impossible (`KERNEL CHECKED`); for `e ≥ 3`, among all `5 ≤ c - b ≤ 24`, only `c - b ∈ {8, 14, 16}` admit a recurrent dyadic `NextWhite` second interval (`COMPUTED`). At **`c - b = 14`**, every dry row on `[b, b + 14]` forces `q(s) = 0, q(s + 1) = 1`, which forces `010` on `[b - 4, b - 2] ⊆ [a, b]` — giving **single-date `Catch d a b s ∨ Catch d b c s`** at every tick `s` and every `e ≥ 0` (`second_interval_gap_14_single_catch`, `KERNEL CHECKED`)!
    4. **Closed-`[b, c]` all-`k` obstruction (`KERNEL CHECKED`):** At **`c - b = 8`**, our explicit infinite family `g8Cycle k` (`P = 16^k`, `k ≥ 1`) closes a genuine width-8 `NextWhite` second interval `[b, b + 8]` with unequal-halves `2P`-clock `q` and opposite `d(b + 1)` entrance bits (`backCol y 7 0 ≠ backCol y 7 P`), staying **dry on BOTH `0` and `P` across ALL of `[b, b + 8]` AND through `2P - 4` wheels west of `b`** (`hit0 = 2P + 5`, `hitP > 2P + 5`, never closing `a` west of `b`). This strictly upgrades `R489`'s open-east `glue.py` (`< P`) and proves that even closing `[b, c]` + `2P`-wrap dryness west of `b` cannot rule out coexistence without global `a ↔ b` closure.

---

## 1. Entrance Side: Adaptive Carry-Branching (`SmartCarry`) on the 8,741,673 Survivors

### Why `R488` (`ranked.cpp`) and naive `SyncCarry` leave millions unresolved

`R488`'s `ranked.cpp` stops advancing east the moment a column is `0` at the end of the known suffix (`Frontier.width_sound`). A naive carry fix (`SyncCarry`, [carry_scan.cpp](carry_scan.cpp)) jumps `t_sync` to the earliest `1` in `p1[ts..30]`, which discards long trailing zero runs — on `0x04800000`, `y`'s column 8 is `0^28 1001`, so jumping `ts` from `0` to `28` drops 28 ticks at once and leaves `8,534,027` survivors (`-2.38%`).

### Adaptive Carry-Branching (`SmartCarry`)

Because `d(a + k + 1, t + 1) = d(a + k - 1, t) ⊕ (d(a + k, t) ∨ d(a + k + 1, t))`, the unknown initial bit `c0 = d(a + k + 1, ts)` propagates cleanly across every tick `t ∈ [ts, 31]`:
- If `p1[ts] == 1`: `d(a + k + 1, ts + 1) = p2[ts] ⊕ 1` is **independent of `c0`**, so `ts` advances to `ts + 1` deterministically with **zero** branching and zero ticks lost.
- If `p1[ts] == 0` and budget `B > 0`: branch on **both** `c0 ∈ {0, 1}` at `t = ts` (preserving the full `[ts, 31]` time window!), recurse with `B - 1`, and require **both** branches to catch.

Soundness is **KERNEL CHECKED** in `Coexistence.lean` (`smartCarry_sound`, arbitrary `len`, `rem`, `budget`, `ts`).

### Full Sweep Over All `2^31` 32-Bit Histories Modulo Complement (`COMPUTED`)

Reproducing `R488`'s `bare_unresolved = 23,955,493` and `ranked_unresolved = 8,741,673` (`first = 0x04800000`) bit-for-bit ([carry_scan.txt](carry_scan.txt), [smart_carry.txt](smart_carry.txt)):

| Method & Window `W` (valid `e`) | Unresolved (of `2^31`) | Covered (`%` of `2^31`) | Eliminated from `8,741,673` | First Unresolved |
|---|---:|---:|---:|---|
| `R487` bare ordered visits | `23,955,493` | `98.884485%` | — | `0x00000000` |
| `R488` `ranked.cpp` (`R435` 150 pairs) | `8,741,673` | `99.592934%` | `0` (`0.00%`) | `0x04800000` |
| `SyncCarry` `W = 21` (`e ≥ 1`) | `8,626,442` | `99.598300%` | `115,231` (`1.32%`) | `0x04800000` |
| `SyncCarry` `W = 60` (`e ≥ 2`) | `8,534,027` | `99.602603%` | `207,646` (`2.38%`) | `0x04800000` |
| **`SmartCarry(B=8)` `W = 21` (`e ≥ 1`)** | **`4,742,501`** | **`99.779160%`** | **`3,999,172` (`45.75%`)** | `0x04829000` |
| **`SmartCarry(B=8)` `W = 23` (`e ≥ 2`)** | **`3,418,978`** | **`99.840791%`** | **`5,322,695` (`60.89%`)** | `0x04829000` |
| **`SmartCarry(B=8)` `W = 28` (`e ≥ 12`)** | **`2,390,883`** | **`99.888666%`** | **`6,350,790` (`72.65%`)** | `0x04829004` |
| **`SmartCarry(B=8)` `W = 39` (`e ≥ 2`)** | **`2,339,382`** | **`99.891064%`** | **`6,402,291` (`73.24%`)** | `0x04829004` |
| **`SmartCarry(B=8)` `W = 60` (`e ≥ 2`)** | **`2,339,382`** | **`99.891064%`** | **`6,402,291` (`73.24%`)** | `0x04829004` |

*(Gap guarantees for `W`: `b - a ≥ 21` for `e ≥ 1` and `b - a ≥ 23` for `e ≥ 2` are `KERNEL CHECKED` in kit `6379d23`; `b - a ≥ 28` for `e ≥ 12` is `KERNEL CHECKED` in `Rule30FirstLossBounds`; `b - a ≥ 61` for `e ≥ 2` is `COMPUTED` in `P215/K151` `lead2/README.md`, with `b - a ≥ 88` for `e ≥ 3`.)*

**Controls** (`audit_all.py` scalar replay = `EXACT MATCH` on all 5 × 4 × 150 pairs):
- `0x04800000` (`ranked.txt` first): **`0 / 150`** already at `W = 21` (in fact its complement `0xfb7fffff` catches across **all 64/64** `a + 3 .. a + 8` initial states at `W = 12, B = 4` without even invoking `PairedSpacing`; **KERNEL CHECKED** in `entrance_04800000_catches`).
- `0x07000000` and `0x07000002`: **`0 / 150`** by `W = 23` (`33` and `120` at `W = 21`).
- `0x2634a28c` (`P = 32` `0x1466ce5a` phase 18, `R489` record `70`): survives `150 / 81 / 49 / 45 / 45` at `W = 21, 23, 28, 39, 60`.
- `0x2d3dd2c2` (`R435` `c0` phase 13): survives `150 / 150 / 108 / 91 / 91`.

### Exact `P = 32` Gaps and `P = 64` Extensions (`COMPUTED`)

From [probe_p64.txt](probe_p64.txt) and [sa_p64.txt](sa_p64.txt) (exact 64-bit / 128-bit periodic evolution, independently replayed in scalar Python by [audit_all.py](audit_all.py)):
- All four `P = 32` extremal drivers (`0x1466ce5a` ph 18, `0x07638b08` ph 13, `0x006388f8` ph 4, `0x00000000` ph 0) have `next_white > 200,000` — orders of magnitude beyond their catches (`70, 16, 12, 3`).
- Extending `0x2634a28c` (`P = 32` `0x1466ce5a` ph 18) to an exact `P = 64` antiperiodic driver via simulated annealing yields `half = 0x2634a28c2f060097` (phases `63` and `127`): **dry on both dates through `a + 80`**, first hit at **`a + 81`** (`+11` beyond `P = 32`'s global maximum `70`), `next_white > 10,000`. Free `P = 64` SA reached `best_either = 75` (`0x38ad354fa4ff749b`, `next_white > 10,000`).
- Takeaway: local entrance prefixes alone (even with exact carry-branching) cannot shrink the survivor set to zero because genuine higher-`P` drivers push the first catch past `a + 80`.

---

## 2. Two-Sided Closing-Clock Census at `b` (`P = 2..32`, `COMPUTED`)

[two_sided_clock.cpp](two_sided_clock.cpp) ([two_sided_clock.txt](two_sided_clock.txt); clean `-Wall -Wextra`, ASan/UBSan verified at `P = 2..16`, all 39/39 `P = 32` clocks scalar-audited in [audit_all.py](audit_all.py)) enumerates every `2P`-periodic unequal-halves closing clock `q = d(b - 1)` passing west-of-`b` dryness on both `0` and `P`, and evolves it **east** of `b` for both `d(b + 1, 0) ∈ {0, 1}` (noting `d(b + 1)` is forced by `d(b + 1, t + 1) = d(b + 1, t) ⊕ q(t)`):

| `P` | West depth | Unequal pairs | `west_white` | `east_white` | `both_white` | East `> 5 / > 11 / > 21 / > 32 / > 60` | `max_west` | `max_east` | `max min(w, e)` |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|
| `2` | `4P = 8` | `1` | `0` | `0` | `0` | `1 / 0 / 0 / 0 / 0` | `13` | `6` | `6` |
| `4` | `4P = 16` | `6` | `0` | `0` | `0` | `5 / 0 / 0 / 0 / 0` | `28` | `10` | `10` |
| `8` | `4P = 32` | `23` | `0` | `0` | `0` | `19 / 1 / 0 / 0 / 0` | `49` | `14` | `14` |
| `16` | `4P = 64` | `15` | `0` | `0` | `0` | `13 / 0 / 0 / 0 / 0` | `72` | `10` | `10` |
| `32` | `4P = 128` | `39` | `0` | `0` | `0` | `29 / 3 / 0 / 0 / 0` | `139` | `14` | `14` |
| `16` | `2P = 32` | `468,996` | `8` | **`1`** | `0` | `339,372 / 48,514 / 1,806 / 50 / 0` | `72` | `47` | `39` |
| `32` | `3P = 96` | `1,348,815` | `0` | `0` | `0` | `963,748 / 113,194 / 4,741 / 120 / 0` | `139` | `48` | `48` |

Every single `4P`-west clock across `P = 2..32` (`84/84`) dies east of `b` by **`b + 14`**, and across all `1,348,815` `3P`-west `P = 32` clocks `0` close a white on either side (`max_east = 48`). The lone `east_white = 1` hit at `P = 16, 2P = 32` directly led to discovering the infinite `c - b = 8` family in Section 4 below!

---

## 3. Universal Divider Laws, Gap Spectrum, and the `c - b = 14` Single-Date Catch

### Past-Clock Divider Laws (`KERNEL CHECKED`, all `e ≥ 0`)

In any recurrent strip between consecutive whites `b` and `c` (`White d b`, `NextWhite d b c`, so `d(b + 2) ≡ 1` and `d(b + 1, t + 1) = d(b + 1, t) ⊕ q(t)` with `q(t) = d(b - 1, t)`):

1. `divider_zero_entrance_catches`: if `d(b + 1, s + 1) = false` and `q(s) = true`, then `Catch d b c (s + 1)` (`010` on `[b + 1, b + 3]`, needing only `b + 4 ≤ c`).
2. `divider_four_blacks_catches` / `second_interval_four_blacks`: if `q(s..s + 3) = 1111`, then `Catch d b c (s + 4)` unconditionally (`010` on `[b + 1, b + 3]` or `011110` on `[b, b + 5]`, needing only `b + 5 ≤ c`, which is automatic under `FirstLoss`).
3. `divider_1100_one_entrance_catches`: if `q(s..s + 3) = 1100` and `d(b + 1, s + 4) = true`, then `Catch d b c (s + 4)` (`010` on `[b + 3, b + 5]`).
4. `divider_eight_whites_catches`: if `q(s..s + 7) = 0^8` and `b + 9 ≤ c`, then `Catch d b c (s + 8)`.
5. `second_interval_antimatch_both_black` & `second_interval_antimatch_1100`: whenever `d(b + 1, s + 1) ≠ d(b + 1, s + P + 1)`, both `q(s) = q(s + P) = 1` (by `b + 3`) and both `q(s..s + 3) = q(s + P..s + P + 3) = 1100` (by `b + 5`) force `Catch d b c (s + 4) ∨ Catch d b c (s + P + 4)`.
6. `second_interval_doubling_gap_ge_23`: whenever `b` itself doubles the clock (`FirstLoss d b (e + 1)`, `e ≥ 1`), `b + 23 ≤ c`, so `divider_eight_whites_catches` applies automatically.
7. Sharpened `QuietClock`: `quiet_prev_source_eq` (`q(s - 1) = q(s + P - 1)` when `d(b + 1)` keeps `P`) and `quiet_arrival_bound` (`2h + (c - b) + 4 ≤ 6P`, or `≤ 2P` when `d(b + 1)` keeps `2P`).

### Second-Interval Gap Spectrum (`5 ≤ c - b ≤ 24`) & Crown Jewel `c - b = 14`

In [gap_spectrum.py](gap_spectrum.py) ([gap_spectrum.txt](gap_spectrum.txt)), `d(b + 2) ≡ 1` and `d(b) ≡ 0` form an exact de Bruijn shift on `y = d(c - 1)` of window width `w = ⌊(c - b - 3) / 2⌋ + 1`:
- **`second_interval_not_period_P` (`KERNEL CHECKED`):** `d(c - 1)` never has period `P = 2^e` (`b` would keep period `P`, contradicting `FirstLoss d a e`).
- **`second_interval_gap_not_5_of_pos` (`KERNEL CHECKED`):** `c - b = 5` is impossible for all `e ≥ 1` (unique 2-cycle).
- **`second_interval_gap_not_6_10_18_22` (`KERNEL CHECKED`):** `c - b ∈ {6, 10, 18, 22}` have **zero cycles** (acyclic de Bruijn graph) → impossible for **every** `e ≥ 0`.
- **Remaining widths `≤ 24` (`COMPUTED` in [gap_spectrum.txt](gap_spectrum.txt)):**
  - `c - b ∈ {9, 11, 12, 15, 17, 19, 20, 23, 24}`: no dyadic `NextWhite` SCC at all.
  - `c - b = 7`: unique 4-cycle → impossible for `e ≥ 2`.
  - `c - b = 13`: unique 8-cycle → impossible for `e ≥ 3`.
  - `c - b = 21`: four disjoint simple cycles of lengths `4, 4, 8, 10` → impossible for `e ≥ 3`.
- **Crown jewel — `second_interval_gap_14_single_catch` (`KERNEL CHECKED`, all `e ≥ 0`):**
  At **`c - b = 14`**, the recurrent SCC has only 8 edges and only 2 dry 9-bit walks, and **every** dry row on `[b, b + 14]` forces `q(s) = false` and `q(s + 1) = true`. By backwards Rule 30 across `b`, that forces `d(b - 4, s) = 0, d(b - 3, s) = 1, d(b - 2, s) = 0` — an immediate `010` reset inside `[a, b]`! Hence for **every** `e ≥ 0` and **every** single tick `s` (without even needing the paired tick `s + P`!):
  `Catch d a b s ∨ Catch d b c s`.
- Therefore, for **`e ≥ 3`**, among all second-interval widths `5 ≤ c - b ≤ 24`, only **`c - b ∈ {8, 16}`** remain unobstructed!

---

## 4. Infinite All-`k` Closed-`[b, c]` Obstruction (`c - b = 8`, `P = 16^k`, `KERNEL CHECKED`)

At `c - b = 8`, the SCC on `y = d(c - 1)` has 3 nodes and 4 edges (`{1, 2, 4, 5}` in 3-bit windows), with `backCol y 6 ≡ 1` and `backCol y 8 ≡ 0`. Define `g8Cycle k` of period `2P` (`P = 16^k`, `k ≥ 1`):
- First half (`0 ≤ r < P`): `y(0) = 1`, and for `1 ≤ r < P`, `y(r) = 1` iff `(r - 1) mod 5 ∈ {2, 4}` (since `16^k ≡ 1 (mod 5)`, this splices cleanly at `r = P`).
- Second half (`P ≤ r < 2P`, `u = r - P`): `y(P) = 0, y(P + 1) = 0, y(P + 2) = 1`, alternating `decide (u % 2 = 0)` for `3 ≤ u < P - 1`, and `y(2P - 1) = 0`.

Then `closed_second_interval_obstruction` (**KERNEL CHECKED** for all `k ≥ 1`) proves simultaneously:
1. `y = g8Cycle k` has period `2P`, closes a genuine width-8 `NextWhite` second interval (`backCol y 8 ≡ false`, `backCol y 6 ≡ true`, every intermediate column `1..7` turns black).
2. Its closing clock `q = g8Clock k` has period `2P`, unequal halves (`q 0 ≠ q P`), and opposite `d(b + 1)` entrance bits (`backCol y 7 0 ≠ backCol y 7 P`):
   - First half `q(0..P - 1)` matches the period-5 word `(10010)^*`, whose backwards row `row qInf` has exact spatial period 8 (`0 111111 0 0 ...` — zero resets for all `j`!), so `Dry (row q) (2 * P)` holds (exact first hit `hit0 = 2P + 5`, audited through `P = 4096` in [audit_all.py](audit_all.py)).
   - Second half `q(P..2P - 3)` is identically `0` (`Flat`), so `Dry (row (offset q P)) (2 * P - 4)` holds (exact first hit `hitP > 2P + 5`).
3. Both dates `0` and `P` are dry across the **entire closed second interval `[b, b + 8]`** (`Live y 4 ∧ Live (offset y P) 4`).

**What this proves about Wall W3:** Unlike `R489`'s `glue.py` (which left `c` open and only stayed dry `< P` west of `b`), `g8Cycle k` closes `[b, c]` completely AND wraps all the way past `2P - 4` wheels west of `b` on both dates for arbitrarily large dyadic `P = 16^k`. Therefore, any proof of `DLMinusOne` MUST use **global closure of `a` west of `b`** (not just `[a, a + W]` entrance prefixes or `[b - 2P, c]` divider geometry).

---

## 5. Lean 4.35 Verification Summary (`KERNEL CHECKED`)

[Coexistence.lean](Coexistence.lean) (1,832 lines, pure core Lean 4.35, max line length 100, zero `sorry`/`native_decide`, zero Mathlib) compiles against kit `6379d23068ef448474afa075fd9c3c71b2ab02c8` + `../divider/QuietClock.lean` chain via [verify.sh](verify.sh) ([VERIFY.txt](VERIFY.txt)):
- `lean -DwarningAsError=true -o Coexistence.olean Coexistence.lean`: **`7.59 s`** (exit `0`, 0 warnings).
- `leanchecker Coexistence`: **`6.35 s`** (exit `0`).
- `Check.lean --claim partial` on all **17/17** public theorems: **`verdict: pass`**, `replay: {'constants': 664, 'ok': True}`, **`newAxioms: []`** (standard axioms only); missing-headline negative control: **`fail`**.

Public theorems (namespace `Ruliology.CellularAutomata.Rule30Coexistence`):
1. `divider_zero_entrance_catches`
2. `divider_four_blacks_catches`
3. `divider_1100_one_entrance_catches`
4. `divider_eight_whites_catches`
5. `second_interval_four_blacks`
6. `second_interval_antimatch_both_black`
7. `second_interval_antimatch_1100`
8. `second_interval_doubling_gap_ge_23`
9. `quiet_prev_source_eq`
10. `quiet_arrival_bound`
11. `second_interval_not_period_P`
12. `second_interval_gap_not_5_of_pos`
13. `second_interval_gap_not_6_10_18_22`
14. `second_interval_gap_14_single_catch`
15. `smartCarry_sound`
16. `entrance_04800000_catches`
17. `closed_second_interval_obstruction`

---

## 6. Honest Grading of `E21` Predictions

| Prediction (`E21`) | Forecast | Observed Result | Grade |
|---|---|---|---|
| **P1 (80%)** | Carry-branching at `W = 21` eliminates `> 50%` of `8,741,673` (incl. `0x04800000`); `0x1466ce5a` & `c0` survive to `a + 32`. | At `W = 21`, `SmartCarry(B=8)` eliminated **`45.75%`** (`4,742,501` left; missed `> 50%` narrowly at `W = 21`, then exceeded it at `W = 23` `60.89%` and `W = 28..60` `72.65–73.24%`). `0x04800000` died by `W = 12` (kernel-checked); both controls survived to `W = 60`. | **MISS** on `W = 21 > 50%` (near miss; passed at `W ≥ 23`) |
| **P2 (85%)** | `0/39` `P = 32` `4P`-west clocks survive east past `b + 21`. | **`0/39`** survive past **`b + 14`** (`0/84` across `P = 2, 4, 8, 16, 32`). | **HIT** |
| **P3 (75%)** | `P = 64` extensions pass `a + 100` dry while still catching before `b`. | SA reached **`a + 81`** (`0x2634a28c2f060097`, `+11` past `P = 32`'s `70`, `next_white > 10,000`; free SA `75`). | **MISS** on `> 100` (still confirms `P = 64` exceeds `P = 32`'s `70` and stays far short of `b`) |

---

## 7. Reproduction & Checksums

Run from `research/phase2/firstloss/coexistence/`:
```bash
# 1. Lean 4.35 full clean verification (fresh kit 6379d23 archive, leanchecker, Check.lean)
./verify.sh | tee VERIFY.txt

# 2. Entrance scans (carry_scan: ~11 s on 8 cores; smart_carry: ~108 s on 8 cores)
c++ -O3 -std=c++20 -Wall -Wextra -pthread carry_scan.cpp -o /tmp/carry_scan && /tmp/carry_scan | tee carry_scan.txt
c++ -O3 -std=c++20 -Wall -Wextra -pthread smart_carry.cpp -o /tmp/smart_carry && /tmp/smart_carry | tee smart_carry.txt

# 3. Two-sided closing-clock census (P = 2..32)
c++ -O3 -std=c++20 -Wall -Wextra -pthread two_sided_clock.cpp -o /tmp/two_sided_clock && /tmp/two_sided_clock | tee two_sided_clock.txt

# 4. P = 32 exact gaps and P = 64 extensions (hill climb + simulated annealing)
c++ -O3 -std=c++20 -Wall -Wextra -pthread probe_p64.cpp -o /tmp/probe_p64 && /tmp/probe_p64 | tee probe_p64.txt
c++ -O3 -std=c++20 -Wall -Wextra -pthread sa_p64.cpp -o /tmp/sa_p64 && /tmp/sa_p64 | tee sa_p64.txt

# 5. Second-interval gap spectrum (g2 = 5..24) & independent scalar Python audit
python3 gap_spectrum.py | tee gap_spectrum.txt
python3 audit_all.py
```

### Artifact SHA-256 Digests

| File | SHA-256 |
|---|---|
| `Coexistence.lean` | `7f11a1bf72ae1bab374154584bc2df225c6536a70a2bc4bfd38e3cc082ab9ae2` |
| `verify.sh` | `1b9f5b389b3c67355f00c752ea05609d449de4a6ba7ee3fff855d876dfe8d52e` |
| `VERIFY.txt` | `175bb91fa9436e64ff514416836abc7936ca821274fc4098a5b6e079389bd635` |
| `carry_scan.cpp` | `2b2907c61e985b4bc23792060693b1a31c072ce944a5ef871cc6580fcc5f4fc5` |
| `carry_scan.txt` | `de3be06e252eb9538106b9626c706f2ea1c7cc3aaab0df5af87f28772d658a53` |
| `smart_carry.cpp` | `db440b30795b0351f9296ddf6ec579c3b3eef1959897d1ab7793b8b3da682322` |
| `smart_carry.txt` | `f18218925f50bb54523491ca93c473fc01858341311fd6fc6c75e921ebc8db84` |
| `two_sided_clock.cpp` | `1261873977e4502cd6ca630d9a724757c26c82466db7217f082c96693ece6e4a` |
| `two_sided_clock.txt` | `a81e98ead96f7873a4c346e161ec327f0520d935a544571c8c68a9049ea5ebdf` |
| `probe_p64.cpp` | `9d7ad02f05fe801b6402b2beade26b9725a2cd1d04a6d68c968d2a83055268f4` |
| `probe_p64.txt` | `74566ce6f2aaf3b681ffdfc543d2a6c420ec5d10c1c05d7bac890f5fdb2f6458` |
| `sa_p64.cpp` | `084e15815358fe15d61e2709fa61ecf47877a59abce7e15b1469eb8e81533b20` |
| `sa_p64.txt` | `584648fcbc94e6332f361a055d24aed8979c0a06f36b8afeae6cb0743e7ffdf9` |
| `gap_spectrum.py` | `6781ec0f64cd92b5c1d18feba94ba0250119d3e35f31fd4419360a1b882fbd34` |
| `gap_spectrum.txt` | `ef1781d6e3a94f03de3a3b0a0e114a2b51c17a40c3eed176b9aca4fdab4ed65d` |
| `audit_all.py` | `13989ecf0226cc7abbe69003ba0500a6e98b09e7bfb5ef5ff3ce91b739792b4b` |
