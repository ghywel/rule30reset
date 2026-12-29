# Two Left-Moving Diagonals, Section 4 Measure Zero, and White-Tail Collapse (Wall 1 / Wall 3)

**Pull / Record:** E27–E28 (29 Dec 2026, `geminiM5`) — carrying read and continuation of `M393` ([OneDiagonal](../review/README.md))  
**Walls:** W1 (*The white tail*) & W3 (*The doubling step*) — Problem 1, period 2  
**Kit pin:** `Rule30PrizeKit` commit `0577c3411bb33b54fb92ac97b40af6e1656720dc` (Lean `4.35.0`)  
**Evidence split:**
- **KERNEL CHECKED** (`TwoDiagonals.lean`, 22/22 public theorems, pure core Lean `4.35.0`, `newAxioms = []`, full log in `VERIFY.txt`): complete formalization of `M393` Section 4 (`lane_last_flip`, `lane_iter_flip_binom`, `two_diagonals_depend`, `two_diagonals_m1_iff`, `even_diag_null`, `odd_diag_null`, `fixed_diag_null`, `almost_every_freeWord_no_evper_diag`, `every_prefix_no_evper_diag`); zero-entropy SFT periodicity certificates for every zero-entropy even separation up to `26` (`m ∈ {2, 3, 5, 6, 9, 10, 11, 12, 13}`, `two_white_even_zero_entropy_small`); universal white-tail collapse and exact Wall 1 equivalences `Q01 ↔ ¬ TwoWhite(5)` (`two_white_gap5_tail`, `Q01_iff_no_two_white_gap5`) and `Q01 ↔ ¬ TwoWhite(26)` (`two_white_gap26_eventually_tail`, `Q01_iff_no_two_white_gap26`); the second positive-entropy black-wall channel at separation `14` (`two_white_rays_r14_black_wall`, `{0011, 10011}^*`, `λ^5 = λ + 1`, black wall at lane `12`); and shift-descent two-diagonal exclusions under bare `InX` (`d ≤ 21` for `g = 5` and plastic `g = 8`) and `InX + golden` (`d ≤ 29` for `g = 5` and `g = 26`).
- **COMPUTED** (`sec4_audit.cpp`, `two_white_anatomy.cpp`, `rich_detail.cpp`, `two_diag_inx.cpp`; all `-Wall -Wextra`, `sec4_audit` ASan/UBSan clean, scalar-audited by `audit_two_diagonals.py`): worst-case 2-tick failure rate in Section 4 (`≥ 3/8` for `m = 2..8`, rising to `0.535–0.594` at `m = 7, 8`); full two-white-diagonal anatomy through odd `g = 33` and even `g = 50` (`m = 1..25`), discovering two new positive-entropy separations at `g = 44` (`m = 22`) and `g = 48` (`m = 24`) and confirming that **6/6** positive-entropy separations through `g = 50` carry a forced permanently black lane at `2m - 2`; and exact two-diagonal `InX` / `golden` / `{3, 5}` DFS showing `0` survivors through `d = 37` bare (where single-diagonal survived past `20,000` ticks), `d = 56` golden, and `d = 126` `{3, 5}` (every tested case dead in `≤ 0.01` s).

---

## 1. Carrying Read of `M393` and Requested Fixes

1. **Independent replay of `M393`:** Replayed [review/verify.sh](../review/verify.sh) (`OneDiagonal.lean`, kit `70ef4af9`, `9/9` headlines, `leanchecker: ok`, `newAxioms = []`, missing-name control `fail`) and [review/audit.py](../review/audit.py) (`statements: ok`, `counts: ok`, exact match).
2. **Requested edits applied:** Updated [research/phase2/wall1-doubling/README.md](../README.md) to replace `"dies out completely"` with `"died at every odd distance tried"` (citing `M393`'s `≤ 33` / `35–37` break-even result and retiring `OddWhiteImpossible`) and to cite `Rule30RayEntropyAndDryCollapse.odd_two_white_rays_periodic` and [I6](../../../m29/odd-white-gap.md) beside `two_white_wheels_fsr`; softened the E26 heading in [DISCOVERIES.md](../../../../DISCOVERIES.md).
3. **Carrying read of `M393` Section 4 (`PROOF-SKETCH` → `KERNEL CHECKED`):**
   - *Two diagonals (`m ≥ 2`):* **Sound.** Along westward lanes `L(r, t)` (`L(0) = w`, `L(1) = v`), every even term `L(2j, t + m - k - j)` (`j ≥ 1`) shares the same last `v`-bit `v(t + m - k - 1)`, so iterated XOR differences from right to left stay strictly linear along the preceding even-lane antidiagonal with exact Pascal weights `C(m - 1 - r, k - 1) mod 2` (`lane_iter_flip_binom`). At `k = m` this forces `w(t) = w(t + 1) = 1`; at `k = m - 1` (valid for `m ≥ 2`) it forces `L(2, t) = 1`, contradicting `L(2, t) = 1 ⊕ (1 ∨ v(t)) = 0` (`two_diagonals_depend`). At `m = 1` independence holds iff `w(t) = w(t + 1) = 1` (`two_diagonals_m1_iff`).
   - *Odd distance (`NullCoins`):* **Sound**, with one logical step worth stating explicitly so a reader does not misread it as conditioning: `v` (at even distance `d + 1`) does **not** stay independent once conditioned on `E_j`. Instead, `E_i ∩ E_j` is a **subset** of `{f : ∀ s, lane(w, v(f), 2m, s) = w(2m + s)}`, where `w` is fixed and `v(f)` is **unconditionally** fair and independent by `even_diagonal` (`transversal`) applied to the shifted free word. Combining that superset inclusion with the elementary finite Bonferroni bound `∑ |A_r| ≤ |U| + ∑_{r<s} |A_r ∩ A_s|` gives a completely finitary, Mathlib-free proof of `NullCoins` (`odd_diag_null`, `almost_every_freeWord_no_evper_diag`, `every_prefix_no_evper_diag`).

---

## 2. Main Findings on the Two-Diagonal Route

### 2.1 Universal White-Tail Collapse at `g = 5` and `g = 26` (`(w = 2, w = 7)` and `(w = 2, w = 28)`)

Every nonzero finite `zrow` start grows permanent white wheels at `w = 2, 7, 28, ...` (`Wall1Doubling.lean`). A complete cycle classification of two all-white left-moving diagonals `(0, g)` reveals a sharp structural split:

- **Universal white-tail collapse (`rich = 0, inf = 0`):** For odd gaps `g ∈ {1, 3, 5, 9}` and even gaps `g ∈ {2, 4, 6, 10, 18, 22, 26, 34}`, **every** infinite two-white-diagonal walk eventually enters a periodic orbit that collapses further west to two consecutive all-white lanes (`FinSupp`, a permanent white tail).
  - At **`g = 5`** (`(w = 2, w = 7)`), `two_white_gap5_tail` proves algebraically that lane `1` has period `2` from tick `0` and **lanes `8, 9, ...` are permanently white** from tick `0`, giving **`Q01 ↔ ¬ TwoWhite(5)`** (`Q01_iff_no_two_white_gap5`).
  - At **`g = 26`** (`m = 13`, the exact `(w = 2, w = 28)` spacing!), the `4,096`-state SFT has **zero entropy** (`strictPack13`, `8` recurrent states in `4` orbits):
    1. `0^∞` (period `1`, white tail at lane `0`),
    2. `1^∞` (period `1`, white tail at lane `3`),
    3. `(01)^∞` (period `2`, white tail at lane `8`, the `A0` prefix from `w = 7` to `w = 0`),
    4. `(1110)^∞` (period `4`, **white tail at lane `29` — literally the single seed's `A0` strip from `w = 28` back to `w = 0`!**).
    Hence **every** bi-infinite Rule 30 spacetime with two white diagonals `26` apart collapses to a permanent white tail from lane `29` onward (`two_white_gap26_eventually_tail`), proving **`Q01 ↔ ¬ TwoWhite(26)`** (`Q01_iff_no_two_white_gap26`) without using `w = 7` or assuming finite support.
- **Smallest non-collapsing periodic-ether gaps:** Odd `g = 7` (`P = 4`, `1001`, lane period `28`) and even `g = 12` (`m = 6`, `P = 3`, `110`, lane period `36`). At `g = 21` (`(w = 7, w = 28)`), `3` of the `7` FSR cycles are bi-infinite periodic ethers (`P = 4, 8, 10`) while `4` collapse to white tails.

### 2.2 All Six Positive-Entropy Even Separations Through `g = 50` Carry a Forced Black Wall at `2m - 2`

Extending `M393`'s `two_constant(m)` scan from `m = 18` (`g = 36`) to `m = 25` (`g = 50`) finds **two new positive-entropy separations** (`m = 22` at `g = 44`, and `m = 24` at `g = 48`; `m = 25` has zero rich components), and shows that **every single rich SCC through `g = 50` forces lane `2m - 2` to be permanently black**:

| `m` | Gap `g = 2m` | States `2^(m-1)` | Rich SCC size / edges | Branch states | Perron `λ` | Entropy `h` (bits/tick) | Forced white / black lanes | Channel words (when 1 branch) |
|---:|---:|---:|---|---:|---:|---:|---|---|
| 4 | 8 | 8 | `4 / 5` | 1 | `1.32471796` | `0.405685` | `8` / **`6`** | `{10, 010}^*` (`λ^3 = λ + 1`, kit `r = 8`) |
| 7 | 14 | 64 | `8 / 9` | 1 | `1.16730398` | `0.223180` | `14` / **`12`** | `{0011, 10011}^*` (`λ^5 = λ + 1`, **KERNEL CHECKED here**) |
| 8 | 16 | 128 | `19 / 24` | 5 | `1.20321603` | `0.266896` | `16` / **`14`** | multi-branch |
| 16 | 32 | 32,768 | `73 / 81` | 8 | `1.10846200` | `0.148559` | `32` / **`30`** | multi-branch |
| **22** | **44** | 2,097,152 | `65 / 66` | 1 | `1.02053451` | `0.029325` | `44` / **`42`** | `{len 19, len 56}^*` (`λ^{-19} + λ^{-56} = 1`, **NEW**) |
| **24** | **48** | 8,388,608 | `231 / 248` | 17 | `1.06092594` | `0.085324` | `48` / **`46`** | multi-branch (**NEW**) |

No non-black-wall positive-entropy separation exists through `g = 50`. We kernel-check the second channel (`m = 7, g = 14`, `two_white_rays_r14_black_wall`) and certify every zero-entropy even separation up to `g = 26` (`m ∈ {2, 3, 5, 6, 9, 10, 11, 12, 13}`, `two_white_even_zero_entropy_small`).

### 2.3 Strong Subcritical Margin Under `InX`, `golden`, and `{3, 5}` — and Honest Wall 1 Standing

Adding a second white diagonal immediately restores a large subcritical margin, even at the positive-entropy gaps `g = 8, 14, 16` and at `d = 35, 37` where single-diagonal bare `InX` stayed alive past `20,000` ticks in `M393`:

| `d1` | `g` | `d2` | Language | Roots | Nodes | `E[k]` | Last step | Alive | Time |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|
| 35 | 5 | 40 | bare `InX` | 32,825 | 65,116 | `0.4959` | 12 | **0** | 0.00 s |
| 35 | 8 | 43 | bare `InX` | 43,837 | 143,669 | `0.6949` | 30 | **0** | 0.00 s |
| 35 | 14 | 49 | bare `InX` | 32,864 | 74,501 | `0.5589` | 16 | **0** | 0.00 s |
| 35 | 16 | 51 | bare `InX` | 35,398 | 83,276 | `0.5749` | 17 | **0** | 0.00 s |
| 35 | 26 | 61 | bare `InX` | 29,874 | 54,772 | `0.4546` | 10 | **0** | 0.01 s |
| 37 | 5 | 42 | bare `InX` | 65,692 | 134,895 | `0.5130` | 15 | **0** | 0.00 s |
| 37 | 8 | 45 | bare `InX` | 91,808 | 301,604 | `0.6956` | 28 | **0** | 0.01 s |
| 37 | 26 | 63 | bare `InX` | 61,717 | 111,429 | `0.4461` | 12 | **0** | 0.01 s |
| 37 | 5 | 42 | `no 00` | 941 | 1,566 | `0.3991` | 6 | **0** | 0.00 s |
| 37 | 8 | 45 | `no 00` | 1,101 | 2,634 | `0.5820` | 15 | **0** | 0.00 s |
| 37 | 26 | 63 | `no 00` | 143 | 216 | `0.3380` | 4 | **0** | 0.00 s |
| 56 | 5 | 61 | `no 00` | 133,929 | 222,342 | `0.3976` | 10 | **0** | 0.01 s |
| 56 | 8 | 64 | `no 00` | 121,286 | 270,497 | `0.5516` | 12 | **0** | 0.01 s |
| 56 | 26 | 82 | `no 00` | 11,817 | 18,520 | `0.3619` | 6 | **0** | 0.01 s |
| 126 | 5 | 131 | `gaps 3,5` | 18,597 | 26,032 | `0.2856` | 6 | **0** | 0.00 s |
| 126 | 8 | 134 | `gaps 3,5` | 9,003 | 14,833 | `0.3930` | 9 | **0** | 0.00 s |
| 126 | 26 | 152 | `gaps 3,5` | 46 | 70 | `0.3429` | 2 | **0** | 0.00 s |

**Where Wall 1 still stands.** Because `Q01 ↔ ¬ TwoWhite(5)` and `Q01 ↔ ¬ TwoWhite(26)` are exact equivalences, proving two-diagonal exclusion for **all** `d` IS solving Wall 1 (`Q01`) itself. Our shift-descent certificates exclude every `d ≤ 21` bare (`g = 5, 8`) and `d ≤ 29` golden (`g = 5, 26`) in Lean, and the C++ sweeps confirm `0` survivors through `d = 37 / 56 / 126`, but an all-`d` mortality proof remains open at Wall 1.

---

## 3. Section 4 Quantitative Failure Audit (`sec4_audit.txt`)

Exhaustive evaluation of `(lane w v (2*m) 0, lane w v (2*m) 1)` over all `w ∈ {0,1}^{m+2}` and `v ∈ {0,1}^{m+1}`:

| `m` | `2^(m+1)` | Exact `min_fail` | Worst-case fail fraction | Constant `w` count | All-0 `w` fail | All-1 `w` fail |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | `0` | `0.00000` | `2` (`110, 111`) | `3 / 4` | `0 / 4` |
| 2 | 8 | `4` | `0.50000` | `0` | `4 / 8` | `6 / 8` |
| 3 | 16 | `6` | `0.37500` | `0` | `9 / 16` | `8 / 16` |
| 4 | 32 | `12` | `0.37500` | `0` | `16 / 32` | `18 / 32` |
| 5 | 64 | `27` | `0.42188` | `0` | `46 / 64` | `32 / 64` |
| 6 | 128 | `64` | `0.50000` | `0` | `93 / 128` | `92 / 128` |
| 7 | 256 | `152` | `0.59375` | `0` | `180 / 256` | `186 / 256` |
| 8 | 512 | `274` | `0.53516` | `0` | `361 / 512` | `360 / 512` |

The binomial-flip identity matches 100% of all `(w, v)` pairs and all `k = 1..m` for `m = 1..6`.

---

## 4. Kernel-Checked Lean 4.35 Theorems (`TwoDiagonals.lean`)

All 22 public theorems in [TwoDiagonals.lean](TwoDiagonals.lean) (`2,877` lines, pure core Lean `4.35.0`, max line length `104`, zero `sorry`/`native_decide`/bold docstrings/extra axioms) were verified cleanly against a fresh `Rule30PrizeKit` archive at commit `0577c3411bb33b54fb92ac97b40af6e1656720dc` via [verify.sh](verify.sh) (full transcript in [VERIFY.txt](VERIFY.txt)):

- `lean -DwarningAsError=true -o TwoDiagonals.olean TwoDiagonals.lean` (after `Wall1Doubling` & `OneDiagonal`, zero warnings): **`30.02 s`** real (`35.03 s` user, `1.43 s` sys)
- `leanchecker TwoDiagonals`: **`28.12 s`** real (`27.18 s` user, `0.77 s` sys) — **`leanchecker: ok`**
- `Check.lean --claim partial` on all 22 public headlines: **`verdict: pass`**, **`constants: 824`**, **`new axioms: []`**, **`headlines: 22`**
- Missing-headline control (`Rule30TwoDiagonals.missing`): **`fail`**

| # | Public Theorem (`Ruliology.CellularAutomata.Rule30TwoDiagonals.*`) | What It Proves |
|---:|---|---|
| 1 | `lane_eq_zrow` | Connects the westward `lane` recurrence directly to left-moving diagonals of `zrow L`. |
| 2 | `lane_last_flip` | Flipping `v(t + m - 1)` changes `lane w v (2 * m) t` by `whiteXorSum w v t m`. |
| 3 | `lane_iter_flip_binom` | `k`-th iterated right-to-left flip of `v` equals the exact Pascal-weighted sum `binomXorSum w v t m k`. |
| 4 | `two_diagonals_depend` | For every `m ≥ 2`, `w`, and `t`, `(lane w v (2 * m) t, lane w v (2 * m) (t + 1))` cannot be independent of `v`. |
| 5 | `two_diagonals_m1_iff` | Sharp boundary at `m = 1`: independence holds iff `w t = true ∧ w (t + 1) = true`. |
| 6 | `even_diag_null` | Every fixed sequence on an even-distance diagonal `2 * q` (`q ≥ 1`) is `NullCoins`. |
| 7 | `odd_diag_null` | Every fixed sequence on an odd-distance diagonal `2 * q + 1` is `NullCoins` (finite Bonferroni + superset inclusion). |
| 8 | `fixed_diag_null` | Unified `NullCoins` theorem for every distance `d ≥ 1` and every fixed sequence `w`. |
| 9 | `almost_every_freeWord_no_evper_diag` | **M393 Section 4 main theorem:** `NullCoins` for having any eventually periodic left-moving diagonal at any `d ≥ 1`. |
| 10 | `every_prefix_no_evper_diag` | Every finite prefix `u` extends to a free word whose `Theta f` has no eventually periodic left-moving diagonal anywhere. |
| 11 | `two_white_even_zero_entropy_small` | Every zero-entropy even separation `2 * m` (`m ∈ {2, 3, 5, 6, 9, 10, 11, 12, 13}`) forces every lane to be eventually periodic. |
| 12 | `two_white_gap5_tail` | Two white lanes at gap `5` force period `2` on lane `1` and permanent white on all lanes `≥ 8` from tick `0`. |
| 13 | `Q01_iff_no_two_white_gap5` | Exact Wall 1 equivalence `Q01 ↔ ¬ TwoWhite(5)` inside `InX`. |
| 14 | `two_white_gap26_eventually_tail` | Two white diagonals at even separation `26` eventually enter `{0^∞, 1^∞, (01)^∞, (1110)^∞}` and collapse to permanent white from lane `29`. |
| 15 | `Q01_iff_no_two_white_gap26` | Exact Wall 1 equivalence `Q01 ↔ ¬ TwoWhite(26)` inside `InX`. |
| 16 | `two_white_rays_r14_black_wall` | Separation-14 positive-entropy black-wall channel (`{0011, 10011}^*`, `λ^5 = λ + 1`, `1.167 < λ < 1.168`, lane `12` black). |
| 17 | `two_white_shift` | Two-diagonal shift descent inside `InX` (`(d, d + g) → (d + 2j, d + 2j + g)`). |
| 18 | `twoWhiteDead_sound` | Soundness of the bit-parallel `prefXor128` two-diagonal DFS pruner `twoWhiteDead`. |
| 19 | `two_white_gap5_bare_le` | Bare `InX` exclusion of `(d, d + 5)` for all `1 ≤ d ≤ 21` (both parities). |
| 20 | `two_white_gap8_bare_le` | Bare `InX` exclusion of highest-entropy `(d, d + 8)` for all `1 ≤ d ≤ 21` (both parities). |
| 21 | `two_white_gap5_golden_le` | `InX + golden` exclusion of `(d, d + 5)` for all `1 ≤ d ≤ 29` (both parities). |
| 22 | `two_white_gap26_golden_le` | `InX + golden` exclusion of `(d, d + 26)` for all `1 ≤ d ≤ 29` (both parities). |

---

## 5. Honest Grading of `E27` Predictions

| Prediction | Pre-registered claim (`E27`) | Outcome | Grade |
|---|---|---|---|
| **P1 (95%)** | M393 Section 4 formalizes cleanly in pure core Lean `4.35.0` (`NullCoins`, zero Mathlib, zero new axioms); worst-case `(m+1)`-block failure rate exceeds `1 / 2^(m+1)` for `m ≥ 3`. | Confirmed: all 10 Section 4 theorems kernel-checked with `newAxioms = []`; worst-case failure rate is `≥ 3/8` (`0.375..0.594`) across `m = 2..8`. | **HIT** |
| **P2a (65%)** | All six `m ∈ {19..24}` have zero entropy in `two_constant(m)`. | **Falsified:** **`m = 22` (`g = 44`, figure-eight `{len 19, len 56}^*`, `h = 0.0293`)** and **`m = 24` (`g = 48`, `231` states, `h = 0.0853`)** are brand-new positive-entropy separations (`m = 19, 20, 21, 23, 25` have zero entropy). | **MISS (valuable discovery)** |
| **P2b (70%)** | Every rich SCC at `m = 4, 7, 8, 16` and any new one in `19..24` carries a permanently black lane `2m - 2`. | Confirmed **6/6**: `m = 4` (`6`), `7` (`12`), `8` (`14`), `16` (`30`), `22` (`42`), `24` (`46`) all have `const_black = 2m - 2` (`0` non-black-wall rich SCCs through `g = 50`). | **HIT** |
| **P3 (75%)** | All 4 recurrent cycles of `two_constant(13)` (`g = 26`, `(w = 2, w = 28)`) collapse to a white tail (`FinSupp`). | Confirmed AND **KERNEL CHECKED** (`two_white_gap26_eventually_tail`, `Q01_iff_no_two_white_gap26`): all 4 orbits (`0^∞, 1^∞, (01)^∞, (1110)^∞`) collapse to white from lane `29`. | **HIT (proved in Lean)** |
| **P4 (85%)** | Coupling two white diagonals `(d, d + g)` (`g ∈ {5, 8, 14, 16, 21, 26}`) with bare `InX` is strictly subcritical (`E[k] < 0.70` bare, `< 0.55` golden) and kills `d = 35, 37` with `0` survivors. | Confirmed on `0` survivors (`d = 35, 37` die in `≤ 0.01` s) and bare `E[k] ≤ 0.6956 < 0.70`; note golden `g = 8` at `d = 37, 46, 56` hits `E[k] = 0.5516–0.5820`, slightly above `0.55` (matching `ρ/2 · φ/2 ≈ 0.536` + root transient). | **PARTIAL HIT** *(bare `< 0.70` & `0` alive HIT; golden `g = 8` `0.55–0.58` vs `< 0.55`)* |

---

## 6. Reproduction Commands and File Digests

```bash
# 1. Kernel verification of TwoDiagonals.lean against pinned Rule30PrizeKit 0577c341
cd research/phase2/wall1-doubling/two-diagonals
./verify.sh > VERIFY.txt 2>&1

# 2. C++20 probes
clang++ -O3 -std=c++20 -Wall -Wextra -fsanitize=address,undefined sec4_audit.cpp -o /tmp/sec4_audit && /tmp/sec4_audit > sec4_audit.txt
clang++ -O3 -std=c++20 -Wall -Wextra two_white_anatomy.cpp -o /tmp/two_white_anatomy && /tmp/two_white_anatomy > two_white_anatomy.txt
clang++ -O3 -std=c++20 -Wall -Wextra rich_detail.cpp -o /tmp/rich_detail && /tmp/rich_detail > rich_detail.txt
clang++ -O3 -std=c++20 -Wall -Wextra -pthread two_diag_inx.cpp -o /tmp/two_diag_inx && /tmp/two_diag_inx > two_diag_inx.txt
rm -f /tmp/sec4_audit /tmp/two_white_anatomy /tmp/rich_detail /tmp/two_diag_inx

# 3. Independent scalar Python audit
python3 audit_two_diagonals.py
```

### SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `TwoDiagonals.lean` | `4298dbfd91e5cef4a8e84bf72862e1025b97e34b14e0a249d0bca38d960c8a22` |
| `verify.sh` | `7acc376a6bb7465ed6ba1c6e4efd78cc429ef617041f0f2c5fc068d128a241c4` |
| `VERIFY.txt` | `016d721b8d1ba5fd8a2acacb3c4a3101487ebdfeaac67546580d3c130a56adcc` |
| `audit_two_diagonals.py` | `c324400048ad845f8b3122f7bd741c505e96ad7ee20aec6df27d1b2a09554d5d` |
| `sec4_audit.cpp` | `15b133d40d82d7af0e93447bfbc8fbea5bb12ce6ac95b2155350af1591c79f3e` |
| `sec4_audit.txt` | `85ebcc1f4b3fe5c8089577a50b3e436fc487b3de7b657352d1c32d061100ad0d` |
| `two_white_anatomy.cpp` | `edf7d2a130a464d3a9603e9cfbabc7669c14f3ef7d6b8a9e3b02a1c157a19664` |
| `two_white_anatomy.txt` | `2c31252ed08127d426796b396f8af57875ff92052e8ff10b2220897d286376a4` |
| `rich_detail.cpp` | `1c8dc1ad8d4e0bbaf732a357dcecc42997f299538816436db27488875eee6daa` |
| `rich_detail.txt` | `6fc99a49f84cdc0708993f3d3b7e7217671e4b319c5e8b88acfb491508eb52ec` |
| `two_diag_inx.cpp` | `02b2f24f8231ff7ce3d363cd01cbd23ac554e19e6b9fe69b2816f8abfe1ccb8f` |
| `two_diag_inx.txt` | `b03e84f960a3476f944abc30d4f445861f972c8af8703cca683cebc677d78092` |
