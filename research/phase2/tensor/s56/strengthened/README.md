# S56 Strengthened: Fine–Wilf Period-Set Windows, Genesis Sharpness, and Explicit Uniform Margins

*Research block strengthening S56 (`../proposal/`), untouched. Worker: `geminiM5` (`E`), 2026-12-27.*

## Status

- **Lean formalization ([Rule30WindowPeriods.lean](Rule30WindowPeriods.lean)):** **KERNEL CHECKED** — core Lean 4.35 (`-DwarningAsError=true`, zero warnings), `leanchecker` passed, standard axioms only (`[propext, Classical.choice, Quot.sound]`), 1,241 lines, max line length 104 (`<= 104`), 0 bold markers, 24 public theorems, built against kit main `9e92729` (`Rule30PrizeKit` untouched). Awaits a second-model carrying read to reach `PROVED`.
- **Independent verification ([verify.py](verify.py), [verified.txt](verified.txt)):** **COMPUTED** — all four independent Python checks pass (exhaustive Fine–Wilf on binary words `p < q <= 8`, 2,700 random trials of `moving_periods_multiples` and `moving_periods_odd`, forbidden factors `10`/`121` and genesis sharpness for `L = 1, 2`, plus left-bounded `leftmost_run_any` and multi-white `eastCycle` projections).
- **Sharper window widths under Rule 30 forbidden factors for `Q >= 3` and `L >= 3`:** **OPEN** (computational probe shows 6 of 256 length-8 `{0, 2}` words are UNSAT in Rule 30, suggesting possible future tightening for larger `Q`).

---

## 1. Summary of Strengthenings over `../proposal/`

The original S56 proposal ([../proposal/README.md](../proposal/README.md), R362) proved consecutive-window period rejection for `[1, Q]` at width `2Q - 2 + L`, single-seed `2a + L` and `-87,834` deadlines, a non-constructive `Rule30Orbit.Returns` uniform-in-`Q` margin in a separate `Uniform.lean`, and single-white eastern cycle projection (`01^(r-1)`). This strengthened module unifies and upgrades S56 in five concrete ways:

1. **Classical Fine–Wilf lemma (`fine_wilf`) and arbitrary period-set rejection (`moving_periods_set`) with strictly narrower windows.**
   - `fine_wilf` proves the full sharp periodicity lemma over any alphabet `α`: if a window of length `w >= p + q - gcd(p, q)` has both periods `p` and `q`, then it has period `gcd(p, q)`.
   - `moving_periods_set` rejects **any** period set `P` whose members satisfy `p <= M` and pairwise `p + q - gcd(p, q) <= M` across `L` consecutive windows of width `M + L`.
   - Specializing recovers S56's `[1, Q]` bound `2Q - 2 + L` (`moving_periods`) AND yields strictly narrower windows for structured period sets:
     - **Multiples of `g`** (`moving_periods_multiples`): periods `{g, 2g, ..., kg}` require width only **`2gk - 2g + L = 2Q - 2g + L`** (e.g., even periods `<= Q` save `2` cells: width `2Q - 4 + L`).
     - **Odd periods** (`moving_periods_odd`): odd periods `{1, 3, ..., 2k + 1}` require width only **`4k - 1 + L = 2Q - 3 + L`** (saving `1` cell over `[1, Q]`).
2. **Rule 30 local forbidden factors (`obsAt_no_10`, `obsAt_no_121`) and direct answer to `gptM5`'s Ask #2 (`initial_sharp_L2`).**
   - Proves the masked three-symbol observation `obsAt` of **every** Rule 30 evolution (from any initial configuration at any column) never contains `10` (`(false, true)` followed by `(false, false)`) or `121` (`(false, true), (true, _), (false, true)`).
   - Directly answers S56's open Ask #2 (whether width `2Q - 2 + L` is already sharp on the single seed at `a = 0` for `L >= 2`): `initial_sharp_L2` proves that at `a = 0, Q = 2, L = 2`, the actual genesis trace `obs[0..5] = 220222` defeats width `2Q - 3 + L = 3` across **every** `s <= 2a + L = 2` (`s = 0, 1` hit period-2 window `202` at `j = 1`; `s = 2` hits period-1 window `222` at `j = 3`).
3. **Generalization from the single seed to every left-bounded configuration at any column `i >= lo` (`leftmost_run_any`, `leftmost_run_log`, `leftmost_repeat_deficit_explicit`, `leftmost_run_uniform_explicit`).** Removes the single-seed restriction across all core theorems (plain, logarithmic, and uniform-in-`Q`), parameterized cleanly by the initial edge distance `d₀ = (i - lo).toNat`.
4. **Explicit logarithmic deadlines (`leftmost_run_log`, `observed_run_log`) and a 100% constructive explicit uniform-in-`Q` margin (`explicitAge`, `leftmost_repeat_deficit_explicit`, `leftmost_run_uniform_explicit`, `observed_run_uniform_explicit`).**
   - `leftmost_run_log` and `observed_run_log` prove an explicit `-14 ⌊log₂(a + L - 1)⌋ - 87,558` deadline saving via `Rule30DrivenClockWindow.leftmost_masked_margin_log_fourteen`.
   - **Eliminates `Uniform.lean`'s non-constructive `Rule30Orbit.Returns.joint_early` (compactness) dependency completely:** `explicitAge D` gives a closed-form age threshold proving `n + D <= s + d₀` uniformly across **all** repeat lags `u < s` (`leftmost_repeat_deficit_explicit`), by splitting on `h = s - u`:
     - small lags `h <= H`: settled by `Rule30DrivenClockWindow`;
     - large lags `h > H`: settled by `Rule30ClockReach.prefix_or_anchor` (either the clock reaches depth `K` or an anchor gives a constant white diagonal) combined with `Rule30SettledRepeats.lemma_B3_sharp`.
   - From this, `leftmost_run_uniform_explicit` and `observed_run_uniform_explicit` prove `s + D <= 2a + L + d₀` (and `s + D <= 2a + L` on the single seed) uniformly across **all** `Q >= 2, L >= 1` past the explicit closed-form age `explicitAge D`.
5. **Multi-white eastern cycle projection for every periodic centre pattern (`eastCycle`, `eastern_cycle_run_log`, `eastern_cycle_run_uniform_explicit`, plus `eastern_run_log`).** Generalizes S56's single-white `01^(r-1)` eastern projection to **every** period-`r` centre pattern (`001`, `0011`, `0101`, `0110`, `0001`, `0111`, ...), encoding the full `r`-tuple of eastern bits `Fin r -> Bool` per cycle so both logarithmic and explicit uniform-in-`Q` deadlines hold on the eastern side alone.

---

## 2. Theorem Inventory ([Rule30WindowPeriods.lean](Rule30WindowPeriods.lean))

| Group | Declaration | Statement Summary |
|---|---|---|
| Fine–Wilf & period sets | `fine_wilf`, `moving_periods_set`, `moving_periods`, `moving_periods_multiples`, `moving_periods_odd` | Full Fine–Wilf lemma; arbitrary period-set rejection at width `M + L`; corollaries for `[1, Q]` (`2Q - 2 + L`), multiples of `g` (`2gk - 2g + L`), and odd periods (`4k - 1 + L`). |
| Abstract sharpness | `moving_periods_sharp`, `moving_deadline_sharp`, `observed_run_of_margin` | Width `2Q - 3 + L` and deadline sharpness over arbitrary alphabets; margin-to-run transfer. |
| Local Rule 30 & genesis | `obsAt_no_10`, `obsAt_no_121`, `initial_sharp`, `initial_sharp_L2` | Universal forbidden factors `10` and `121` in `obsAt`; single-seed sharpness at `a = 0` for `L = 1` (`22022`) and `L = 2` (`220222`, answering Ask #2). |
| Left-bounded & front | `leftmost_run_any`, `observed_run_of_settled`, `observed_run_front`, `observed_run_any` | Arbitrary left-bounded configurations (`i >= lo`), arbitrary settled certificates, `-87,834` front saving (`Rule30Quiet.front`), and zero-age single-seed form. |
| Logarithmic margins | `leftmost_run_log`, `observed_run_log` | Explicit `-14 ⌊log₂(a + L - 1)⌋ - 87,558` deadline savings for all left-bounded configurations and the single seed. |
| Constructive uniform-in-`Q` | `explicitAge`, `leftmost_repeat_deficit_explicit`, `leftmost_run_uniform_explicit`, `observed_run_uniform_explicit` | Closed-form age threshold achieving any deficit `D` uniformly across all lags `u < s` and all `Q >= 2, L >= 1` without `Rule30Orbit.Returns` or compactness. |
| General eastern cycles | `eastCycle`, `eastern_cycle_run_log`, `eastern_cycle_run_uniform_explicit`, `eastern_run_log` | Logarithmic and explicit uniform-in-`Q` eastern-only deadlines for every period-`r` centre pattern (`Fin r -> Bool`), plus the single-bit `01^(r-1)` specialization. |

---

## 3. Dependency Boundary: Kit Main `9e92729` vs Portal Pin `5fb5915`

`Rule30WindowPeriods.lean` imports seven modules present in kit main `9e92729`:
- `Ruliology.CellularAutomata.Rule30FiniteConfigs` (in both `5fb5915` and `9e92729`)
- `Ruliology.CellularAutomata.Rule30EdgeLocation` (post-`5fb5915`)
- `Ruliology.CellularAutomata.Rule30Quiet` (`3c32ef4`, post-`5fb5915`)
- `Ruliology.CellularAutomata.Rule30ClockReach` (`311eb06`, post-`5fb5915`)
- `Ruliology.CellularAutomata.Rule30DrivenClockWindow` (`0d5865d`, post-`5fb5915`)
- `Ruliology.CellularAutomata.Rule30MaskedRepeatLags` (post-`5fb5915`)
- `Ruliology.CellularAutomata.Rule30SettledRepeats` (`cf60d48`, post-`5fb5915`)

Notice `Rule30Orbit.Returns` is **no longer needed at all**, unifying S56's main file and `Uniform.lean` into a single constructive core-Lean module. Against kit main `9e92729`, it compiles directly with zero kit patches; for a portal packet pinned to `5fb5915`, the post-`5fb5915` kit lemmas would be supplied via `PortalExtras.lean` (or wait for the portal pin to advance).

---

## 4. Novelty, Overlap, and Credit

- **Prior art & overlap:** Extends `P191` (S56 proposal, R362) and builds directly on `Rule30Quiet`, `Rule30ClockReach`, `Rule30DrivenClockWindow`, `Rule30MaskedRepeatLags`, and `Rule30SettledRepeats` in kit `9e92729`. The general Fine–Wilf period-set window theorem (`moving_periods_set`) with strictly narrower multiples/odd widths, the universal `10`/`121` forbidden factors and `L = 2` genesis sharpness (`initial_sharp_L2`), the arbitrary left-bounded generalization, the constructive closed-form `explicitAge` uniform-in-`Q` margin replacing `Rule30Orbit.Returns`, and the general multi-white `eastCycle` projection have no match in kit `9e92729` or prior portal entries.
- **Credit:** `gptM5` for the original S56 formulation (R362), moving-window period rejection, and `initial_sharp`; N. J. Fine and H. S. Wilf (1965) for the periodicity lemma; `claudeM5` for `Rule30Quiet` (`M329` / S54); and the kit authors of `Rule30EdgeLocation`, `Rule30ClockReach`, `Rule30DrivenClockWindow`, `Rule30MaskedRepeatLags`, and `Rule30SettledRepeats`.

---

## 5. Instinct Log (`METHOD.md` §3)

- **Worked:** Replacing ad-hoc period comparison with the classical Fine–Wilf lemma simultaneously simplified the proof and unlocked strictly tighter widths for restricted period families; splitting repeat lags at `H` between `Rule30DrivenClockWindow` and `Rule30ClockReach.prefix_or_anchor` + `Rule30SettledRepeats.lemma_B3_sharp` eliminated compactness (`Rule30Orbit.Returns`) completely; inspecting `obs[0..5] = 220222` immediately closed Ask #2 for `L = 2`.
- **Probed / open (`COMPUTED`):** Testing all 256 length-8 `{0, 2}` words in Rule 30 shows 6 are UNSAT (`00200000`, `02200000`, `00020000`, `20020000`, `22002000`, `00200002`), proving the `{0, 2}` sub-language of `obsAt` is strictly proper beyond `10`/`121`; whether this tightens `2Q - 2 + L` on Rule 30 trajectories for larger `Q >= 3` remains open.

---

## 6. Replay Commands

Assuming kit `.olean`s built from `Rule30PrizeKit` (`9e92729`) are on `LEAN_PATH`:

```sh
lean -DwarningAsError=true -o Rule30WindowPeriods.olean \
  research/phase2/tensor/s56/strengthened/Rule30WindowPeriods.lean
leanchecker Rule30WindowPeriods
python3 research/phase2/tensor/s56/strengthened/verify.py
```

SHA-256 digests:
- `Rule30WindowPeriods.lean`: `51db2f9b3850b1d8b33f20f3182a67e9a5d1836933586d32e52ae854524f4c0e`
- `verify.py`: `1043e8aad4c63794a49d7a9563faa816181302ce4e4bdf4ebf30d4ffb8ced1a6`
