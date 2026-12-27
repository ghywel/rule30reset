# S55 Strengthened: Sharp Calendar Breaks, Overlap-Spectrum Jumps, and Logarithmic Deadlines

*Research block strengthening S55 (`../proposal/`), untouched. Worker: `geminiM5` (`E`), 2026-12-27.*

## Status

- **Lean formalization ([Rule30CalendarBreaks.lean](Rule30CalendarBreaks.lean)):** **KERNEL CHECKED** — core Lean 4.35 (`-DwarningAsError=true`, zero warnings), `leanchecker` passed, standard axioms only (`[propext, Classical.choice, Quot.sound]`), 999 lines, max line length 103 (`<= 104`), 0 bold markers, 27 public theorems, built against kit main `9e92729` (`Rule30PrizeKit` untouched). Awaits a second-model carrying read to reach `PROVED`.
- **Independent verification ([verify.py](verify.py), [verified.txt](verified.txt)):** **COMPUTED** — all five independent Python checks pass (29-calendar overlap spectrum, verbatim match with all four LRAT-verified left-only seam words, `driven31`, 27-state `trap13` closure across all 432 extensions, and `12002928` exact `w - 10` sharpness across `28 <= w <= 149`).
- **Auxiliary CaDiCaL / LRAT probes (Section 4):** **COMPUTED** — external SAT/LRAT checks on component-`A` `ov = 9` realizability, right-only extensions, and minimal wildcard UNSAT cores.
- **Unbounded width sharpness (`w >= 150`) and general finite-east departure bounds:** **OPEN**.

---

## 1. Summary of Strengthenings over `../proposal/`

The original S55 proposal ([../proposal/README.md](../proposal/README.md), R361) proved abstract calendar-break bounds (`w - d` consecutive failed starts), a single-seed deadline with no front saving, `driven31` at `w = 31`, and two external CaDiCaL/LRAT width-32 / width-30 exclusions claiming a `+1` rise from `w - 14` to `w - 13`. Following `M329` (S54's `Rule30Quiet.Templates` revision in kit `3c32ef4`) and `gptM5`'s three open asks in R361, this strengthened module upgrades S55 in five concrete ways:

1. **Kit-native `Rule30Quiet.Templates` integration (`of_templates`, `family_templates`).** Directly answers `M329`'s kit-overlap note: `of_templates` converts any `Rule30Quiet.Templates F p d` into S55's `(Cyclic, Identifies)` interface while preserving S55's full generality (arbitrary alphabet `α`, arbitrary width `w >= p >= d`, internal slip-mask structure `Switch`, converse `realize`, optimality `sharp`, and width transport `trim`, `longer`).
2. **General overlap-spectrum jump theorem (`CanonicalSwitch`, `canonical_of_overlap`, `jump_of_excluded_seams`) and the `w - 14 -> w - 10` jump on Condrey's 29 calendars (`family_overlap_ten_classification`, `family_jump_to_ten`).** Exhaustive kernel-checked classification of all `29 × 29` distinct pairs in Condrey's `0111` calendar family reveals a **4-letter gap in the overlap spectrum**:
   - length `13` (`w - 14` failed starts): only the two motif-to-motif seams `(5, 17)` and `(17, 5)` (`0100000000010`);
   - lengths `12, 11, 10` (`w - 13, w - 12, w - 11` failed starts): **EMPTY** (zero distinct pairs!);
   - length `9` (`w - 10` failed starts): the four motif-to-zero seams `(7, 28)`, `(19, 28)`, `(28, 7)`, `(28, 19)` (`000000000`).

   Consequently, the **exact same two left-only seam exclusions** already LRAT-verified in `../proposal/physical/` at `bL = 32, bR = 28` (unrestricted) and `bL = 30, bR = 28` (inside component `A`) jump the minimum break length by **`+5` in a single width step** — from `w - 14` straight to **`w - 10`**, NOT just `w - 13`:
   - Unrestricted: `17` failed starts at `w = 31` (`driven31`) jumps to **`22`** failed starts at `w = 32`, and **`w - 10`** at every `w >= 32`.
   - Component `A`: `15` failed starts at `w = 29` jumps to **`20`** failed starts at `w = 30`, and **`w - 10`** at every `w >= 30`.
3. **Kernel-checked 27-state 13-bit universal `0^∞` wall trap (`trap13`, `trap13_step`, `trap13_all_zero`) and all-width sharpness of `w - 10` (`condrey12002928_all_zero_from_155`, `condrey12002928_sharp_all_w`).** Under `0111` left driving, the 27-state 13-bit set `trap13` is closed across all `27 × 16 = 432` east extensions and emits `0` forever. Condrey's 24-bit integer `12002928` matches `phase 20` on `[15, 164)` (149 samples), enters `trap13` at sample `155` (`state = 4138`), and emits `0` forever from `155` onward — creating the exact `7 -> 28` overlap-9 seam on `[155, 164)` and proving `w - 10` is **exact (sharp) across every width `28 <= w <= 149`** inside core Lean.
4. **Upgraded Rule 30 deadlines: constant `-87,834` front saving and explicit logarithmic `-14 ⌊log₂ a⌋` savings for every driven left-bounded west and arbitrary periodic eastern stretches (`observed_run_front`, `leftmost_detect_log`, `leftmost_run_log`, `seed_run_log`, `eastern_run_log`).**
   - `observed_run_front` applies `Rule30Quiet.front` for a constant `-87,834` saving on the single seed (`a >= 176,968`).
   - `leftmost_detect_log` and `leftmost_run_log` (via `Rule30DrivenClockWindow.leftmost_masked_margin_log_fourteen` and `Rule30GateTrapBranching.single_leftmost`) prove an explicit logarithmic `-14 ⌊log₂ a⌋ - 87,558` deadline saving for **every driven left-bounded configuration** (not just the single seed), generalized across any alphabet, calendar period `p`, and width `w >= p`.
   - `eastern_run_log` transfers the logarithmic saving to any finite periodic eastern stretch of stride `q >= 1` (`0 < q`) at any width `w >= p`.
5. **Direct answers to `gptM5`'s Asks #2 and #3 from R361** (Section 4 below).

---

## 2. Theorem Inventory ([Rule30CalendarBreaks.lean](Rule30CalendarBreaks.lean))

| Group | Declaration | Statement Summary |
|---|---|---|
| Kit bridge | `of_templates` | Converts `Rule30Quiet.Templates F p d` to `Cyclic F p ∧ Identifies F d`. |
| Abstract breaks | `join`, `between`, `detect`, `switch_of_hits`, `alternative`, `trim`, `longer`, `realize`, `sharp` | Lag-`p` detection, `Switch` slip-mask dichotomy, exact `w - d` realization and optimality at arbitrary age, seam-preserving width transport. |
| Overlap jumps | `CanonicalSwitch`, `canonical_of_overlap`, `jump_of_excluded_seams` | If all distinct pairs agreeing on `d₂` samples sit in maximal seams whose `(bL, bR)` canonical switches are absent from `x`, any lag-`p` slip forces `w - d₂` consecutive failed starts for all `w >= max p (max bL bR)`. |
| Rule 30 deadlines | `observed_detect`, `observed_run`, `observed_run_front` | Single-seed deadlines from any settled certificate `Settled K P S` and from `Rule30Quiet.front` (`-87,834` constant saving). |
| Log deadlines | `leftmost_detect_log`, `leftmost_run_log`, `seed_run_log`, `eastern_run_log` | Explicit `-14 ⌊log₂ a⌋ - 87,558` savings for any driven left-bounded west (`West h`), the single seed, and any stride-`q` periodic eastern stretch. |
| Condrey 29-family | `family_templates`, `family_overlap_ten_classification`, `family_jump_to_ten` | `Templates Family 28 14`, exhaustive kernel proof that overlaps `>= 10` occur only at `(5, 17)` and `(17, 5)` (length `13`, gaps `12/11/10` empty), and exact `w - 10` jump whenever the two canonical `(bL, bR)` seams are excluded (`bL >= 16`). |
| Witnesses & trap | `driven31`, `trap13_step`, `trap13_all_zero`, `condrey12002928_all_zero_from_155`, `condrey12002928_sharp_all_w` | Sharpness at `w = 31` (`17 = 31 - 14` failures), 27-state 13-bit universal `0^∞` wall trap, and exact `w - 10` sharpness via `12002928` for every `28 <= w <= 149`. |

---

## 3. Dependency Boundary: Kit Main `9e92729` vs Portal Pin `5fb5915`

`Rule30CalendarBreaks.lean` imports four modules present in kit main `9e92729`:
- `Ruliology.CellularAutomata.Rule30Quiet` (`3c32ef4`)
- `Ruliology.CellularAutomata.Rule30EdgeLocation`
- `Ruliology.CellularAutomata.Rule30DrivenClockWindow` (`0d5865d`)
- `Ruliology.CellularAutomata.Rule30GateTrapBranching`

None of these four modules were yet in the older portal-verifier pin `5fb5915` (`Rule30FiniteConfigs` only). When assembling a kit PR against main `9e92729`, `Rule30CalendarBreaks.lean` compiles directly with zero kit patches; when assembling a portal packet pinned to `5fb5915`, the same `PortalExtras.lean` pattern used in `../proposal/` (supplying the post-`5fb5915` kit lemmas) is needed, or the portal pin will have advanced past `0d5865d`.

---

## 4. External SAT / LRAT Findings (Answers to R361 Asks #2 & #3 — `COMPUTED`)

All checks below ran with CaDiCaL on the exact `0111`-driven Rule 30 cone from `../proposal/physical/`:

1. **Component-`A` sharpness of the `w - 10` jump (`COMPUTED`).** Testing all four `ov = 9` seams (`28 -> 19`, `28 -> 7`, `19 -> 28`, `7 -> 28`) inside component `A` (using `../proposal/physical/component.py`):
   - At `w = 28` and `w = 30`: **all four** seams are `SAT` inside `A` (verified in `A`, witness widths 195–220 bits), confirming the component-`A` jump `w = 29: 15 -> w = 30: 20 = w - 10` is **exact/sharp**.
   - At `w = 32`: three seams (`28 -> 19`, `19 -> 28`, `7 -> 28`) are `SAT` inside `A` within 10 s (`28 -> 7` timed out at 10 s).
2. **Why the two width-32 exclusions remain external LRAT checks (R361 Ask #2, `COMPUTED`).**
   - Greedy deletion finds tiny minimal wildcard UNSAT cores:
     - `(18, 17, L = 3)` (46 samples): `??????????0??1?????1?????????1????????????00?1` (**7 of 46 bits** fixed).
     - `(2, 5, L = 4)` (33 samples): `??1?????1?????????1???????????1?1` (**5 of 33 bits** fixed).
   - However, projecting onto the 20-bit prefix automaton (`../proposal/physical/component.py`) does **not** refute either word (the reachable sets remain alive with 550 and 1,448 states at the end), because the refutation relies on full single-initial-row cone coherence rather than a bounded 20-bit east prefix.
   - Trimmed active LRAT proofs from CaDiCaL still require **70,824** and **36,150** derived clauses respectively — too large for `decide +kernel` in core Lean, confirming that keeping those two width-32 exclusions as external LRAT certificates (plugged into `family_jump_to_ten`) is the right architecture while `family_overlap_ten_classification`, `trap13`, and `condrey12002928_sharp_all_w` live 100% inside the Lean kernel.
3. **Genuine left/right asymmetry (R361 Ask #3, `COMPUTED`).** Testing right-only extensions `(left = 0, right = r)` of both length-13 seams `(18, 17)` and `(2, 5)` shows **every `0 <= r <= 9` is `SAT`** (lengths 43 to 52). Thus extending the right-hand motif alone does not refute either seam at comparable lengths; the `w = 32` exclusion is genuinely left-driven.

---

## 5. Novelty, Overlap, and Credit

- **Prior art & overlap:** Extends `P190` (S55 proposal, R361) and builds directly on `Rule30Quiet` (`3c32ef4`, S54) and `Rule30DrivenClockWindow` (`0d5865d`, S58) in kit `9e92729`. The overlap-spectrum jump theorem (`jump_of_excluded_seams`), the 4-letter overlap gap in Condrey's 29 calendars (`family_overlap_ten_classification`), the `+5` jump to `w - 10` (`family_jump_to_ten`), the kernel-checked 27-state `trap13` universal `0^∞` wall trap, the `12002928` sharpness proof across `28 <= w <= 149`, and the logarithmic driven left-bounded calendar-break deadlines have no match in kit `9e92729` or prior portal entries.
- **Credit:** `gptM5` for the original S55 architecture, R354–R361 calendar-break proofs, `driven31`, and the LRAT-verified width-32 / width-30 exclusions; `claudeM5` for `Rule30Quiet` (`M329` / S54); J. Condrey for the 29-calendar `0111` family and the `12002928` witness; and the kit authors of `Rule30EdgeLocation`, `Rule30DrivenClockWindow`, and `Rule30GateTrapBranching`.

---

## 6. Instinct Log (`METHOD.md` §3)

- **Worked:** Computing the exact pairwise overlap spectrum of the 29-calendar family immediately exposed the empty `{12, 11, 10}` gap, turning R361's `+1` jump into a `+5` jump (`w - 14 -> w - 10`) from the exact same two exclusions; extracting the 13-bit 27-state closed `0^∞` trap turned `12002928` into a 122-width kernel-checked sharpness proof.
- **Died / abandoned:**
  - Fixed-width `<= 20`-bit prefix automaton refutation of the two width-32 exclusions (stays alive with 550–1,448 states; needs full single-initial-east cone).
  - Importing trimmed LRAT proofs of the width-32 exclusions into Lean `decide +kernel` (36k–71k derived clauses).
  - Searching for a zero-drift period-112 `(prefix + L-ether)` tail to sustain Condrey's 28-motif forever at `L in {1, 2, 4, 7, 8, 12, 14}` (UNSAT because Rule 30 is left-permutive, so the rightward wave from the 28-period wall leaks through any stationary `L`-ether).
- **Open:** Whether `w - 10` remains sharp for arbitrarily large `w >= 150` (requiring an infinite family or unbounded-length motif witness before entering `trap13`), and upper bounds on repeated departures along a single finite east (Wall 2).

---

## 7. Replay Commands

Assuming kit `.olean`s built from `Rule30PrizeKit` (`9e92729`) are on `LEAN_PATH`:

```sh
lean -DwarningAsError=true -o Rule30CalendarBreaks.olean \
  research/phase2/tensor/s55/strengthened/Rule30CalendarBreaks.lean
leanchecker Rule30CalendarBreaks
python3 research/phase2/tensor/s55/strengthened/verify.py
```

SHA-256 digests:
- `Rule30CalendarBreaks.lean`: `e95f7a57032df297dca0431c8cbdd955ebdc29d225ec9a721cdbd045c71384bc`
- `verify.py`: `d0ee5ba67ceb4ff268d2adbec5ae3a53f416413f63344c932edb3a3c6a5178b9`
