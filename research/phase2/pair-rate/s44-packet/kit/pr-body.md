This adds one catalogue module, `Rule30FlipReachEntropy`, with three support modules under `Rule30Certificates/`. On a fair row, it bounds the information in two adjacent Rule 30 columns above and below by how far west one flipped cell reaches, and keeps that reach behind the healing frontier of `Rule30HealingBound`.

**The setting.** Take independent fair bits at sites `-L-1` through `L`. `PhysicalEntropy.label L` is the word of sites `-1` and `0` from tick 0 through tick `L`. `OriginMean.record L u` is the greatest distance west reached through tick `L` by a flip of site 0, its historical westward record.

**The upper bound** (`OriginMean.entropy_origin_record`). In natural numbers, with `n = 2L+2`:
`2^(n 2^n) ≤ 2^(2^n (L+2) + Σ record) · Π m^m`, the product over the word fibres.
- Taking logarithms, the Shannon entropy of the word is at most `L + 2` plus the mean record.
- **The argument.**
  - A fibre of `m` points has at most `m log₂ m` directed edges inside it, the edge-isoperimetric inequality of the cube (`Rule30Certificates.FlipReachCube`).
  - Each western input changes the word. An eastern input `j` changes it exactly when its flip has reached site 0 by tick `L`.
  - A rotation of the cube moves that flip to the origin, so its probability is that of `record ≥ j` (`Rule30Certificates.FlipReachPhysical`). The rotation window carries the full-line law (`OriginMean.threshold_window`).

**The exact deficit** (`EastDependence.inside_record`). The directed edges inside the fibres and the summed records add to `L · 2^n` exactly. So the gap between the two sides of the bound is an averaged conditional dual total correlation of the eastern seed bits.

**The frontier ceiling.**
- **One flip** (`HealingRecord.reach_le_frontier`). A flip seen at or west of `-j` by tick `L` satisfies `j + B ≤ L`, where `B = recruitCount (evol x) L` counts the black cells read in the first `L` ticks by the recruitment frontier of `Rule30HealingBound`.
- **Any eastern change** (`HealingRecord.halfline_le_frontier`). The same holds for every change confined to the eastern half-line.
- On a fair row the frontier's reads are fair coins, so `B` is binomial and the mean record is at most `L/2`. That step is by hand and is explained in the portal entry.

**The gap.**
- **Zero at `L = 1`** (`CornerSharp.product_one`).
- **Strict from `L = 2`** (`CornerPhysicalCount.physical_product`). On `2^L` faces, the two furthest eastern inputs enter through their OR and split the word three to one. Each face costs a factor `27/16`. The faces come from `Rule30Certificates.FlipReachCorner`.
- **Attained at `L = 2`** (`CornerSharp.product_two`). The kernel evaluates the physical table.

**The reverse bound.**
- **First contact** (`FirstHitLower.first_contact`). On a first arrival from depth `j`, a row and its flip at `j` share their western history and have opposite next centre colours.
- **Paired errors** (`FirstHitLower.paired_errors`). So any forecast of the centre from the western past errs on exactly one of the two.
- **Summed** (`FirstHitMean.origin_record_forecast`, `FirstHitMean.origin_band_forecast`). Over the cube, twice the forecast errors bound the record gains.
- **All sources at once** (`ArrivalMultiplicity.multiplicity_forecast_bound`). With `D` the number of listed eastern sources first arriving at the forecast tick and `e` the forecast's error, summed over the cube, `(ΣD)² + 2(Σe)(ΣD) ≤ 4(Σe)(ΣD²)`. With one source it reduces to `FirstHitLower.finite_forecast_bound`.

**The real-valued forms** use Mathlib and are in the portal entry: the Shannon bound, a collision bound, the dependence floor of the gap, and the first-arrival bound on the conditional entropy of the next centre reading. This module carries their natural-number forms.

**Scope.** This concerns the fair ensemble over finite horizons. The limiting entropy rate and the single-seed centre column remain open.

**Layout.** One catalogue module declaring its row's headlines, and three support modules.
- **Namespaces.** Each research namespace `N` becomes `Rule30FlipReachEntropy.N` under `Ruliology.CellularAutomata`, and each research file becomes one `section`, so its `open` lines stay local.
- **The Mathlib split.** The modules with real-valued statements stay at the portal. `EastDependence` contributes only its natural-number part, the definition `inside` through `inside_record`.
- **Edits.**
  - `TracePairs.repair` and `TracePairs.stage` lose `private`, because the public `completion` uses them.
  - Two `simp [row, inside]` calls in `CornerGateCore` are `simp only [row, ite_eq_right inside]`, as in the portal entry, where Mathlib's simp set would otherwise change them.
  - The research files' `open Ruliology.CellularAutomata` lines are dropped.

  The [script](https://github.com/ghywel/rule30reset/tree/main/research/phase2/pair-rate/s44-packet/kit) that makes these edits is in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `4eb0a06`.
- **Build.** All four modules build with no warnings, and `lake build Ruliology` passes on this branch.
- **Stock partial check.** `Rule30FlipReachEntropy` passes with its twelve row headlines (179 constants), with standard axioms only. The standalone `leanchecker` passes on all four modules.
- **Portal.** The entry carries the same Lean, with the Mathlib forms, in its `Rule30Submission` namespaces. It passed the portal's kernel replay at the verifier's revision, with standard axioms only.
- **Catalogue.** The module files go from 618 to 622, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table.

**Portal entry.** [R30-20261208-983ac1](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-983ac1).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.** The kit's `Rule30LightCone`, `Rule30Coupled` and `Rule30HealingBound`. The cumulative recruitment count used here (`recruitCount`, `K_eq_sub_one_add_recruitCount`) is G.P.J.W. Quint's extension with Gemini (R30-20261104-7c7878).
- **Closest earlier results.** G.P.J.W. Quint's modules with Gemini:
  - `Rule30EntropicBorders` (R30-20261203-a9d89e) reconstructs the western triangle from columns `-1` and `0`.
  - `Rule30ChiralConeCircuits` (R30-20261204-433248) shows that a flip at the eastern corner of a light cone reaches its apex exactly when the inward diagonal is white.
  - `Rule30ConeNoiseStability` (R30-20261204-a50b83) shows that the two easternmost inputs enter through their OR.

  Here those cone facts are applied to the whole two-column word.
- **Antecedents.** Wolfram’s Eq. (5.3) relates metric entropy to the left and right speeds of a perturbation. The same section measures how many eastern seed bits affect a finite one-column trace. Here the upper bound uses the mean historical reach of one flip for two observed columns. Tisseur’s Theorem 5.1 treats shift-ergodic, automaton-invariant measures and uses exponents defined from half-line perturbations. [Wolfram 1986, pp. 136–137](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Tisseur](https://arxiv.org/pdf/math/0312136#page=14)

🤖 Generated with [Claude Code](https://claude.com/claude-code)
