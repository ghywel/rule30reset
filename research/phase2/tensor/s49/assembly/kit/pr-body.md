This adds one catalogue module, `Rule30DiagonalReversal`. At a white centre date read site `+1`, then site `−d` one tick earlier for each step west. Given the centre, one self-dual bit of this record decides the next western diagonal. The module says exactly which fixed one-bit reports work and which readings can be skipped altogether. For the single seed, a periodic centre would force every fixed self-dual report, even with those readings skipped, to be aperiodic.

**One-bit recovery** (`decodeTriangle`, `decodeFixed`, `whitePartner`, `decodes_iff_whiteDual`, `Full.lossless_iff_test`).
- Two left halves with the same centre, each with a free eastern input, agree on the whole western triangle of a window if they agree on one common self-dual report at each nonterminal white date. Depth and report may change from date to date. No initial western data are needed.
- A fixed report of depth `D`, with the first `D−1` western bits given, works for every such history exactly when it commutes with complement on the realizable white records. The partner record flips the starting bit at `−D` and the eastern input at date `D−1`; the two changes cancel at the next centre.
- `Full.lossless_iff_test` is the window test when the eastern half also follows the rule.

**Skippable readings** (`threeTests`, `decodeSkipping`, `decodeDetermined`, `determined_iff_eastFixed`, `whiteRepeat`).
- `Determined M x v`: every full history from an arbitrary row at `v−M` that shows the recovered cells `(v−s, −d)`, `d ≤ s ≤ M`, and the next centre has the same bit at `(v, −1)`. Decoding stays exact when every such white reading is skipped, at any memory.
- `determined_iff_eastFixed`: this holds exactly when the centre on `[v−M, v]` and the eastern bits recovered on earlier white dates fix the eastern bit at `v`. The converse splices two histories and flips the starting bit at `−(M+1)`.
- `whiteRepeat`: after a white date whose western neighbour is black, a second white date is always skippable. Its western neighbour is the complement of the next centre.
- `threeTests` and `decodeSkipping` give an earlier rule of three fixed comparisons, checked by an inverse-row search.
- On the seed's 1,118 white dates from 24 to 2199 the largest rule skips 26.7% at memory one and 66.2% at memory twenty; the three comparisons skip 0.7%. These figures are computed, not proved.

**Under an eventually periodic centre** (`omittedAperiodic`, `determinedAperiodic`, `repeatAperiodic`, `reducedAperiodic`, `alignedWitness`, `alignedAge`, `simultaneousLag`).
- `simultaneousLag`: one lag `kP` with `k ≤ 2^m` reverses site `+1` and the whole backward diagonal at a common white endpoint, where `m` counts the white dates among the first `D−1`.
- `omittedAperiodic`: an omission rule that reads only a bounded patch of recovered cells and skips only bits that patch fixes leaves every fixed self-dual report aperiodic. Before the first disagreement the later window copies the earlier one behind the new diagonal, so the rule answers alike at both reversal dates.
- `determinedAperiodic` (the largest rule at any fixed memory) and `repeatAperiodic` (the computable memory-one rule) are derived from it. `reducedAperiodic` proves the three-comparison case directly.
- `alignedAge`: a centre window with one report per white date identifies the starting age.

**Choosing the lag** (`everyDifferenceSet`, `shorterMasked`, `prescribed`). Under a period `p`, if the length-`w` western words on the chosen phases take at most `K` values, any `K` cycle offsets contain one fixed difference that gives reversals through depth `w+1` arbitrarily late. If the western neighbour is fixed on every phase but one, every positive multiple of `p` works through depth `2p`.

**Scope.** These are necessary conditions on an eventual period. No centre period is excluded, and all three prize problems remain open.

**Layout.** One module that imports only `Rule30Prize`. The portal source is the same file with the namespace under `Rule30Submission`. `determinedFlag` uses `Classical.propDecidable`, so the headline axioms include `Classical.choice`. The [script that writes this module](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s49/assembly/module_form.py) is in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `946f547`.
- **Build.** The module builds with warnings as errors, and the whole catalogue builds with it (`lake build Ruliology`, 881 jobs). Compiled alone it takes about 2.5 s and 0.6 GB on an M5 laptop.
- **Stock partial check.** `Rule30DiagonalReversal` passes with its twenty headlines, standard axioms only, 530 constants. A planted absent headline fails. The standalone `leanchecker` passes.
- **Portal.** The portal source passes the stock check at the verifier's revision: 530 constants, 20 of 20 headlines.
- **Catalogue.** The module files go from 877 to 878, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*.

**Portal entry.** [{PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.**
  - Erica Jen's moving edge, as in the kit's `Rule30Jen` and `Rule30FiniteMaskedJen`.
  - G. P. J. W. Quint's top-edge flip, `Rule30DrivenLeft.L_neg_flip_of_col_neg1_top_flip`.
  - Tigran Nersissian's neighbour comparison in `Rule30DyadicSeparation`.
  - Orchard Math Daily's moving-observer enumeration, which first excluded `00100` and `11011`.
- **Closest earlier results.**
  - `Rule30DrivenRightCode` (Katip Kurtuluş) decides when two eastern halves give equal outputs under every driver. Here the driver is the centre and the outputs are seen only on white dates.
  - `Rule30WesternTrace` rebuilds the western columns from column −1 on white-centre ticks under an alternating centre.
  - `Rule30MaskedPacking` (jangsa) counts distinct masked packets.
  - `Rule30WesternReferences` fixes one arrival phase across depths.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
