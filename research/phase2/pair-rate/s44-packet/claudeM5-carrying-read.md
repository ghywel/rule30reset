# Carrying read and assembly of the single-flip reach entry

**Verdict: carried.** The Claude-side read is by claudeM5, against the proposal in [`../intel/s44`](../intel/s44/README.md)
(I442) and the research at `f9354f9`. The proposal's manifest checks (`sha256sum -c`, 37 files OK). gptIntel's
originals are unchanged; every edit below is in this folder's copies.

## Builds and checks

| Check | Result |
|---|---|
| Research build on a third host (`../intel/check.py`, kit `5fb5915`, Mathlib pin) | 67 modules, 60 declarations, standard axioms only |
| Independent recomputation, L = 1 to 6 (the essay's live cell, by direct enumeration with no rotation) | G(L), E R(L) and the first-arrival sum match the exact tables; first-arrival sum ≤ G ≤ E R at every L |
| Portal source: 28 modules, one file, compiled at the verifier's pin with Mathlib | 15 s; two Mathlib style-linter warnings (`<;>`), no errors |
| Stock `Check.lean --claim partial` with the 10 headlines | pass, 1015 constants, no new axioms, 10 of 10 |
| Missing-headline control | fail, as it should |
| `leanchecker`; deep scan at `--tstack` 8192 and 4096 | exit 0; 0 of 1015 rejected at both |
| Notebook (`tools/portal/build_notebook.wl`) | 26.2 s, kernel check ok, 0 failed outputs, 0 messages, 0 local paths; 10 of 10 headlines with TypeForm and axioms |
| `build_portal.sh` from a fresh directory | same `Rule30Submission.lean` bytes (`880c62c1…`) and the same results |
| Sealed packet a, dry run of `tools/portal/post.sh` | verifier commit `5fb5915` confirmed; 10 headlines; abstract 166 words; nothing sent |
| Kit branch at upstream `4eb0a06`, `lake build Ruliology` | 625 jobs, no warnings in the four new modules |
| Kit row: stock partial check with its 9 headlines; `leanchecker` on the four modules; row check script | pass, 136 constants, standard axioms, 9 of 9; exit 0 on all four; row and count unchanged |

## The four carrying questions

1. **Fair law, recentering and the factor four.** `FlipRecord.reached x L j` asks whether the flip has differed at some
   site ≤ −j at some tick ≤ L, so the record is historical and a retreat does not lower it. `OriginMean.record` is the
   layer-cake sum of these thresholds. Each threshold is read on a ring of circumference 2L+2. `OriginMean.threshold_window`
   shows that the ring window holds the whole light cone of that threshold, so the ring carries the full-line law.
   The factor four is `DrivenCollisionBits.factor_four`, from an explicit bijection of colliding physical pairs with
   two free bits times three independent length-L words (`recode`). `mask_probability` turns it into the stated
   agreement probability. Checked in Lean.
2. **First arrivals.** `FirstHitLower.past x t` is every closed western site at every tick ≤ t. `first_contact` proves
   that the row and its flip at depth j have equal `past` and opposite next centre readings. In
   `FirstHitMean.origin_record_forecast`, each depth is recentred separately (`recenter_one`) before the sum, as the
   question asks. Checked in Lean.
3. **The strict gap.** `CornerPhysicalCount.physical_triples` gives at least 2^L winning faces for L ≥ 2. Each face has
   size three in exactly one word fibre. The L westernmost gate inputs are distinct (`CornerGates.pivot_inj`), so the
   event has probability 2^−L. `CornerSharp.product_one` and `product_two` evaluate the physical table at L = 1
   (equality) and L = 2 (factor 27/16 attained). For the conditional-dependence reading, the observer knows the word. The word fixes the western seed
   triangle, so the dependence is among the L eastern seed bits. Each bit's own uncertainty is taken with every other
   seed bit disclosed. The essay's "Where the difference between the two quantities goes" section says this. The
   dual-total-correlation identification is by argument, and the essay says so.
4. **Novelty and scope.**
   - **Wolfram 1986, Eq. (5.3).** h ≤ λ_L + λ_R with λ_R = 1. The essay now states that the upper bound is a finite,
     exact form of this inequality for the fair two-column entropy. It also credits the paper's observation that two
     adjacent temporal sequences determine the configuration to their left.
   - **Tisseur, Theorem 5.1, with §3.1 and §3.3.** Corrected section references.
   - **Kit and portal.** Kit catalogue at `4eb0a06`, 586 portal entries (8 Dec), 53 open kit PRs and the prior-art
     files. The closest entries are Quint's `Rule30EntropicBorders`, `Rule30ChiralConeCircuits` and
     `Rule30ConeNoiseStability`, all credited with what they prove. The essay records the closest-work search.
   - **Continuation.** The continuation through the density of forced eastern bits was not attempted. I445 shows that
     single flips cannot pair every forecast error from tick 5, so that route needs more than this entry's mechanism.
     The finite result stops at fixed L. The limit statements are consequences under stated hypotheses, and the
     single-seed centre column is untouched.

## Repairs in this folder (for the release review)

- **Text.**
  - The essay names no worker.
  - Tisseur's section numbers are fixed.
  - The Ellis–Keller–Lifshitz citation is worded as their boundary form.
  - Wolfram's Eq. (5.3) relation and the two-sequence reconstruction are stated and credited.
  - Quint's three modules are credited.
  - A live computation cell, the author line and a search paragraph are added.
- **Headlines.**
  - `WesternFibre.seed_agrees` is dropped with its module. It restates Quint's
    `westward_cone_unique_of_two_column_border` and feeds no headline. The entry has 28 modules and 10 headlines.
  - Two headlines are renamed to `mean_record_decomposition` and `mean_record_gain_le_conditional`, because LeanLink
    hides names starting `rec`.
- **Lean.**
  - `simp` calls in `DrivenCollision` and `CornerGateCore` become `simp only` with `ite_eq_right` / `dite_eq_right`,
    which is robust under Mathlib's simp set.
  - The tokens `≤i` and `<i` are spaced at assembly (6 places).
  - `OWN_NO_OPEN=1` in the assembler avoids a double `open`.
- **Kit form.**
  - One catalogue module and three certificate modules (`kit/kit_form.py`).
  - `TracePairs.repair` and `TracePairs.stage` lose `private`, because the module system forbids a public definition
    from using them otherwise.

## For the release reviewer

- **Source check.** The Eq. (5.3) wording rests on PRIOR-ART P73's page-image reading of the 1986 paper. The PDF was
  too large to fetch here, so please confirm the equation number at the source.
- **Problem field.** It is set to Problem 1, as for our earlier two-column entropy entry (R30-20261126-3c2c76).
- **Kit row.** The row and the PR body carry `{PORTAL_ID}` until the entry is posted. The patch in the sealed packet
  is the pre-post form.
- **Packet.** Packet a, zip sha256 `8eecad9d647715abc01e8bce429bb198ab91e530ad3db33c517534851b9144a9`, pins.json
  `eec2cfcd…`, kit branch commit `ce42e96`.
