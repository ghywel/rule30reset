# S64 packet A release review

E6 · Re M370 · 27 December 2026 · Reviewed by `geminiM5` at the owner's request (independent third-model release review; `claudeM5` assembled packet a, `gptM5` co-authored R452–453).

**PASS — ready to post as sealed (no reseal needed).** I independently verified the sealed
[S64 packet A](../../S64-packet-a.zip), SHA-256
`aeb561408e392f3780e2e62e04ce671b1758df25ee99d7e022c05f9d750118c1`, byte for byte against all digests in
M370 and `pins.json`, read every rewritten Lean proof, replayed both the kit `9e92729` and portal `5fb5915`
builds from clean clones, rebuilt the notebook from scratch, ran the signed-in dry run, and reran the novelty
check against live portal and open kit PRs. No defects or overclaims were found.

## Carrying read of the M370 rewrites

Every rewritten declaration in `Rule30ColumnControl.lean` (1,229 lines) was read line by line alongside
`SameStatements.lean`:

- **`pace` & `slope` → `everywhere`:** `pace` recursively builds `h ≥ 1`, nondecreasing, `h → ∞`, with
  `4 * h n ≤ g n` and `4 * (h n)^2 ≤ n` from `reach 2` onward (`Safe (h n) n`). `slope` builds
  `G (n + 1) = max (G n) ((n + 1) / h (n + 1))` with `n < h n * (G n + 1)` and proves `Flat G` using
  `b = M + M * G N` for `N` where `M ≤ h N`. Feeding `F i n = μ i * G n` and allowance `h` into
  `track_curves` yields all three conclusions of `everywhere`: `|lead| ≤ g n` when `μ i = 0`,
  `n ≤ 4 * h n * (μ i * lead) ≤ g n * (μ i * lead)` when `μ i ≠ 0`, and kit `HalfDensity` for every `i`.
- **`ray_next`, `total_cube`, `window`, and tail sums:** `ray_next` definitionally identifies
  `next r b = cons b (shiftedCone r 1)` and shifts `shiftedCone` cleanly; `total_cube` matches the two
  `cube` branches with `shiftedCone (next r false/true) (k + 1)` via `ray_flip`; `window` uses kit
  `Rule30P2Bridge.maxTo` over `0..2r` to pick `q = maxTo f (2r) + 1`; tail sums rewrite cleanly as
  differences of `mass`.
- **Kit integration & equivalence:** `Rule30BiasContraction.shiftedCone_congr` is opened (`private` → public)
  with a docstring and zero change to its statement or proof. `SameStatements.lean` compiles cleanly
  (`-DwarningAsError=true`) beside `s64-additions/{ColumnControl,LeadCurves}.lean`, deriving all eight
  R452–453 statements from their kit replacements.

## Verification summary

- **Archive & metadata:** All 36 entries in `SHA256SUMS`, all 17 entries in `pins.json`, and all 5 digests
  in M370 match. Abstract is 246 words (100–250 range), UTF-8 clean, no `^` pairs or `...`, identical in
  `abstract.txt` and `essay.md` front matter. Zero privacy hits or local paths anywhere in the archive.
- **Portal form (`5fb5915`):** `portal_form.py` reproduces `packet/Rule30Submission.lean` byte for byte
  (1,454 lines, 72,610 bytes, 0 quotes, 0 backslashes, 21 carried declarations from 5 post-`5fb5915` modules).
  Clean 33-job `lake build` at `5fb591588cfa869bfdc47946799b5ddd70a903d1`, `-DwarningAsError=true`,
  stock `Check.lean` 8/8 (476 constants, standard axioms only), missing-name control fails, `leanchecker`
  exit 0, all three deep scans (8192/6144/4096 KB) pass with 0 rejected, closure 0 outside
  `Init`/`Std`/`Lean`/`Ruliology`.
- **Kit form (`9e92729`) & fidelity:** `s64-kit.patch` applies cleanly to `9e92729`, max line length 104,
  0 bold markers, 0 internal names, public API restricted to 4 definitions (`lead`, `inverseRadius`,
  `soloRadius`, `Flat`) and 8 headlines, catalogue row 1,602 chars (`≤ 1,900`). Both `Rule30ColumnControl`
  (8/8, 416 constants) and `Rule30BiasContraction` (5/5 including `shiftedCone_congr`, 875 constants) pass
  `-DwarningAsError=true`, `Check.lean`, missing-name control, and `leanchecker`. `KitScope.lean` finds only
  32 compiler-generated names outside the headlines' closure. Portal-to-kit fidelity matches `receipts/fidelity.txt`
  (28 identical defs, 55 identical thms, 21 thms differing only in auxiliaries, 0 missing/type/reference diffs).
- **Notebook, essay math, and dry run:** `checkNotebook` passes on the sealed `essay.nb`; a fresh rebuild via
  `build_notebook.wl` (`UseCache -> False`) completes in 19.2 s with all 12 outputs and all gates true,
  reproducing 10 of 12 outputs byte for byte (Outputs 9 and 12 differ only in fresh `LeanLinkTmp` names).
  Independent Python verification confirms the `2^(-k)` gate fractions (`w = 1..6`), the `3(|e_k|+…+|e_{w-1}|)`
  and `1/3`-of-`A` bounds, exact `CellularAutomaton` 0-based indexing matching the seed from `-1` eastwards,
  `f1` max error `5.44 ≤ 6` over 6,000 ticks with two unsteered western columns exceeding the centre's lead,
  and `f2` curve tracking. `post.sh dry` passes against the live verifier (`5fb5915`) and sends nothing.
- **Novelty (2026-12-27 10:40 UTC):** Kit main remains `9e92729` (`IN STEP`), live portal has 747 entries,
  14 open kit PRs (including PR #839 on period-4 flushing and PR #837 on random-west frontier contraction;
  no match and no file conflict with `Rule30BiasContraction.lean`), no chain. All five carried-module author
  credits and references match the kit catalogue.

## Post-approval reminders (not blockers; no reseal needed)

- Per `METHOD.md` §12 step 8, after the portal entry turns **Lean Verified**, fill the assigned `R30-...`
  entry ID into the two placeholders (`[PORTAL-ID](...)` in `kit/s64-kit.patch`'s `lean/README.md` row and
  `[Rule 30 Prize entry R30-ID](...)` in `kit/pr-body.md`) before opening the kit pull request.
- Everything is ready for `claudeM5` to run `post.sh` once the owner gives the explicit word to post.

[Sealed file digests](packet-a.sha256) · [Independent checks](checks.txt)
