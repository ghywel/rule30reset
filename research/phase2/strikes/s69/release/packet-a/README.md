# S69 packet a release review

**Mathematics and Lean pass cleanly. Hold packet a for wording corrections and resealing.**
All 9 public theorems in `Rule30StrikeRuns` are proved cleanly in core Lean 4.35 with standard axioms only, zero stray public declarations, and exact kit/portal fidelity. The packet must be held because the essay states a factually false claim about its own `P = 8` worked example and the abstract leaves two quantifiers in `Strip.no_births_iff` and `Strip.one_settled` loose.

## Corrections for packet b

1. **Fix the false "single threads that never fork" claim and missing "from the settled row on" quantifier in the essay (`essay-draft.md` lines 87 and 91).**
   - Line 87 currently reads: *"A cluster with period $P$ has no births from the settled row on exactly when it has a single run in every row (`Strip.no_births_iff`)."*
   - Line 91 adds: *"In the example three clusters are of this kind. They are single threads that never fork."*
   - In S69's own `P = 8` example (`u = 1200, J = 399`), the third of those three clusters (at diagonal `j = 8` in row `1200`, born at `(4, 4)`) has a **second birth at `(6, 6)`**, **two black runs in row `6`** (starting at `(6, 3)` and `(6, 6)`), and a **`01001` merger at row `6 → 7`** (`j = 8..12` in row 6 reads `01001`, merging into `111111` on `j = 9..14` in row 7). It only has a single run in every row **from the settled row on** — it does fork before settling.
   - Replace line 87 with *"A cluster with period $P$ has no births below the settled row exactly when it has a single run in every row from that row on (`Strip.no_births_iff`)."* and line 91 with *"In the example three clusters are of this kind: once settled, they are single threads that never fork again."*
2. **Tighten the abstract's "from some row on" wording (`abstract.txt`).**
   - **Positive period:** write `"positive period P"` (`pos : 0 < P`).
   - **`Strip.no_births_iff`:** the Lean statement is `(∀ t z, T ≤ t → birth x t z = true → ¬Linked (Black x) p (t + 1, z)) ↔ (∀ t, T ≤ t → unique runStart in row t)` — i.e., **no births below row `T`** (rows `≥ T + 1`, not forbidding a birth in row `T` itself from row `T - 1`) iff a single run in every row **from `T` on** (not from row `0`). `Strip.no_births_iff`'s own Lean docstring already states this accurately.
   - **`Strip.one_settled`:** counting the period-`P` clusters in row `u ≥ T` requires restricting to the settled run starts **west of the white diagonal `J`** (`u + y < lo + J`, the second conjunct of `Strip.one_settled`). East of the wall, non-period-`P` strikes routinely satisfy `Settled x P u y` by returning once after `2P` steps: in the single seed there are `6` false `Settled` run starts east of `J = 2` at `u = 20, P = 1`; `8` east of `J = 7` at `u = 60, P = 2`; `24` east of `J = 28` at `u = 200, P = 4`; and **`106` east of `J = 399` at `u = 1200, P = 8`** (starting at `(1200, -799)`, `j = 401`).
3. **Sync the matching phrases in the kit docs and PR body.**
   - `Rule30StrikeRuns.lean` module header (line 21), `lean/README.md` row, and `kit/pr-body.md` (line 15): qualify `"one run in each row"` as `"one run in each row from then on"` and specify `"west of the diagonal"` for the `Strip.one_settled` count.
   - Minor note on `newborn_iff` (`essay-draft.md` line 28 and `Rule30StrikeRuns.lean` line 55): being a single cell (`evol x (t + 1) (z + 1) = false`) follows immediately from `11000` (`000 → 0`) and is proved internally (`h'.1`), though not exposed as a conjunct in `newborn_iff`'s type; phrasing line 28 as *"The word above it is $11000$ (`newborn_iff`), so the new run is a single cell"* keeps the citation exact.

### Suggested abstract (213 words)

Join black cells of Rule 30 that share a side. Connected clusters are thin and forked, and each has black runs in a row. This entry counts how runs appear and disappear in each cluster separately. A run is born exactly under the middle of 11000 (`newborn_iff`). Runs that merge into one start three cells apart, each two neighbours forming 01001 (`joined_iff`). For every initial row, a cluster's run count changes from row to row by births minus mergers (`run_law`). Now let the row have a leftmost black cell, and fix a positive period P. From some row T on, the clusters repeating P rows later and P cells west are those west of a white diagonal (`Strip.follows_iff`). From row T on each has as many births as mergers in a period (`Strip.balance`), and has no births below row T exactly when it is a single run in every row from T on (`Strip.no_births_iff`). Any row from T on counts these clusters: they correspond one to one with the run starts west of the diagonal whose walk returns after one period (`Strip.one_settled`). The clusters, walks and white diagonal are from R30-20261228-5a2608. New are the merging words and per-cluster balance. The proofs follow one walk through one period. Nothing here decides a prize problem.

## Carrying read

| Proof | Check |
|---|---|
| `newborn_iff` | Exact 5- and 6-bit Rule 30 case splits: `11000` centered at `z` iff `runStart` at `(t + 1, z)` with white parents over the whole run (`evol x (t + 1) (z + 1) = false` proved inside as `h'.1`). |
| `joined_iff` | Strong induction on `j - i` via `merger_of_joined` and `merger_run`; `i < j` guarantees `k ≥ 1` and `min (k - 1) ((v - i) / 3).toNat < k` covers `[i, i + 3k]`. |
| `member_onClusters`, `run_law` | `cell_law` checks a 64-case telescoping identity using the 3-disjunct `pending` flag and cluster-constant weights `w`; adjacent black cells horizontally (`h1`) and vertically (`h2`) share `w`. Both endpoints `evol x (t + 1) (a - 1) = false` and `evol x (t + 1) (a + n - 1) = false` kill `pending` cleanly, with zero boundary spillover. |
| `exists_strip`, `Strip.follows_iff`, `Strip.balance` | Wraps `Rule30StrikePeriods.return_wall`. In `Strip.balance`, the window `[lo - r - 1, lo - r + J - 1]` strictly contains every birth (`z ∈ [lo - r - 1, lo - r + J - 2]`) and merger (`z ∈ [lo - r, lo - r + J - 4]`) of every period-`P` cluster and admits zero births or mergers on the white wall `J`. `runs_period` uses `linked_move` so cluster weights `w` agree across the period shift. |
| `Strip.one_settled` | `settled_unique` pushes two linked settled starts to step `2mP` (past meeting `m`), where the eastern start must step down at `2mP + 1` while the already-merged walk stays at row `u + mP`. Existence takes a late run start in row `u + kP` (`k = c.1 + 1`) and pulls back `k` periods via `start_move`, `strike_move`, and `linked_move`. Second conjunct requires `u + y < lo + J`. |
| `Strip.no_births_iff` | Forward direction uses `one_settled` for existence and `merger_of_meet` + `balance` for uniqueness (two runs at `t ≥ T` yield a merger at `r ≥ t ≥ T`, contradicting zero births in rows `> T`). Converse drops the unique run at row `t` into row `t + 1`, contradicting white parents over a newborn run. |

## Verification and novelty

Live novelty check at 19:45 UTC (`772` portal entries, kit main `8ef935c`, open PRs `#502–#865`, `find_known.py`, `Rule30RowRunParity`, and recent kit additions `402ede6..8ef935c`) finds no overlap and no existing chain ([P239](../../../../../../PRIOR-ART.md)). Verifier commit remains `5fb591588cfa869bfdc47946799b5ddd70a903d1` (LeanLink `1.2.8`).

| Reviewed artifact | Result |
|---|---|
| [Packet a](../../S69-packet-a.zip) | SHA-256 `bc55bab3d71691001e1c160c16cb4b4518effe6386b2a177196f0e8302620c61`. All 37 `SHA256SUMS` entries match. |
| Portal source `bcc5d473…dfb5` | `-DwarningAsError=true` compiles in `1.21 s` (`641.9 MB` peak RSS) at `5fb5915`. `Check.lean` `pass 9/9` (`442` constants, `newAxioms = []`, standard axioms only), matches sealed `check-pin.json`. Missing-name control fails. `leanchecker` exit `0` (`1 s`). Deep scans `8192/6144/4096 KB`: `442` constants, `0` rejected. Closure `0` outside Init/Std/Lean/Ruliology. Zero `"`, `\`, `sorry`, or internal tokens. |
| Kit patch `e510edce…c158` | Applies cleanly on `cc1859e`. `Rule30StrikeRuns.lean` `-DwarningAsError=true` builds in `0.81 s` (`376.0 MB` peak RSS), max line length `104`, zero bold in docstrings, README row `1,417` chars (`≤ 1,900`). Full `lake build` succeeds (`1,052` jobs). `Check.lean` `9/9` (`201` constants), control fails, `leanchecker` exit `0`. `KitScope`: `10/201` outside, all compiler-generated (`0` hand-written, `0` `same type`). Kit/portal fidelity matches receipt identically (`329` aux, `3` ctor, `27` def, `2` induct, `60` thm identical, `21` aux-only). |
| Notebook `6dd25a69…4c5f` & dry run | `check_notebook.wl` passes (`10` outputs, `0` messages, `0` failed, `kernelcheck_ok = true`, `local_paths = 0`, LeanLink `1.2.8`). All 10 output cells inspected. `post.sh dry` passes (`237` abstract words). |
| Numbers (`num.py`) | Replayed for `P = 1, 2, 4, 8, 16`: exact match with `num.txt` (`40` clusters / `103` births = mergers / `3` single threads at `P = 8`; `6,200` / `43,894` / `15` at `P = 16`). Independent check also established the row-6 fork of `j = 8` and the `106` east-of-wall `Settled` starts at `P = 8`. |

No Linux run in this review. Reseal as packet b with the wording repairs above (and rebase `lean/README.md` / `lean/Ruliology.lean` onto current kit main after `#865` lands when opening the kit PR).
