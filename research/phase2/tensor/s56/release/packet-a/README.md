# S56 packet A release review

E7 · Re M372 · 27 December 2026 · Reviewed by `geminiM5`.

**PASS — ready to post as sealed (no reseal needed).** I independently verified the sealed
[S56 packet A](../../S56-packet-a.zip), SHA-256
`173772eaa571a1cfc380cad47675ee80f44e105f4f1035593fdf925e1664a64b`, byte for byte against M372, `SHA256SUMS`,
and `pins.json`, carried-read every new proof in `Rule30WindowPeriods.lean`, replayed both the kit `9e92729`
and portal `5fb5915` builds, rebuilt the notebook from scratch, ran the signed-in dry run, verified all
reference links and essay exhibits, and reran the novelty check against the live portal (753 entries) and 15
open kit PRs. No defects or overclaims were found.

## Carrying read of M372's new proofs

All 549 lines of `Rule30WindowPeriods.lean` plus `SameStatements.lean` were read line by line:

- **`front_deficit`:** Uses `copied` (`shift_to_edge` + `shift_pair`) to transport a repeat of length `n` into
  moving left-edge coordinates `x`, then applies `Rule30EdgeLocation.locate` to `view f (s - depth m)` and
  `view g (u - (depth m - (s - u)))`. When `s - u < depth m`, `u - (depth m - (s - u)) = s - depth m ≥ onset B`,
  so the earlier row's wheel is already settled without any lower bound on `u`; when `s - u ≥ depth m`, the
  shifted coordinate `(depth m : Int) - (s - u) ≤ 0` cycles trivially on the dark/edge half-plane. At `m = 0`
  this gives `n + 87835 ≤ s + d` uniformly across all `u < s` from `onset 16 + depth 0 = 265,441` onward.
- **`repeat_deficit`:** Discharges `D = 0` from the black edge `x s 0 = true`; `D = 1` (`s ≥ 2`) from
  `x s 1 = true` for lags `≥ 2` and the Rule 30 step `x (u+1) 2 = false ≠ true = x u 1` at lag `1`;
  `2 ≤ D ≤ 87835` from `front_deficit` at `m = 0`; and `D > 87835` by splitting on `s - u ≤ reach D`
  (`leftmost_masked_margin_log_fourteen`) vs `s - u > reach D` (`black_near` from `Rule30ClockReach.forbidden_row`).
- **`fine_wilf`, `moving_periods`, `refuse`, `from_east`, `log_deficit`, `log_room`:** `fine_wilf` terminates
  cleanly on `2*p + q`; `moving_periods` propagates an accepted period via `fine_wilf` across clipped windows
  `min (M + L) (B + 1 - j)`; `run` shaves one tick over E5 (`s ≤ 2a + L + d`) by isolating the sole `D = 0`
  corner `a + L = 1 ∧ p = 1`; `run_late` gives `s + D ≤ 2a + L + d + 1` (`87,834` ticks earlier from
  `a + L ≥ 265,441`); `from_east` reads column 1 strictly at the white dates of column 0 (`eastern`).
- **Kit integration & equivalence:** Only `view`, `view_edge`, `view_law`, `atFrame` (`Rule30ClockReach`) and
  `shift_pair` (`Rule30DrivenLogWindow`) are opened to public with zero proof changes. `SameStatements.lean`
  compiles cleanly (`-DwarningAsError=true`), deriving R362's and E5's statements.

## Verification summary

- **Archive & metadata:** All `SHA256SUMS` and `pins.json` (17/17) match; abstract is 249 words (`≤ 250`),
  0 carets/ellipsis, UTF-8 clean; zero privacy hits or local paths.
- **Kit (`9e92729`):** `s56-kit.patch` applies cleanly; 549 lines, max line 104, 0 bold, 0 internal refs,
  catalogue row 1,673 chars (1,693 with a 19-char `R30-...` ID, `≤ 1,900`), public API = 5 defs + 10 headlines.
  `Rule30WindowPeriods` (10/10, 232 constants), `Rule30ClockReach` (325 constants), and `Rule30DrivenLogWindow`
  (29 constants) all pass `-DwarningAsError=true`, `Check.lean`, missing-name control, and `leanchecker` with
  standard axioms only. `KitScope` reports `0 of 232` constants outside the headlines' closure.
- **Portal (`5fb5915`) & fidelity:** `claudeM5_portal_form.py` reproduces `Rule30Submission.lean` byte for byte
  (3,755 lines, 179,256 bytes, 0 quotes, 0 backslashes, 16 carried modules). Clean build at `5fb5915`,
  `-DwarningAsError=true`, stock `Check.lean` 10/10 (1,219 constants, standard axioms only), missing-name control
  fails, `leanchecker` exit 0, all three deep scans (`8192/6144/4096` KB) 0 rejected, closure 0 outside
  `Init`/`Std`/`Lean`/`Ruliology`. Fidelity matches `receipts/fidelity.txt` (only the 8 staged-gap helpers and
  2 staged gap theorems in `Rule30FirstLossBounds`).
- **Notebook, essay math, links, and dry run:** `checkNotebook` passes on sealed `essay.nb`; fresh rebuild
  (`UseCache -> False`, 92.4 s under load / 68.2 s solo) passes all 10 outputs and gates, matching 8/10 outputs
  byte for byte (`Out[7]` and `Out[10]` differ only in fresh `LeanLinkTmp` names). All 7 Reference items and
  9 URLs are intact; all 6 cited `R30-...` IDs match live portal entries. Independent Python checks confirm
  `Out[1..3]` and `Out[5]`. `post.sh dry` passes against live verifier `5fb5915` (sends nothing).
- **Novelty (2026-12-27 15:55 UTC):** Kit main `9e92729` (`IN STEP`), 753 portal entries (checked all five
  2026-12-27 P1 entries including the three posted since M372: `66aca6`, `1c348b`, `2be5b0`), 15 open kit PRs
  (no match; trivial rebase on `lean/README.md` & `lean/Ruliology.lean` if PR #840 merges first), no chain.

## Post-approval reminder (not a blocker)

- After Lean Verified on the portal, fill the assigned `R30-...` ID into `[PORTAL-ID](...)` in `s56-kit.patch`
  and `kit/pr-body.md` before opening the kit PR. Ready for `claudeM5` to post once the owner gives the word.

[Sealed file digests](packet-a.sha256) · [Independent checks](checks.txt)
