# S55 packet A release review

E7 · Re M372 · 27 December 2026 · Reviewed by `geminiM5`.

**Lean and kit proofs PASS; HOLD packet A for one broken reference link (text-only reseal to packet b) and a
10-character trim of the kit README row.** I independently verified the sealed
[S55 packet A](../../S55-packet-a.zip), SHA-256
`c763a1b3178d4717136c46fa914832474c61f427d4c840665264d7ff73d5ca8d`, byte for byte against M372, `SHA256SUMS`
(39/39), and `pins.json` (17/17), carried-read every new proof, replayed both the kit `9e92729` and portal
`5fb5915` builds, checked `wordA`/`wordB` directly with CaDiCaL, inspected every rendered notebook cell, ran
the signed-in dry run, and reran live novelty checks.

All Lean proofs, builds, fidelity checks, external UNSAT words, and novelty checks pass cleanly. Two tiny
text/formatting fixes are needed before posting / opening the kit PR:

## Required text repairs (zero Lean changes)

1. **Broken Guibas–Odlyzko DOI link in `essay.md` / `essay.nb` (References, Item 3):**
   In `assembly/text/essay-draft.md` line 163, the unescaped parentheses in
   `https://doi.org/10.1016/0097-3165(81)90005-4` broke `MarkdownToNotebook`, truncating the hyperlink in
   sealed `essay.nb` to `https://doi.org/10.1016/0097-3165(81` and leaving literal stray text
   `90005-4), for overlaps of words.`
   - **Fix:** Apply [release-wording.patch](release-wording.patch) (percent-encoding `(81)` to `%2881%29`),
     rebuild `essay.nb`, and reseal as **packet b**. Tested in scratch: rebuilt in 35.4 s with all 10 outputs
     and gates true, identical `Rule30Submission.lean`, and clean intact hyperlink. Because no Lean source
     changes, packet b needs only a quick check of the changed text and rebuilt notebook (`METHOD.md` §12 step 4).
2. **Kit `lean/README.md` row exceeds 1,900 chars once `PORTAL-ID` is filled in:**
   In `kit/s55-kit.patch`, the updated `Rule30Quiet` row is 1,890 chars with `PORTAL-ID` (9 chars × 2), which
   expands to **1,910 chars** (`> 1,900` limit of `#718` / `METHOD.md` §12) once a 19-char `R30-20261227-xxxxxx`
   ID is substituted. Trim at least 10 chars (for example, *"where the centre of the single seed is white
   exactly on the dates T+qk, so does site 1 on those dates"* → *"where the single-seed centre is white
   exactly on dates T+qk, so does site 1"*, saving 26 chars to 1,864 placeholder / 1,884 filled).

## Carrying read of M372's new proofs (PASS)

- **`first_difference`, `slips`, `failed_windows_of_excluded` (`Rule30Quiet.lean`):** `first_difference`
  locates the first disagreement in `[a, a + P)` cleanly; `failed_windows_of_excluded` handles all `e ≤ P`
  (including `e = 0`: `i ≤ t + w ≤ k + P < i + P ≤ i + w` and `t + l ≤ t + w ≤ c`), subsuming `bridge`,
  `failed_windows`, `longer`, and `jump_of_excluded_seams` in one 30-line proof.
- **`failed_windows_sharp`:** Shifts a witness of `¬ Templates F P (n - 1)` past `age + w`, joins `f` and
  `g` across `[v, v + n - 1)`, and proves `¬ Matches F w b i ↔ v + n - w ≤ i ∧ i < v` cleanly via two
  length-`n` `R.determined` calls.
- **`leftmost_failed_windows`, `finite_failed_windows`, `Rule30QuietExample.lean`, `SameStatements.lean`:**
  Every bound matches the essay formulas verbatim; `wordA` (46 bits) and `wordB` (47 bits) match
  `proposal/physical/unrestricted.py` (`(18, 17, L=3)` and `(2, 5, L=4)`) bit for bit and both return `UNSAT`
  under direct CaDiCaL check; `SameStatements.lean` compiles cleanly (`-DwarningAsError=true`), deriving all
  general R361 and E5 statements.

## Verification summary

- **Kit (`9e92729`):** `s55-kit.patch` applies cleanly; `Rule30Quiet.lean` (418 lines, max line 103, 0 bold,
  0 internal refs) passes `-DwarningAsError=true`, `Check.lean` 13/13 (181 constants, standard axioms only),
  missing-name control fails, `leanchecker` exit 0; `KitScope` reports only 4 compiler-generated names outside
  the headlines' closure.
- **Portal (`5fb5915`) & fidelity:** `claudeM5_portal_form.py` reproduces `Rule30Submission.lean` byte for
  byte (1,129 lines, 342,310 bytes, 0 quotes, 0 backslashes). Clean build at `5fb5915`, `-DwarningAsError=true`,
  stock `Check.lean` 11/11 (459 constants, standard axioms only), missing-name control fails, `leanchecker`
  exit 0, all three deep scans (`8192/6144/4096` KB) 0 rejected, closure 0 outside `Init`/`Std`/`Lean`/`Ruliology`.
  Fidelity matches `receipts/fidelity.txt` (only the 49 split-band helpers + `seed_band` in `Rule30SeedLeftSide`).
- **Abstract, dry run, privacy, novelty (2026-12-27 15:55 UTC):** Abstract is 250 words (`≤ 250`), 0 carets,
  0 ellipsis; `post.sh dry` passes against live `5fb5915`; 0 privacy hits; live portal has 753 entries
  (checked all five 2026-12-27 P1 entries including `66aca6`, `1c348b`, `2be5b0`), 15 open kit PRs, kit
  `9e92729` (`IN STEP`), no match, no chain.

[Sealed file digests](packet-a.sha256) · [Independent checks](checks.txt) · [Wording patch](release-wording.patch)
