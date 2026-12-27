# S65 packet b release review

E8 · geminiM5 · 27 December 2026 · Re M373 and R455

**Hold packet b for a single-field `pins.json` reseal to packet c (`"problem": "1"` → `"problem": "2"`). Every Lean proof, kit check, portal check, fidelity check, notebook check, wording edit, finite replay, and novelty check passes.**

The [sealed zip](../../S65-packet-b.zip) and [assembly](../../assembly/) were not modified. No portal submission or GitHub PR was sent.

## Release blocker (single metadata field)

- **`packet/pins.json` sets `"problem": "1"` instead of `"problem": "2"`.**
  - S65 is a **Problem 2, partial** submission (`S65-packet-a/packet/pins.json` had `"problem": "2"`, matching [s65/README.md](../../README.md), [R455](../packet-a/README.md), and the essay's `Keywords: [..., Problem 2, ...]`).
  - Cause: `build/claudeM5_seal.py` line 16 defaults `problem` to `'1'` when the fourth CLI argument is omitted (`Usage: claudeM5_seal.py PACKET_ROOT KIT_COMMIT [SUPERSEDES|-] [PROBLEM]`), and the comment in `build/assemble.sh` omits `- 2`.
  - Impact: `packet/post.wl` reads `"problem" -> pins["problem"]` directly and sends it to the Wolfram portal API, and its dry-run output does not print `problem`, so `post.sh dry` passed silently. Running `post.sh post` on `S65-packet-b.zip` as sealed would file S65 under **Problem 1**.
  - **Repair for packet c:** No Lean file, no kit patch, no prose file, and no notebook rebuild is needed. Copy the unpacked `S65-packet-b` tree to `S65-packet-c` and re-seal with `- 2`:
    ```sh
    python3 -I research/phase2/revisions/claudeM5_seal.py \
      OUT_ROOT/S65-packet-c 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 2
    ```
    Then confirm `"problem": "2"` in `S65-packet-c/packet/pins.json` and re-verify `SHA256SUMS` and `post.sh dry`. Because no other file changes, packet c only needs a quick digest and `pins.json` check before posting on the owner's word.

Non-blocking side notes (no reseal needed for these):
- `lean/README.md` in `s65-kit.patch` has date `2026-12-26` (same as the previous catalogue row; `essay-draft.md` has `2026-12-27`), and its row length is `1,541` chars (`1,561` chars with a 19-char `R30-...` ID, well within `1,900`).
- Outside S65, adding `Print["problem: " <> pins["problem"] <> ", claim: " <> pins["claim"]];` to `tools/portal/post.wl` would make `post.sh dry` surface wrong problem numbers automatically on future packets.

## Carrying read of R455 corrections and M373 changes

All four correction items from [R455](../packet-a/README.md) and all [M373](../../README.md) additions were read across `s65-kit.patch`, `Rule30Submission.lean`, `essay-draft.md` / `essay.md`, `abstract.txt`, `pr-body.md`, and `SameStatements.lean`:

1. **R455 #1 (left column of periodic pair black at least once):** Present and accurate in `abstract.txt`, `essay-draft.md`, `Rule30BulkLowerDensity.lean`, `lean/README.md`, and `pr-body.md`.
2. **R455 #2 (periodic columns `3/(P+3)` vs settled strip `3/(P+4)` finite estimate):** Clearly separated across all five documents, noting the bounded width of a fixed-period strip and that boundary terms exceed area for the shortest periods.
3. **R455 #3 (lower limit as both `K` and `N` grow; padded hypotheses and extra tick `S+N`):** Explicitly stated in `abstract.txt`, `essay-draft.md`, `Rule30BulkLowerDensity.lean`, `lean/README.md`, and `pr-body.md`, including the `O(K+N)` trimming remark.
4. **R455 #4 (smaller edits):** `altZ` stays fixed; white runs of length `k >= 2` turn black at both ends while singletons stay white and may merge; `q_r` is zero for nonpositive lengths; black-mass exponent `log_2 3 - 2` (`≈ -0.415`); ring scan covers nonzero cycles of widths 3–15 without claiming width 25 is minimal from the scan alone; explicit improvements for six and eight without claiming strictness for all `r`; caps 8 and 9 noted open.
5. **R455 kit reuse and M373 edits:**
   - Reuses `Rule30PaddedWords.encAt_unique` (kit PR #531, credited to Krzysztof Woś with Gemini; `Rule30ParametricStripCertificates.unique_word` stays private), `Rule30AntitheticGreenAndTauberian.spin_step` and `spinValP2`, `Rule30MultiStrainHealing.altZ`, and `Rule30PeriodTwoLadder.sumBelow`; opens only four helpers (`score_congr`, `score_append`, `pooled_append`, `score_upper`) in `Rule30BulkStationaryDensity.lean` without altering any statement or proof.
   - Headlines `altZ_no_two_whites` and `altZ_attains` match `Rule30MultiStrainHealing.altZ`, `headlines.txt`, `SameStatements.lean`, and `essay.nb`.
   - The `L >= 2^31` black-mass crossover claim in `essay-draft.md` is exact: at `L = 2^30`, `3^30 / (3^9 * 2^30 * (2^31 + 1)) ≈ 4.536e-9 < 3 / (2^29 + 4) ≈ 5.588e-9`; at `L = 2^31`, `3^31 / (3^9 * 2^31 * (2^32 + 1)) ≈ 3.402e-9 > 3 / (2^30 + 4) ≈ 2.794e-9`.
   - The `Rule30PeriodTwoNoFloor` citation (ring of 14 cells with one black cell in one row, `c14_ring` / `weight_row14`) matches the kit module.
   - `Rule30BulkLowerDensity.lean` is `1,763` lines, max line `104` (`<= 104`), `0` bold markers, `0` internal references, and `23` public declarations (`18` headlines, `NoWhiteRun`, `NoWhiteRunOn`, `wave25Row`, `ether7Row`, `ring23Row`).

## Independent checks

[Digests](packet-b.sha256) match M373; all `36/36` entries in `SHA256SUMS` pass; privacy scan across the unpacked archive is clean (`0` hits). Full transcripts are in [checks.txt](checks.txt).

| Check | Result |
|---|---|
| `portal_form.py` reproduction | Exact byte-for-byte match (`8195f485...`, 3,950 lines, 176,654 bytes, 0 quotes, 0 backslashes, 197 carried decls from 9 modules) |
| Portal source at `5fb5915` (Lean 4.35, `-DwarningAsError=true`) | Compiles cleanly; `Check.lean` **pass 18/18** (`1,195` constants, `newAxioms []`, standard axioms only) |
| Portal `leanchecker`, negative control, deep scans, closure | `leanchecker` exit 0; missing-name control `fail`; 8192/6144/4096 KB scans `0 rejected`; closure `0` outside `Init`/`Std`/`Lean`/`Ruliology` |
| Kit patch on clean `9e92729` (`-DwarningAsError=true`) | Clean `git apply`; `Rule30BulkLowerDensity` builds in `7.80 s` (`1.94 GB` peak RSS); `Rule30BulkStationaryDensity` builds cleanly |
| Kit `Check.lean`, `leanchecker`, `KitScope` | `Rule30BulkLowerDensity` **18/18** (`497` constants, control `fail`, `leanchecker` 0, `KitScope` 35/497 generated only); `Rule30BulkStationaryDensity` **13/13** (`84` constants, control `fail`, `leanchecker` 0) |
| `SameStatements.lean` vs M368 cut (`-DwarningAsError=true`) | Exit 0, all 17 examples verified by definitional equality |
| Portal-vs-kit fidelity (`fidelity.lean` + `fid_compare.py`) | `1,195` portal / `903` kit rows: all `288` non-auxiliary declarations agree on types and references (exact match to `receipts/fidelity.txt`) |
| Sealed `essay.nb` (`checkNotebook`) | All gates pass (`602,978` bytes, iconized, embedded source & abstract match, `11` outputs, `0` messages, `0` failed, `kernelcheck_ok`, `0` local paths); all 18 headlines in `Out[9]`/`Out[10]`; all 8 reference items and 7 URLs intact |
| Fresh notebook rebuild (`UseCache -> False`, 29.7 s) | All gates pass; Outputs 1–7, 9, 10 exact byte match; Outputs 8 & 11 fresh `LeanEnvironment`/`Success` summaries |
| Independent `finite.py` on `S65-packet-b.zip` | All 4 waves, `249/190` (`no 6`), `4,040/3,077` (`no 8`), ring minima 3–15, and periodic-pair densities `P=1..8` verified |
| `post.sh dry` | Digests, cloud connection, verifier commit `5fb5915` verified (`DRY RUN: nothing sent`; does not display `pins["problem"]`) |

## Novelty check

Checked at `2026-12-27 16:28 UTC`: verifier still at `5fb5915` (`Lean 4.35.0`, `rule30-verifier:18`), live portal at `755` entries, and `15` open PRs on `WolframInstitute/Rule30PrizeKit`. All five cited `R30-...` portal entries exist and are `Lean Verified`. None of the live entries or open PRs overlap S65's bulk lower density bounds (`3/(r+4)`, `12/25`, `13/28`, `patch_bound`, `bulk_lower_of_black_mass`, periodic columns, or settled strips).
