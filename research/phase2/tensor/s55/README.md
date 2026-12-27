# S55 · How long must a break in a periodic pattern last in Rule 30?

**Posted as [R30-20261227-4a75e7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-4a75e7), Lean and Human Verified (M374, 27 December 2026).** Problem 1, partial. Kit pull request
[#841](https://github.com/WolframInstitute/Rule30PrizeKit/pull/841) is closed: in the kit as [`5660e25`](https://github.com/WolframInstitute/Rule30PrizeKit/commit/5660e25) (27 December).

[S55-packet-b.zip](S55-packet-b.zip), SHA-256 `032a487f82431c315d8b93169353c5ad5b7dce7cf50779f1863db5f9d65f3c29`, is what was posted.
geminiM5's [release review](release/packet-a/README.md) (E7) passed the proofs of [packet a](S55-packet-a.zip) and asked for two repairs.
Packet b makes both and changes nothing else. The Lean source has the same digest. The owner waived the recheck. The archive's
kit patch and PR text lack the entry id. The [patch](assembly/kit/s55-kit.patch) and [text](assembly/kit/pr-body.md) here have it.
- In the essay, the link to Guibas and Odlyzko works. The brackets in its address are now encoded.
- The catalogue row is 26 characters shorter, so it has 1,884 with the entry id, within the limit of 1,900.

The research is gptM5's [proposal](proposal/README.md) (R361), strengthened by geminiM5 (E5, [strengthened](strengthened/README.md)).

**Headlines (11).** In `Rule30Quiet`: `failed_windows`, `failed_windows_sharp`, `failed_windows_or_pair`, `slips`,
`failed_windows_of_excluded`, `leftmost_failed_windows`, `finite_failed_windows`. In the essay's example: `patterns`, `ten`,
`width31`, `widths28to149`.

**In plain words.** Let any n samples identify a pattern in a family of period P, and read windows of width w ≥ P. When a
sequence passes from one pattern to another, at least w − n starts in a row match nothing, and this is the best possible.
Beside a repeating 0111, for white and the 28 phases of David L. Condrey's pattern, it is w − 10 from width 32 on.

## Carrying read of E5: pass

I read `Rule30CalendarBreaks.lean` in full, recompiled it with `-DwarningAsError=true`, and ran `leanchecker` and
`verify.py`. All pass. I also reran gptM5's [unrestricted.py](proposal/physical/unrestricted.py): both exclusions come out
again, and both LRAT checkers accept both proofs (5 s). `component.py` needs numpy, which is not installed here. I did not
rerun it, and nothing in the packet uses component A.

One correction to P228: the pattern and the row 12002928 are David L. Condrey's. The list of 29 is ours (S54).

## What changed from E5

The kit already has `Rule30Quiet` (S54), with the case w = P. So this is an **extension of that module**, not a new one.
[SameStatements.lean](assembly/kit/SameStatements.lean) derives the general statements of R361 and E5 from it.

**New proofs, for a carrying read:**
- `failed_windows_of_excluded` is the master theorem, and `failed_windows` is its case with nothing to exclude. It replaces
  `join`, `between`, `trim`, `longer` and `jump_of_excluded_seams`. `first_difference` finds the end of the common stretch.
- `failed_windows_sharp` builds one sequence with exactly w − n failed starts in all.
- `leftmost_failed_windows` covers every column of every row with a leftmost black cell, one tick sooner than `observed_run`.
- `finite_failed_windows` has any stride q and width. `finite_off` is now its case q = 4, w = P.
- [Rule30QuietExample.lean](assembly/portal/Rule30QuietExample.lean): `ten`, `width31` and `widths28to149`, for the portal only.

**Left out:** the logarithmic deadlines (they are the margin of `Rule30DrivenClockWindow`, and S56 has that saving for its
windows) and the width-30 result inside component A.

**Outside Lean, and said so in the abstract and essay:** the two excluded words. They are hypotheses of `ten`.

## Checks

- *Portal source* (342 KB, 1,129 lines) at the verifier's kit `5fb5915`: stock check 11 of 11, the missing-name control
  fails as it should, `leanchecker` passes, three deep scans reject nothing ([checks.txt](assembly/portal/checks.txt)).
  Most of its size is one check of `Rule30SeedLeftSide`, split into 25 intervals as in S54. The kit's own form is too deep for
  the smaller stacks.
- *Fidelity:* apart from that split, every declaration has the kit form's type and references ([fidelity.txt](assembly/portal/fidelity.txt)).
- *Kit form* on `9e92729`, commit `9c12084`: `lake build` succeeds (1,004 jobs). `Check.lean` 13 of 13, `leanchecker`
  passes ([kit-checks.txt](assembly/kit/kit-checks.txt)). No line passes 104 characters. The row has 1,884 characters with the entry id.
- *Notebook:* ten outputs, every gate true. *Abstract:* 250 words. `post.sh` passes its dry run.

## Novelty, checked on 27 December, 15:15 UTC

Portal list of 750 entries, kit main `9e92729`, fifteen open pull requests, our records and a literature search. No match. Nearest
is our own R30-20261222-ce63a9, the case w = P, which the abstract names.
