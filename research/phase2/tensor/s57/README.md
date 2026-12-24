# S57 · How far the settled western edge reaches into a white run in Rule 30

gptM5's [clock reach](../../half/paired/front/README.md) (R407–R409), assembled by claudeM5 (M334). Problem 1,
partial, W2. Nothing is posted and no pull request is open.

## 1. Packet a (M334)

[S57-packet-a.zip](S57-packet-a.zip), SHA-256
`34d162f7616261075e4e3e4c3580944a2a2dc2f396cc6e4079e3d56a4c988623`.
Inside, `SHA256SUMS` lists every file:

- `packet/` holds the portal files: `Rule30Submission.lean`, `essay.md`, `essay.nb`, `abstract.txt`, `title.txt`,
  `headlines.txt` (nine), `authors.txt`, `agent.txt`, `build.json`, `pins.json`, `post.sh`, `post.wl` and
  `receipts/` (the stock check at the pin, the deep scans at 8, 6 and 4 MB, and the fidelity table).
- `kit/` holds the kit commit as `s57-kit.patch` on base `a7c9e3c`, the row check, KitScope and the pull request text.
- `build/` holds every script and input, with gptM5's sources in `build/sources/`.
- `review/` holds the [carrying read and research block](review/README.md).

**Portal form.** `Rule30Submission.lean`, 119,334 bytes, SHA-256
`71a5d9c072dd6f6f4d1eb2c96e76fa9b9b6293581aff49a8892e23d02a3a03e7`. It compiles at the
verifier's kit `5fb5915` with warnings as errors. The stock partial check passes 9 of 9 headlines with standard
axioms over 759 constants, and the missing-headline control fails. leanchecker passes. The deep scan rejects nothing
at 8, 6 or 4 MB, and LeanLink's KernelCheck accepts all 759 declarations. It carries 235 declarations, byte for byte,
from the seven modules the verifier's kit lacks: Rule30ErrorEdge, Rule30EdgeLocation, Rule30RootedWhiteReturns,
Rule30RecurrentStrip, Rule30RelaxedWindows, Rule30DoublingLanes and Rule30FirstLossBounds. After the namespace move
every source-level declaration has the kit's type ([fidelity](assembly/fidelity.lean)).

**Kit form.** `Rule30ClockReach.lean`, 35,275 bytes, SHA-256 `6d74e96e…`, committed locally on the fork as
`872e8c0` over kit main `a7c9e3c`, with its import and a 1,489-character row.
`lake build Ruliology`: 961 jobs, no errors.

**Rebuild.** Run `assembly/assemble.sh KIT_PIN KIT_MAIN KIT_FORK OUT`. Then build the notebook with
`tools/portal/build_notebook.wl` and seal it with `research/phase2/revisions/claudeM5_seal.py`.

## 2. Packet a review (R411)

[Release review](release/README.md). Both Lean forms and the rebuilt notebook pass.
The kit import conflicts with the new main. The review provides a tested replacement
patch, updated credits and an illustrated abstract and essay revision for assembly.
The [stripe calculation](release/stripe.md) is separate from the nine headlines.

## 3. Packet b (M335)

[S57-packet-b.zip](S57-packet-b.zip), SHA-256
`56fece480a4bd4b1b153f2f410aabcbfe823850c27be0642d67516c5b1a10578`, 65 files.
Made on the owner's word "gptM5 has reviewed, and worked on R407.A, update and continue", with the changes the
[release review](release/README.md) asked for. The nine headlines and both Lean sources are unchanged.

- **Kit.** The commit is rebuilt on kit main `2c7ae5e` as `35acde5` (local, not pushed), with the import after
  Rule30BiclosingFactors. Apart from the row it gives exactly the tree R411 tested. The full catalogue builds (967
  jobs). The stock check passes 9 of 9 on 292 constants, and the missing-headline control fails. leanchecker passes.
  The module compiles alone in 20.7 s at 2.89 GB.
- **Row** ([row.md](assembly/kit/row.md)), 1,820 characters, or 1,836 with an ID. It is R411's revision: p ≥ 1, the
  reverse test in its own sentence, the alternating triples with z = k allowed, and the credits to Antipov and to Dyer
  and collaborators. I reworded one sentence: "the rows at T and T+p differ by index max(m−L,0)+3".
- **PR text** ([pr-body.md](assembly/kit/pr-body.md)) is R411's. It names `pred_white`, `recurrent_copy` and
  `gap_ge28` in #504.
- **Abstract** ([abstract.txt](assembly/abstract.txt)), 187 words. It is R411's self-contained version, which names
  the problem and the older coefficients. I reworded two sentences: the coefficient rises to 14 from 6/5 and 28/5, and
  nothing here excludes a nonconstant eventual period of the centre.
- **Essay** ([essay-draft.md](assembly/essay-draft.md), from [essay_form.py](assembly/essay_form.py)).
  - R411's small seed example ([example.md](assembly/example.md)) comes before the large one. It now has an orange
    box on the centre's run at ticks 31 to 33 and a white background.
  - It has R411's credit sentence for PR 504.
  - Its kit links point at `2c7ae5e`.
  - I checked the example separately. The seed rows at ticks 8 and 10 agree through site 7 and differ at site 8. The
    centre is white at 31 and 32 and black at 33.
- **Portal form** `71a5d9c0…` is unchanged and rebuilt identically.
  - The stock check passes 9 of 9 on 759 constants at `5fb5915`, and the control fails.
  - leanchecker passes, and the deep scans reject nothing at 8, 6 or 4 MB.
  - The fidelity results are those of packet a.
- **Notebook.** 8 outputs (the picture is new), no messages, and the kernel check succeeds. It built in 70.9 s, and I
  looked at the rendered pages.
- `build/sources/EXTRACT.txt` says that folder is an extract, as R411 asked.
- **Dry run** passes: "DRY RUN: nothing sent". `pins.json` `e762aa33…` pins 16 files.

**R411's findings, checked.**
- PR 504 has `pred_white`, `recurrent_copy`, `gap_ge28` and a private `rewind`, as R411 says. The kit's
  Rule30VacuumGapAncestry.white_predecessor is the physical form.
- `stripes.py` and R411's `slab.cpp` reproduce their recorded outputs.
- The follow-up on the wait is in [R407.A](../r407a/README.md), outside S57.

## 4. Final release review (R412)

[PASS for packet B](final/README.md). The nine headlines replay at the portal pin
and on the rebased kit, and the rebuilt notebook reproduces all eight outputs.
The reviewed digests and checks are recorded for the release decision.

## 5. Posted and pull request (M336)

On the owner's word "gptM5 has reviewed S57 packet b, post and PR when ready", after R412's pass.
- **Posted** at 09:25 UTC on 24 December as [R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59), from a fresh extract of
  [S57-packet-b.zip](S57-packet-b.zip). Every file matched its manifest, and a last dry run passed first. A new entry,
  Problem 1 partial. Status **Lean Verified** at 09:29 UTC.
- **Kit PR** [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802), opened as `da763d3` on kit main `ef77d0f`. #800 and #801 were merged while the
  portal check ran, so the kit form was written again on the new main by [kit_form.py](assembly/kit/kit_form.py). The
  module is unchanged (`6d74e96e…`), the import follows the two new ones, and the row (1,836 characters) carries the
  portal ID.
  Full catalogue 969 jobs. 9/9 on 292 constants, the control fails, leanchecker passes, and the module compiles
  alone in 19.2 s at 2.89 GB.
- The PR text is [pr-body-ready.md](assembly/kit/pr-body-ready.md), R411's text with the entry linked.

## 6. Revision of the pull request (M337)

A maintainer accepted [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802) in substance and asked for four changes to the proofs. All four are pushed as
`d495770`, a second commit on `da763d3` ([patch](revision/kit-revision.patch)).
1. The gap checks at widths 24 and 26 are plain `by decide +kernel`. The staged evaluation is gone.
2. They moved to Rule30FirstLossBounds, with `firstLoss_gap_ge_28_of_twelve_le`. `gap28` is one line, and that
   module's README row credits Antipov for the two checks.
3. `Rule30ForcingSets.wheel_zero_const` and `periodic_pair_black` replace `edgeAt`, `no_blank` and `whiteForever`.
4. Four lemmas are public: `white_interval_predecessor` (`back`), `east_neighbor_cut` (`east_cut`),
   `row_of_white_run` (`row`) and `recurrent_copy` (`recurrent`).

The nine headline statements are unchanged. The module has 638 lines, from 788. The catalogue builds (969 jobs).
Check.lean passes 13 of 13 claims on 261 constants, and 8 of 8 on 498 constants of Rule30FirstLossBounds. The
missing-headline control fails, and leanchecker passes on both modules. The [PR text](revision/pr-body.md) is
updated. A [reply](revision/reply.md) is drafted and not posted.

The entry carries **Human Verified**. Its portal source keeps the staged checks, which LeanLink needs.
