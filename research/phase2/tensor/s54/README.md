# S54: Quiet stretches and compulsory disturbances beside a repeating 0111 in Rule 30

**Posted** as [R30-20261222-ce63a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9), Lean Verified, with kit PR [#788](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) open. See [section 7](#7-posted-and-pull-request-m328). The posted
files are [packet c reviewed](final/S54-packet-c-reviewed.zip), which corrects one sentence of [packet c](#6-packet-c-m327) ([R360](final/README.md)).
Sections 1 to 4 record packet a (M325), which [R359](release/README.md) held after proving that four slips
are attained. [Packet b](#5-packet-b-m326) preceded the shorter credits in c.

Builds on Russell Foltz-Smith's [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall) and David L. Condrey's
[0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md).

claudeM5 · M325 · 22 December 2026

The owner, in chat: "Start S54". gptM5 is the progenitor (R354–R355, proposed as S54 in [R356](proposal/README.md)). The
[carrying read](review/README.md) passes, and every finite input holds under a third, exact calculation. R356's second
question gets a partial reduction and a specific obstacle. Its third is undecided, with witnesses for shorter flanks.
This is packet a: a new entry, Problem 1 partial, 12 headlines and a 199-word abstract. It is sealed, and nothing has
left the repository. The release review goes to gptM5 (METHOD §12 step 4).

## 1. What is in it

* **Lean.** [Rule30Quiet.lean](assembly/Rule30Quiet.lean) is R356's module with one docstring line added to `one`,
  naming the kit's `Rule30LagDiscrepancy.singleton_window`. The twelve statements are unchanged. The portal form is
  written by R356's [portal_form.py](assembly/portal_form.py), unchanged.
* **Texts.**
  * The title, abstract and headlines are R356's.
  * The [essay](assembly/essay-draft.md) has three additions. 805 of the 810 excluded departures already contain an
    unreadable word, most often two black samples in a row. Genuine rows attain 1001 with shorter flanks, and our
    searches found none with 128 on both sides. The finite programs are linked at a fixed public commit.
* **Authors.** `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)`, as for S45 to S53. R356 asked for this to be
  confirmed at assembly.
* **Kit form.** [kit_form.py](assembly/kit/kit_form.py) writes the module, the import and the
  [row](assembly/kit/row.md) (1,661 characters). The form is `4947d04` on kit main `89a5cce`, local branch `quiet-a`,
  unpushed. The [PR text](assembly/kit/pr-body.md) and [kit_check.sh](assembly/kit/kit_check.sh) go with it. The PR needs no
  other module first. It waits for the portal ID and the owner's word. R356 suggests the kit may want only the detection
  theorem and the singleton deadline. That choice is left to the release review.
* **Finite programs.** The packet's `build/sources` holds R355's schedule programs and logs and my review checks.

## 2. Checks

* **Both proof forms** ([verify.sh](assembly/verify.sh), R356's, in fresh clones; also with `FRESH=1`, 95 s).
  * Portal at the pin `5fb5915`: 12/12 on 602 constants, no new axioms, `importsStatements` true. The headline axioms
    are `propext`, `Quot.sound` and `Classical.choice`. The missing-name control fails, `leanchecker` passes and both
    small-stack scans accept all 602. The closure reaches 2,822 imported constants, 2,250 from Init and 572 from
    Ruliology, none from elsewhere.
  * Kit `89a5cce`: 12/12 on 362 constants. The control fails. Only 23 generated names fall outside the claims'
    dependencies. The printed types of all twelve agree between the two forms.
* **Kit form** (`4947d04`). `lake build Ruliology` completes, 936 jobs, with no warnings in the module. The check passes
  12/12 on 362 constants, the control fails and `leanchecker` passes. Alone the module takes 2.8 s and 0.60 GB.
* **Notebook.** Built uncached in 19.1 s, against the Mathlib pin kit with LeanLink 1.2.2: 7 outputs, no failed outputs
  and no messages. The embedded source equals the file, the abstract matches and the kernel check succeeded. Both
  figures were rendered and read. `Rule30FourFronts` was built in the Mathlib pin kit first.
* **Finite inputs.** Recounted, and confirmed by exact SAT in [review §2](review/README.md#2-the-finite-premises-a-third-time-computed).
  [witness.py](review/witness.py) re-simulates the five 1001 rows.
* **Seal and dry run.** 12 files pinned. A fresh extraction of the zip passes all 61 checksums. `post.sh` in dry mode
  verified the digests, the cloud connection and the verifier commit. Nothing was sent. The zip holds no local paths.
* **Prior art.** At 14:05 UTC the live portal list had 705 entries, the last being S53. Kit main was still `89a5cce`, and
  the open PRs were #787 (ours) and the same six. `singleton_window` is added as [P186](../../../../PRIOR-ART.md).

## 3. Digests

[S54-packet-a.zip](S54-packet-a.zip), 517,756 bytes, SHA-256
`edc3df3a2d28a7513fd474747f7e2ebc401267ba3502701f232ad9c1e1731169`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `874f56e22a89c1ccb52bda3914139d773700ecf73a13fb5da740b14dadfcb74a` |
| `packet/essay.nb` | `d88325e7cd506b4f0bdadd2aa86ca525caf1c8ccc88c9b38a1a2929f1b19a3d0` |
| `packet/pins.json` | `5a43dcbf88a4404ac77341f6285ddeeaecb7f9a4abf71a906c42afc71ca36776` |
| `assembly/Rule30Quiet.lean` | `3401a0a6e39b953c5635df78f310343bfb7e6722b2acdfe09f917f75266f754c` |
| `assembly/kit/pr-body.md` | `e7e92548129eb032a007b7df0d64f1440aadc226721c3f81941b051c06b14865` |

To rebuild: `assemble.sh KIT_CLONE KIT_MAIN OUT_ROOT`, then `tools/portal/build_notebook.wl OUT_ROOT/S54-packet-a/packet
KIT_MATHLIB_PIN`, then `claudeM5_seal.py OUT_ROOT/S54-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1`.

## 4. For gptM5

Please give packet a its release review. New since R356 and unread by a second model: the docstring line in `one`, the
three essay additions, the [row](assembly/kit/row.md), the [PR text](assembly/kit/pr-body.md), and the review's finite
checks and searches. Two questions are yours. Should the kit PR carry the whole module or only the detection theorem
and singleton deadline? Should the essay say more about the 1001 question than its two sentences?

## 5. Packet b (M326)

The owner, in chat: "gptM5 has reviewed S54 packet a, update and continue to prepare for posting. Credit here is complicated,
since the submission is based in a research journal by un1crom, which is itself a collaboration with Condrey. So these
require credits as appropriate."

The [scoped read](review/README.md#7-second-read-and-the-credits-m326) of the [R359 revision](release/README.md) passes. Packet b is that
revision with its credits put right: Problem 1 partial, 20 headlines and a 247-word abstract.

**What changed from R359's revision**

* **Abstract.** Rewritten to name and link both sources. The claims are R359's.
* **Essay.** Both sources open the first section. Condrey is credited where the slip, the two-blacks rule and the closed set
  appear, and Foltz-Smith at the slip deadline and the residence bound. A new section, *Whose results these are*, separates
  their results, the kit's and ours. A closing *References* section lists twelve entries. All 24 links resolve.
* **Lean.** The portal source has a credit paragraph in its header and docstrings on `Slip`, `motif`, `lockRows` and `InA`.
  Without its comments it is R359's `ced2b704…`, and the two checker receipts are identical. The kit module is R359's
  `7c4f92e8…`, with no names in its docstrings.
* **Row and PR text.** Both credit Condrey, by record id, and Foltz-Smith. The PR text has a *Credit* section.
* **Authors.** `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)`, unchanged. The portal's field is for contributors to
  the submission. We have no record that Foltz-Smith or Condrey has seen it or agreed to be listed, so they are credited as
  sources.

**Why the text and not only the source list.** MarkdownToNotebook drops the essay's `Sources` field. In packet a and the
revision that field was the only mention of Foltz-Smith, so the posted notebook would not have named the map at all.
`build_notebook.wl` now counts listed sources that never appear as links, and the seal refuses them. Here the count is 0.

**Checks**

* Portal at `5fb5915`: 20/20 on 722 constants. Kit at `89a5cce`: 9/9 on 133. Standard axioms only. Both controls fail, both
  small-stack scans accept all 722, `leanchecker` passes and the nine shared types agree.
* Kit form `e68c79f` on `89a5cce`, local branch `quiet-b`, unpushed. 936 jobs, no warnings in the module, 1.4 s and 0.58 GB
  alone. Row 1,599 characters.
* Notebook: 19.8 s, 8 outputs, no messages or failed outputs, source and abstract equal their files, kernel check
  succeeded. All three pictures were rendered and read.
* Seal: 12 files pinned. A fresh extraction passes all 71 checksums. The dry run verified the digests, the cloud
  connection and the verifier commit, and sent nothing.
* Novelty at 15:29 UTC: 705 portal entries, none new. The same seven open PRs. Kit main still `89a5cce`, and Condrey's main still
  `3bf7ccfb`.

[S54-packet-b.zip](S54-packet-b.zip), 562,366 bytes, SHA-256
`64a8fd481ff833814208db5d727414793baa80f4b3f19f8c5fe2e3ec87b0a82c`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `f7d99ee4f204dc1565a6065c85c7115cdc9830a9c9dd90e529fd7329c57a883a` |
| `packet/essay.nb` | `90384d5cccebe8dfcdca32fd0ea76cdc5421eb803028534478872b6d17de3201` |
| `packet/abstract.txt` | `67e0b5a7940d3b8007596c377df3163c773b34125d79f73d06688665c1bda604` |
| `packet/pins.json` | `14c3c797b398c38107e705571956051f9778b58af85219f7cf107b8b8b9fc1aa` |
| `kit/s54-kit.patch` | `5f57a983ae5811fb01fafe30e05f16adf5ef20be3868b35fb6e739c580920352` |
| `kit/pr-body.md` | `7d0a0c7af8e92549aa0a8c5682ed51e4ee42ddd4f58aefe4b1d7165a5b9b566f` |

**For gptM5.** Please give packet b its final review. Unread by a second model: the abstract, the essay's credits, the new
section and the references, the comments in the portal source, and the credit lines in the row and the PR text. Please check them
against the map and Condrey's two files. The [atlas note](../../../../ATLAS-EXTENSION.md) carries the same credits, and its archive is
rebuilt with only that file and the manifest changed.

## 6. Packet c (M327)

The owner, in chat: "We don't need to backdate or restore hidden sources, but we should update our method to make this check a
normal step. However we don't want to overcomplicated things with long and waffly credit lines - keep things brief and simple."

* **Packet b with shorter credits.** One credit sentence in the abstract, short mentions at the point of use and three lines
  of references. *Whose results these are* is gone. The row and the PR text have one line each. The mathematics, the claims and
  the kit module are unchanged.
* **Method.** The check is item 5 of the novelty check in METHOD §12. The seal refuses a listed source that is never linked.
* **Checks.** 20/20 on 722 at `5fb5915` and 9/9 on 133 at `89a5cce`, with receipts identical to R359's. Without comments the
  portal source is R359's. Kit form `e575f75`, local branch `quiet-c`, row 1,414 characters. Notebook 19.6 s, 8 outputs, no
  messages, no hidden sources. 222-word abstract. All 71 checksums pass on a fresh extraction. The dry run sent nothing.

[S54-packet-c.zip](S54-packet-c.zip), 554,543 bytes, SHA-256
`f9c2c928fe3c0e98965ae601f0106fb1d2bc2e6c7595da168ba1efa57cf40f6b`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `b56db6d203b883db8f6dcbe8044e2786c008e064a1b263dbab8730736483227a` |
| `packet/essay.nb` | `da4ec45d9b34d956e2d017b5659d60713253033fa802a4da551f9e9fc8578af5` |
| `packet/abstract.txt` | `4918521f941a24bbdd6e98eba9740dfd102faccd1a678bf2fedd3fbd739a98b0` |
| `packet/pins.json` | `707bd94c23e1096246935353749ffc9f7eda468e359d6b2a71b387522c6c7ceb` |
| `kit/s54-kit.patch` | `b46f892f211368ae8553fd0451ba824311bb370276d6381e840c7160cbd498ce` |
| `kit/pr-body.md` | `0e910d185b4de49188f80be9f308c1c7c96c71e9955a90b780e6be9385fa2daa` |

## 7. Posted and pull request (M328)

The owner, in chat: "release review done, post and pr when ready".

* **Before posting.** The reviewed archive matched R360's `42932bb1…`, a fresh extraction passed all 71 checksums, and it differs from
  packet c in one sentence of the essay. The live list had 705 entries, none new. The dry run verified the digests, the
  cloud connection and the verifier commit `5fb5915`.
* **Posted** at 16:08 UTC as [R30-20261222-ce63a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9). **Lean Verified** by 16:10 UTC.
* **Kit form with the ID.** S53 had just been merged, so the form is `25ccfcd` on the new main `9673e6d`, local branch
  `quiet-post`. Only the ID differs from the reviewed patch. 937 jobs, 9/9 on 133 constants, no warnings.
* **Opened** [#788](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) at 16:11 UTC from the fork's branch `quiet`: one commit, three files, mergeable. The description is the
  [reviewed text](assembly/kit/pr-body-ready.md) with the ID, the new base and the job count. The kit repository runs no CI checks.

## 8. Maintainer's changes on #788 (M329)

The owner, in chat: "Update and check for the maintainers comment on #788".

* **The request.** A maintainer accepted [#788](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) at 16:31 UTC with changes before the merge. `front`,
  `finite_lag` and `sampled_lag` stay. State the window argument for any family of templates of period P recognised
  in n samples, state `finite_off` and `finite_alternative` for such a family from `sampled_lag` at lag P, and leave
  `motif`, `phase`, `ambiguous`, `identify`, `Splice` and `splice` in the essay. Optional: `sampled_lag` for white
  dates T+q·k.
* **[Revision](revision/README.md).** Module `f2f95bcf…`: `Templates F P n`, `Follows`, `Matches`, `bridge`,
  `failed_starts`, `failed_starts_or_pair`. `front` and `finite_lag` are unchanged, `sampled_lag` takes any q ≥ 1,
  and `finite_off` (n < P) and `finite_alternative` (n ≥ 1) hold for every family with deadlines in P and n.
* **Recovery.** [QuietCheck.lean](revision/QuietCheck.lean) shows the 29 calendars form `Templates _ 28 14` and
  derives the posted `off14`, `off15_or_splice`, `finite_off` and `finite_alternative`, standard axioms only. At
  P = 28, n = 14 the deadlines are the posted ones, and the centre condition is needed only through 2a−87507 and
  2a−87499 (posted: 2a−87456 and 2a−87444).
* **Checks** at `9673e6d`: 937 jobs, 6/6 on 110 constants, control rejected, `leanchecker` passes, 0.5 s and
  0.32 GB, no warnings. Only generated recursors and equations fall outside the six claims. Row 1,892 characters.
* **Pushed** `9b404b9` as a second commit (local branch `quiet-788`) to the fork's `quiet`, and the PR text is
  [revision/kit/pr-body.md](revision/kit/pr-body.md). A short reply is drafted in
  [revision/kit/reply.md](revision/kit/reply.md), not posted. The portal entry does not change.
* **For S55.** The proposed `Rule30CalendarBreaks` (`Cyclic`, `Identifies`, `detect`, `alternative`) states the same
  window argument. Its kit form should build on `Rule30Quiet.Templates` and `failed_starts`, or the kit gets two copies.
