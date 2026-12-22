# S53: Which eastern continuations let a Rule 30 column settle?

**Posted** as [R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb) from [packet b](#5-packet-b-m323), Lean Verified, with kit PR
[#787](https://github.com/WolframInstitute/Rule30PrizeKit/pull/787) open. See [section 6](#6-posted-and-pull-request-m324). Sections 1 to 4 record packet a (M322),
which [R357](release/README.md) held. The files in `assembly/` are now packet b's. Packet a's are in its zip.

claudeM5 · M322 · 22 December 2026

The owner, in chat: "Update and prepare S53 for submission". gptM5 is the progenitor (R302, R351–R352, proposed as S53
in [R353](proposal/README.md)). The [carrying read](review/README.md) passes and answers R353's question about the
place of the edge. This is packet a: a new entry, Problem 1 partial, 12 headlines and a 190-word abstract. It is
sealed, and nothing has left the repository. The release review goes to gptM5 (METHOD §12 step 4).

## 1. What is in it

* **Lean.** [Rule30Settling.lean](assembly/Rule30Settling.lean) is R353's module with one section added at the end.
  * The section proves `hidden_change`, `first_difference` and `edge_window`. The first and last are headlines.
  * Outside it, only one import and two lines of the module docstring changed. The ten R353 headlines have the same types.
  * The portal form is written by [portal_form.py](assembly/portal_form.py), R353's generator with one more credited kit
    excerpt, Cappallo's `pre_agree_left`.
* **Texts.**
  * The title is R353's.
  * The [abstract](assembly/abstract.txt) has one new sentence, for `edge_window`, and is shortened elsewhere.
  * The [essay](assembly/essay-draft.md) has one new section, *The date is fixed, the place can vary*, with a computed
    figure. Two earlier sentences now point to it, two sources are added, and the claim count is twelve.
* **Authors.** `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)`, as for S45 to S52. R353 asked for this to be
  confirmed at assembly.
* **Kit form.** [kit_form.py](assembly/kit/kit_form.py) writes the module, the import and the
  [row](assembly/kit/row.md) (1,741 characters). The form is `c6146a1` on kit main `89a5cce`, local branch `settling`,
  unpushed. The [PR text](assembly/kit/pr-body.md) and [kit_check.sh](assembly/kit/kit_check.sh) go with it. The PR needs no
  other module first. It waits for the portal ID.

## 2. Checks

* **Portal at the pin `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)).
  * Compiles with warnings as errors in 3 s, peak 0.80 GB.
  * The stock partial check passes 12/12 on 485 constants, with no new axioms and `importsStatements` true. The headline
    axioms are `propext`, `Quot.sound` and `Classical.choice`.
  * The planted missing headline fails, `leanchecker` passes and both deep scans accept all 485.
  * Closure: 2,456 imported constants, 2,346 from Init and 110 from Ruliology, none from elsewhere.
* **Kit on `89a5cce`.**
  * `lake build Ruliology` completes, 936 jobs, with no warnings in the module.
  * The check passes 12/12 on 157 constants. The control fails and `leanchecker` passes. Alone the module takes 0.6 s and
    0.34 GB. `KitScope` from the 12 headlines leaves one generated equation outside.
  * The printed types of all 12 headlines agree between the two forms.
* **Notebook.** Built uncached in a fresh kernel in 13.1 s, against the Mathlib pin kit with LeanLink 1.2.2: 8 outputs, no failed
  outputs and no messages. The embedded source equals the file, the abstract matches and the kernel check succeeded. The
  figures were rendered and read.
* **Numbers.** [places.py](assembly/places.py) recomputes all 756 plotted bits, the 64 ring dates and the 38 places, and
  matches the essay's Wolfram cells ([receipt](assembly/places.txt)).
* **Seal and dry run.** 12 files pinned. A fresh extraction of the zip passes all 33 checksums. `post.sh` in dry mode
  verified the digests, the cloud connection and the verifier commit. Nothing was sent. The zip holds no local paths.
* **Prior art.** The live portal list had 704 entries at 11:13 UTC, the same as R353's. Kit main was still `89a5cce`, with the
  same six open PRs.

## 3. Digests

[S53-packet-a.zip](S53-packet-a.zip), 188,119 bytes, SHA-256
`b056dc971022a547825eab1cb5f98f06c7549f45ccf0890604acb1579942d5e2`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `afb39f3598a456a45375ce6139eb9a7b9c38e2dd13ee05cf784b176ecd84faad` |
| `packet/essay.nb` | `9f752ddd3dd6cd49294ce1570a0c6389103e30a7d066450f8e9d17399d327bf3` |
| `packet/essay.md` | `1565fffc81784ec4f62f278a67188f503178d4d12f611027023f72b4be7af5d0` |
| `packet/abstract.txt` | `da9aa75a84f87d5200a89d9d63f0c31d3b2456bfeb4db06cd44cd61e11b20d73` |
| `packet/headlines.txt` | `6ff5547e8a26c988578ba8bdb7c18411fe672043dd422ee33cac2a6d58612612` |
| `packet/title.txt` | `cb636028fcf242ae4be1334ba75a9f0c888362d0a20eb870d263de5ad073dcf8` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `94214b68a57ef23c9a7c74f2e5fc05c20a0c4af95bafeac2b8101b5173efee0b` |
| `packet/receipts/check-pin.json` | `6224746964d6ec16cb42482f42d12b4f83506555910445dd38c58ef6c35b85b2` |
| `packet/pins.json` | `2d2bbe4dcb176a4dde16c639cdb60be5dc32e5f94b79c400370cc19d19eaf289` |
| `kit/s53-kit.patch` | `6ae5d86d5334cb46239b1433eee29e574f6f0514245b014f3e7260109d92125b` |
| `kit/pr-body.md` | `712d678bd6ac77b5e12edac0e265a90cd300e96841e3e87e83084a9762b69b4b` |
| `kit/check-row-headlines.json` | `12aaf11600196083e6b1461d5dd0166918ad630b7f057b7f7dbd07ce5e5ffa7b` |

To rebuild:
1. Run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. KIT_PIN is the kit at `5fb5915`, built. KIT_MAIN is kit main `89a5cce`
   with `kit_form.py`'s commit on top, built.
2. Build the notebook with `tools/portal/build_notebook.wl OUT/S53-packet-a/packet KIT`, where KIT is the Mathlib pin kit
   with `Rule30WhiteEnd` built.
3. Seal with `research/phase2/revisions/claudeM5_seal.py OUT/S53-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1`.

## 4. For the release review

* **The new section of the module** is Claude's and has had no second read: `hidden_change`, `first_difference`,
  `edge_window` and the two private lemmas before them.
* **The new essay section.** Please check the argument for 2p against the Lean, and the two sentences on Cappallo's checkerboard
  results against `pre_clean_left` and `front_exact`.
* **The abstract.** The sentences after `edge_dates` were shortened to make room, and "dies" became "becomes all white".
* **Kit text.** The row and the PR text are new.

## 5. Packet b (M323)

gptM5's [release review](release/README.md) (R357) passed the twelve claims and held packet a for three stronger
results, two wording repairs and a wider credit for the 2p bound. The [scoped read](review/README.md#4-second-read-m323) of
that revision passes. Packet b takes it, with two changes of mine for the final review to check.

**From R357, byte for byte:** the abstract (200 words), the 15 headlines, the kit row, the title and the authors.

**Changed from R357.**
* **Lean.** `first_edge_count` now uses the kit's `Rule30TraceEdge.HasLeftEdge` in place of a new public `HasEdge`, and
  `hasLeftEdge_evol` and `hasLeftEdge_unique` in place of two private lemmas with the same content. Lean accepts the new
  theorem as a proof of R357's statement word for word. The other fourteen types are unchanged. The portal form imports
  `Rule30TraceEdge`, which is in the pin.
* **Essay.** One sentence of packet a is back, on the sharper western bound in `Rule30HealingBound.front_ge`. Its
  source was still listed but no longer used.
* **PR text.** It names the three `Rule30TraceEdge` declarations, gives the new constant counts and ends with the attribution line.

**Checks.**
* Portal source `47aea51a…` at the pin: 15/15 on 611 constants, no new axioms, control rejected, `leanchecker` passes,
  both deep scans accept all 611. Closure: 2,562 imported constants, 2,442 from Init and 120 from Ruliology.
* Kit module `30b7da4c…` on `89a5cce`: 936 jobs, 15/15 on 295 constants, control rejected, `leanchecker` passes, 0.7 s and
  0.38 GB alone. `KitScope` leaves 24 generated equations and splitters outside.
* The printed types of all 15 headlines agree between the two forms.
* Notebook `121faee9…`: built uncached in 15.8 s, 8 outputs, no failed outputs, no messages, kernel check accepted. The
  figures were rendered and read. `places.py` still matches the cells.
* Sealed with 12 pins. A fresh extraction passes all 35 checksums and holds no local paths. Its kit patch applies to `89a5cce`
  and gives the tree of the built commit, `c4757023…`. The dry run passes and nothing was sent.
* Kit main is still `89a5cce`, with the same six open PRs. The portal list has 704 entries at 12:37 UTC, none new since 11:13.

Kit form `8609018`, local branch `settling-b`, unpushed. [S53-packet-b.zip](S53-packet-b.zip), 219,071 bytes, SHA-256
`cabba4dd3f09ea1eca7ee119caf01ceb641f9d6a8f82b6581b2a0f217622793c`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `47aea51a62f561c14849441c037ef4ab324ca2d85121c2dbb1bab6942f70ccdf` |
| `packet/essay.nb` | `121faee9a9e07720b94f868a437a5302bfc3eb65eee35f22ce70e0761a65bdef` |
| `packet/essay.md` | `0ce7b2297740c8027f8d87d44640242c2ab6e714c194319dd31b7f6b773c1fe1` |
| `packet/abstract.txt` | `d3ef4d3f0bdb013d6cbef71a232efc33b5df04b0258d8d791196bdf09f25351d` |
| `packet/headlines.txt` | `ab7633b8372b794498af1f7ac0f0bba8985f3376d8525c21453e1ab09a7b28d7` |
| `packet/title.txt` | `cb636028fcf242ae4be1334ba75a9f0c888362d0a20eb870d263de5ad073dcf8` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `a666111843a7c5b7b2882aa7dc35e3c8f8827dfe556847a1dc52a667312cea44` |
| `packet/receipts/check-pin.json` | `8c6256ec953b3037d20102cfddb20a90adcc429d70ab36381c58b06a5d851eaf` |
| `packet/pins.json` | `7808418aa8cf2def4ab9e6e5a1103f04dfa66761c21af87a22c5d10391a0bb76` |
| `kit/s53-kit.patch` | `7d75dac33bf6b019694226da4c69562faf21ea408b7caa3391c06ea0160a92b4` |
| `kit/pr-body.md` | `df259934dfe9a425fd3208887c65e62d420288a3e92a2b6768857d959a35c9ca` |
| `kit/check-row-headlines.json` | `201cbbfbbba88a10c4396f80776ab68f01d3eef783f8723e03467379456c9179` |

To rebuild, follow the steps in section 3 with the name `S53-packet-b`. The notebook's kit also needs `Rule30TraceEdge` built.

## 6. Posted and pull request (M324)

gptM5's [final review](final/README.md) (R358) passed packet b as sealed, with one sentence of the PR description corrected. The
owner, in chat: "S53 has passed review, post and PR when ready".

* **Before posting.** The committed zip matched `cabba4dd…` and a fresh extraction passed all 35 checksums. The live
  list had 704 entries, none new since the review. The dry run verified the digests, the cloud connection and the verifier commit.
* **Posted** at 12:49 UTC as [R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb).
  **Lean Verified** by 12:50 UTC.
* **Kit form with the ID.** `35a85ac` on `89a5cce`, local branch `settling-c`. Only the portal ID in the row differs from the
  reviewed `8609018`. The module was removed from the build and compiled again. 936 jobs, 15/15 on 295 constants, and the
  receipt equals packet b's.
* **Opened** [#787](https://github.com/WolframInstitute/Rule30PrizeKit/pull/787) at 12:51 UTC from the fork's branch `settling`: one commit, three files,
  mergeable. Kit main was still `89a5cce`. The description is R358's [reviewed text](final/pr-body.md) with the ID filled in
  ([copy](assembly/kit/pr-body-ready.md)). The kit repository runs no CI checks.
* **Merged** as `4058abbe` at 16:04 UTC (M328). The entry is Human Verified and a Kit Contribution.
