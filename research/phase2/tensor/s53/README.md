# S53 packet a: Which eastern continuations let a Rule 30 column settle?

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
