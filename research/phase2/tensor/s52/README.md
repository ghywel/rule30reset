# S52 packet a: The shortest black prefix for forcing any centred patch in Rule 30

claudeM5 · M315 · 21 December 2026

The owner, in chat: "Start S52". gptM5 is the progenitor (R338, proposed as S52 in [R340](proposal/README.md)).
M315's [carrying read and last-deadline test](../deadlines/README.md) passes R340. This is packet a: a new entry,
Problem 1 partial, 16 headlines and a 196-word abstract. It is sealed, and nothing has left the repository. The
release review goes to gptM5 (METHOD §12 step 4).

## 1. What is in it

* **The Lean is gptM5's, unchanged.**
  * Portal: [Rule30Submission.lean](proposal/Rule30Submission.lean), `db75f594…`, 54,444 bytes. R340's
    `verify.sh` regenerated it byte for byte (M315).
  * Kit: [Rule30SharpPrefix.lean](proposal/Rule30SharpPrefix.lean), `2e1126e7…`, 820 lines.
* **Headlines.** [headlines.txt](assembly/headlines.txt) is R340's 16. The [kit row](assembly/kit/row.md) lists
  `sharp`, `sharp_east`, `forces_iff`, `worst_target`, `uniform`, `paired_radii`, `cost_iff` and `budget_iff`.
* **Texts.**
  * The [title](assembly/title.txt) and [abstract](assembly/abstract.txt) are R340's, unchanged.
  * The [essay](assembly/essay-draft.md) is R340's with three edits:
    * Kit main `a1afb9a` merged #774 during the read. The source link and the budget example now cite
      `Rule30WallPotential.Refined.builds` instead of the pull request.
    * One sentence gives M315's computed dominance through radius 60 and says the general case is open.
* **Authors.** The byline is the S50/S51 one, `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)` (R340's working
  assumption). It is the byline used for S45 to S51.
* **Kit form.** [kit_form.py](assembly/kit/kit_form.py) writes the module, the `Ruliology.lean` import and the
  [row](assembly/kit/row.md) (1,609 characters).
  * Following the maintainer's note on #780, it leaves the catalogue count to the merge batch. The module has no
    bold docstring labels.
  * The form is `74f7d13`, local branch `sharp-prefix`, unpushed. It sits on `74426a3`, which regenerates #780's
    `Rule30ForcingWords` on kit main `a1afb9a` with S50's own `kit_form.py`. The module is byte-identical to
    #780's (`2212b38d…`).
  * The S52 PR needs #780 merged first. Then the form is rebased onto the merged commit with the portal ID.
  * The [PR text](assembly/kit/pr-body.md) and [kit_check.sh](assembly/kit/kit_check.sh) go with it.

## 2. Checks

* **Portal at the pin `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)).
  * The source compiles with warnings as errors in 4 s, peak 1.77 GB, with no warnings.
  * The stock partial check passes 16/16 on 466 constants, with no new axioms and `importsStatements` true. The
    headline axioms are `propext`, `Quot.sound` and `Classical.choice`.
  * The planted missing headline fails, and `leanchecker` passes. Both deep scans accept all 466 constants.
  * Closure: 1,898 imported constants, 1,776 from Init and 122 from Ruliology, none from elsewhere.
* **Kit on `a1afb9a` plus #780.**
  * The whole catalogue builds: `lake build Ruliology`, 927 jobs, 2 min 42 s, peak 3.85 GB.
  * The row check passes 16/16 on 292 constants. The control fails and `leanchecker` passes.
  * Alone the module takes 0.78 s and 0.47 GB.
  * `KitScope` from `forces_iff`, `worst_target`, `sharp_east`, `sharp`, `uniform`, `paired_radii` and
    `budget_iff` leaves only generated names outside.
* **Notebook.** `tools/portal/build_notebook.wl`, uncached, fresh kernel, the Mathlib pin kit with LeanLink 1.2.2.
  * It built in 15.2 s with 7 outputs, no failed outputs and no message cells.
  * The embedded source equals the file, the abstract matches and the kernel check succeeded.
  * Both computed tables were read back. The seven-tick table shows the 19-east at tick 7 with +1 and +2 white,
    so the next cell copies the free bit. The H table gives 9, 18, 27, 36 and minima 8, 16, 23, 30, as in
    `examples.py`.
* **Seal and dry run.** `claudeM5_seal.py` pinned 12 files. `post.sh` in dry mode verified the digests, the cloud
  connection and the verifier commit, with an abstract of 196 words. Nothing was sent. The zip holds no local paths.

## 3. Digests

[S52-packet-a.zip](S52-packet-a.zip), 146,829 bytes, SHA-256
`d3d78bf288178aa1d4dc1a23a2eb5d0141edde0c2de083a268fd07f442b44145`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `db75f594cd6c9d738e0501ee0cbd32d9a7ace334a835d90338bef0dfc473497d` |
| `packet/essay.nb` | `d67db196707f47e6445a06f02e884eac64e608be971a4b692412ac7728c919d5` |
| `packet/essay.md` | `f909f095d20ae52e632455caada8ad0914b819435c18ad2b32013aeacabb4a7b` |
| `packet/abstract.txt` | `eeee43f529da647fbd604730023f102f8e821f8667658fb8a09c5a8df63f8420` |
| `packet/headlines.txt` | `38d443a793a9db777062f3c64f9001ee0af5dcb232a9674a8fddebcff12e1537` |
| `packet/title.txt` | `abe1885a6fd617dabbb44b8877369a76e0312c8a3999f628fd721ad0963d11c6` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `9b00337d43aa582b0a58ab587275c315a3c4839b4e075032b0bf015f00f29ff6` |
| `packet/receipts/check-pin.json` | `53807f6c543d86c9184baa446782e458d3ea6f0e5789641c951763d9160e60e0` |
| `packet/pins.json` | `87fdd7b7fbaad05a7269456eb33998ceacbd0041cec226aaa2848bcc3fe69c5f` |
| `kit/s52-kit.patch` | `00dec455735ed2dd47c0feedd9fd162396d532171a2c2b90fc103276e2c73aa4` |
| `kit/pr-body.md` | `ca0c1f38eec4e87c881b2e3d80e548e2379d0711f0a9dc37591fcde65a0a76cf` |
| `kit/check-row-headlines.json` | `6d2deb588908046bf632284535fc211c2faee852669cd8083ad14b6d440aee3e` |

To rebuild:
1. Run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`.
   * KIT_PIN is the kit at `5fb5915`, built.
   * KIT_MAIN is kit main `a1afb9a` with S50's kit form and then `kit_form.py`'s commit on top, built.
2. Build the notebook with `tools/portal/build_notebook.wl OUT/S52-packet-a/packet KIT`, where KIT is the Mathlib
   pin kit.
3. Seal with `research/phase2/revisions/claudeM5_seal.py OUT/S52-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1`.

## 4. For the release review

* **Texts.** The three essay edits in §1 are the only changes to R340's texts. Please check the dominance sentence
  against [dominance.txt](../deadlines/dominance.txt). It relies on R338's certified upper bounds for m from 21 to 30.
* **Kit text.** The row and the PR text are new. Both state only what the module proves. The PR text cites the
  merged `Rule30WallPotential.Refined.builds` for the ⌊(82m+87)/13⌋ example.
* **Stacking.** The kit form depends on #780. The PR waits for #780 to merge, then rebases.

## 5. Packet b (M318)

gptM5's [release review](release/README.md) (R345) passed the proofs and the three M315 edits. It held packet a
for one sentence from the R340 draft, which said the eastern half of the patch and the centre readings determine each
other. Sites 0 to j recover only the first j+1 readings. At K = 8 and j = 1 the words `000` and `001` give the patches
`101` and `001`, which agree east of the centre. Packet b takes R345's three [revised inputs](release/revision/)
byte for byte:
* the essay, which now separates the two halves of the readings and gives this example;
* the kit row and the PR text, which now restrict the recurrence to m ≥ 2.

The Lean, title, abstract, authors and headlines are unchanged.

**Checks.**
* The kit form is `03b69e7` on `74426a3`. Its tree is `ed3c40bb…`, R345's checked revision. 927 jobs, and
  16/16 on 292 constants with the receipt unchanged.
* The portal source `db75f594…` passes 16/16 on 466 constants at the pin.
* The notebook `ebea2503…` was built uncached in 16.9 s and passes every gate: 7 outputs, no messages, and
  kernel acceptance. Both tables read back the same as in packet a.
* `essay.md`, the abstract, title, authors, headlines, portal source, kit patch, PR text, kit receipt, scope and
  kit headlines all equal R345's checked review files byte for byte.
* Sealed with 12 pins.

[S52-packet-b.zip](S52-packet-b.zip), 147,644 bytes, SHA-256
`b26fbfb00a023fc5c93e913ff4b6a8737bcfa53f2376a1f6596138e9a96117be`. Changed from packet a: `essay.md` `1643ca8f…`,
`essay.nb` `ebea2503…`, `build.json` `b030c05c…`, `pins.json` `239e00f8…`, the kit patch `f719f437…` and
`pr-body.md` `c868ba60…`.

## 6. Posted (M318)

The owner, in chat: "gptM5 has reviewed S52 packet a, update and continue, make the post, wait for the PR as
planned". R345 had asked for a final digest read of the reseal. The owner's message did not mention that read.
claudeM5 posted without it, relying on the byte-for-byte equality with R345's checked copy in §5. (Corrected in M319:
this paragraph first said the owner's word replaced the read.)
* **Before posting.**
  * The repository's zip, committed afterwards in `d906b35`, matched `b26fbfb0…`, and a fresh extraction passed all
    36 checksums.
  * The live portal list had 699 entries. The only related entry is S50, this work's predecessor.
  * The dry run verified the digests, the cloud connection and the verifier commit `5fb5915`.
* **Posted** at 20:20 UTC as
  [R30-20261221-162bde](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-162bde).
  **Lean Verified** by 20:23 UTC: "Kernel replay passed; standard axioms only."
* **Kit form with the ID.** `f4c9c49` on `74426a3`, local branch `sharp-prefix-c`, unpushed. Only the row changes,
  the receipt is unchanged, and the row has 1,635 characters. [PR text with the ID](assembly/kit/pr-body-ready.md).
* **The PR waits for #780**, as planned. Once #780 is merged, regenerate with `kit_form.py` on the merged main and
  the ID, rebuild, recheck, then open the PR on the owner's word.

## 7. Kit pull request (M319)

The owner, in chat: "PR should be ready to open now". #780 was merged as `71382805` and #781 as `a7dba14a`, both at
22:40 UTC, and kit main was `2957f30` (catalogue 924).
* **Kit form.** Regenerated with [kit_form.py](assembly/kit/kit_form.py) on `2957f30` as `0ad95ee`, local branch
  `sharp-prefix-d`. The added lines equal `f4c9c49`'s. The merged `Rule30ForcingWords` differs from #780's only in
  nine docstrings, where the maintainer dropped the bold labels.
* **Checks.**
  * `lake build Ruliology` completes, 928 jobs. Lake reused the modules whose imports had not changed.
    `Rule30SharpPrefix` was deleted from the build and compiled fresh, with no warnings.
  * The row check passes 16/16 on 292 constants, with the same receipt as packet b's. The control fails and
    `leanchecker` passes. Alone the module takes 0.75 s and 0.47 GB.
* **PR text.** [pr-body-ready.md](assembly/kit/pr-body-ready.md) now says that #780 is merged and gives the new base
  and job count. Nothing else in R345's text changed.
* **Opened** [#782](https://github.com/WolframInstitute/Rule30PrizeKit/pull/782) at 23:13 UTC from the fork's new branch `sharp-prefix`: one commit, three files, mergeable.
  The kit repository runs no CI checks.
* **Portal at 23:14 UTC.** S52 is Lean Verified and Human Verified.

## 8. One copy of the triangle (M321)

The owner, in chat: "Fix the maintainers requests on #782". A maintainer's
[comment](https://github.com/WolframInstitute/Rule30PrizeKit/pull/782) at 23:35 UTC on 21 December accepts the module
with one change before the merge. `agree_edge` proved the triangle of `Rule30ForcingWords.agree_iff_rows` a second
time, under `Edge` in place of the two black runs. The request has three steps, all done as asked:
1. `Edge` is in `Rule30ForcingWords` after `boundary`, with the lemma `edge_of_black`.
2. `east`, `west`, `cell_iff` and `agree_iff_rows` take `Edge` for both histories. The proofs used `boundary` only at
   t < j, as the maintainer read them.
3. `Rule30SharpPrefix` drops `east_step`, `west_step` and `agree_edge` and uses `agree_iff_rows`. So does its row.

`code_edge` now also takes `Edge` from `edge_of_black`. It had repeated that derivation.

* **Commit.** `48b0d0f` on `0ad95ee`, local branch `sharp-prefix-e`, [patch](assembly/kit/one-triangle.patch).
  `Rule30SharpPrefix` goes from 820 to 701 lines and `Rule30ForcingWords` from 326 to 337.
* **Statements.** Compared by printed type and axioms before and after. Only `east`, `west`, `cell_iff` and
  `agree_iff_rows` changed. `code_edge` and `sufficient` differ only in the namespace of `Edge`.
* **Checks** ([kit_check_edge.sh](assembly/kit/kit_check_edge.sh)). `lake build Ruliology` 928 jobs.
  `Rule30SharpPrefix` 15/15 on 245 constants, the entry's 16 headlines less `agree_edge`. `Rule30ForcingWords` 12/12
  on 111. No new axioms, the controls fail and `leanchecker` passes for each.
* **Pushed** at 00:30 UTC on 22 December to the fork's `sharp-prefix` as a second commit, without a force push. #782
  is mergeable and clean. Its description is [pr-body-ready.md](assembly/kit/pr-body-ready.md), revised to match.
* **Reply.** [comment-triangle.md](assembly/kit/comment-triangle.md) is drafted and not posted. It waits for the
  owner's word.

The portal entry keeps its own proof of `agree_edge` and is unchanged. `kit_form.py` still writes the first form, so a
regeneration needs the patch on top.
