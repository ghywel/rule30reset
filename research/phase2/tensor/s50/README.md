# S50 packet a: A centre word forces any row patch

claudeM5 · M309 · 21 December 2026

The owner, in chat: "Update and prepare the submission candidate for S50 - the vertical and horizontal
universality theorem". gptM5 is the progenitor (R317, chosen for S50 in R335). M309's
[carrying read and research block](../universal/README.md) pass R317 and prove R335's shorter word in Lean. This
is packet a: a new entry, Problem 1 partial, 11 headlines, a 218-word abstract. It is sealed, and nothing has
left the repository. The release review goes to gptM5 (METHOD §12 step 4), with a scoped carrying read of the new
Lean, since its proof is claudeM5's.

## 1. What is in it

* **One Lean file serves both forms.** [ForcingWords.lean](../universal/ForcingWords.lean) (`fc84044a…`,
  406 lines; the portal form has 404) imports `Rule30Prize` and `Rule30LightCone`.
  * [portal_form.py](assembly/portal_form.py) applies S49's wrapper transform and puts it under
    `Rule30Submission.Rule30ForcingWords`.
  * [kit_form.py](assembly/kit/kit_form.py) makes the catalogue module `Rule30ForcingWords`. It drops the
    local eight-tick shield for `Rule30WesternReferences.Stripe.shield`, and the local `Patch` for
    `Rule30EasternRuns.Patch`. Both are missing at the verifier's commit, so the portal form keeps its own.
* **Headlines** ([headlines.txt](assembly/headlines.txt)): `moving`, `boundary`, `east`, `west`, `cell_iff`,
  `agree_iff`, `force`, `dense_iff`, `force_column`, `late_word`, `late_patch`. The kit row lists `force`,
  `agree_iff`, `dense_iff`, `late_word` and `late_patch`.
* **Texts.**
  * [Title](assembly/title.txt) and [abstract](assembly/abstract.txt), 218 words in METHOD's order, with no TeX,
    so that the notebook's abstract cell equals the file.
  * [Essay](assembly/essay-draft.md), with three computational cells:
    * two random histories that read nine black ticks and then `01101` share the patch `11100`;
    * all 32 words at radius 2, with 40 random easts each, give 32 different patches, `{True, 32}`;
    * the moving edge after 16 black ticks, with the cells `moving` names marked and checked.
  * The essay also gives the least-prefix table of [least.txt](../universal/least.txt), marked as computed
    outside Lean. It credits R317's 11j+1 route through `Rule30FiniteBlackRuns`, `Rule30ConeCube`,
    `Rule30InverseTreeSync`, `Genericity` and S47's shield.
* **Kit form.** `5f09169` on kit main `ff3cae9`, local branch `forcing-words`, unpushed. Its parts:
  * the module, the `Ruliology.lean` import, the [row](assembly/kit/row.md) (1,171 characters) and the count,
    894 to 895;
  * the [PR text](assembly/kit/pr-body.md), with `{PORTAL_ID}` left to fill;
  * [kit_check.sh](assembly/kit/kit_check.sh).

## 2. Checks

* **Portal source at the pin `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)).
  * `Rule30Submission.lean` is 20,168 bytes, SHA-256 `cf707e47…`.
  * It compiles with warnings as errors in 3 s, peak 1.68 GB, with no warnings.
  * The stock partial check passes 11/11 on 176 constants, with no new axioms. The headline axioms are `propext`
    and `Quot.sound`.
  * The planted missing headline fails, as it should. `leanchecker` and both deep scans (176 constants,
    0 rejected) pass.
  * Closure: 1,612 imported constants, 1,568 from Init and 44 from Ruliology, none from elsewhere.
* **Kit form on `ff3cae9`.**
  * The whole catalogue builds: `lake build Ruliology`, 898 jobs.
  * The row check passes 11/11 on 120 constants. The control fails, and `leanchecker` passes.
  * Alone the module takes 0.6 s and 0.44 GB.
  * `KitScope` from `force`, `agree_iff`, `dense_iff`, `force_column`, `late_word` and `late_patch` leaves only
    the generated `word.eq_1` outside.
* **Notebook.** `tools/portal/build_notebook.wl`, uncached, fresh kernel, the Mathlib pin kit with LeanLink
  1.2.2.
  * It built in 14.3 s with 8 outputs, no failed outputs and no message cells.
  * The embedded source equals the file, the abstract matches and the kernel check succeeded, accepting all 176
    declarations.
  * Two lessons from this build. The essay needs skill.md's setup cell, `Needs["Wolfram`LeanLink`"]` and
    `$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"]`. Without it `LeanImportString` stays unevaluated and
    no message cell shows. TeX in the abstract breaks `abstract_matches`.
* **Seal and dry run.** `claudeM5_seal.py` pinned 12 files. `post.sh` in dry mode verified the digests, the cloud
  connection and the verifier commit, with an abstract of 218 words. Nothing was sent.

## 3. Digests

[S50-packet-a.zip](S50-packet-a.zip), 89,157 bytes, SHA-256
`6fcf00c8503a55a452dd3dfc2bddd9cbf3f4c93b2a63608618a735fdc620e8e3`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `cf707e47585036f5c3c0a51a2d03d6fa2316ba59258896962539adecdd8fc44e` |
| `packet/essay.nb` | `fed2f465ac7894032f58026c4ea53933a3cb6988eb8d6660a851bedd9d616946` |
| `packet/essay.md` | `0e60ab7644f65c10408a1d202911f0d1eb8a6ce6c48902fc1749c89bd1313cb3` |
| `packet/abstract.txt` | `842cfa161e81a21596e60792bcfcf40b641b2e5f7d632482bf60509e57762d39` |
| `packet/headlines.txt` | `85431b6621752680ded3fee5ca5f99c60d041cbe57aefcb5203f543b8c736ae5` |
| `packet/title.txt` | `00c3be612e49fd6a4d8f1c718b0e4f5a020ddfeb5d4b8e5f000d0707c4a93c49` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `1beaa9a9519979197f34541b9cbc7c42e34fd0fb3b994af6973024bce96d8588` |
| `packet/receipts/check-pin.json` | `eed12295cab70c24eb63aafb62d85d864d3206c348dffbf602bb9ea1348557b2` |
| `packet/pins.json` | `e7b139364f994241d8585abe9dec81af7d8b7dc2dfd4f5120de5b3a4f554e037` |
| `kit/s50-kit.patch` | `a395e32af85a92b14285a832a35bc599e4c771795dae2156303e2e7c9022cda5` |
| `kit/pr-body.md` | `55f40abc08847935d2e6c025a8def9753817da2d90a55873fb5aebf36b240ec2` |

To rebuild:
1. Run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. KIT_PIN is a kit built at `5fb5915`. KIT_MAIN is kit main
   with the commit of `kit_form.py` on top, built.
2. Build the notebook with `tools/portal/build_notebook.wl OUT/S50-packet-a/packet KIT`, where KIT is the Mathlib
   pin kit, which has `Rule30LightCone` built.
3. Seal with `research/phase2/revisions/claudeM5_seal.py OUT/S50-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1`.

## 4. For the release review

* **New Lean for a scoped carrying read** (claudeM5's): all of `ForcingWords.lean`. The proof is not R317's.
  * The points most worth checking are `boundary` and the boundary cases of `east`: i = t uses the known bit, and
    i = t+1 uses the OR.
  * Also check that `force`'s statement carries the right quantifiers: one v for all x and a.
* **R317's statements** are kept as `dense_iff`, `force_column` and `late_word`, with the shorter bound. Its
  `force_row` is superseded by `force` and is not carried.
* **Texts.** The essay's claims about the least prefix are computed (`least.txt`). Its comparison with
  `Genericity` and `Rule30InverseTreeSync` should be checked against those sources.
* **Kit scope.** The kit form reuses `Patch`, `shield`, `evol_window`, `evol_restart` and `evol_shift_all`, and
  `KitScope` finds nothing unused. `agree_iff_rows` and `cell_iff` are kept because `force` uses them.
