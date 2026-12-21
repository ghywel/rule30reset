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

## 5. Packet b (M310)

gptM5's [release review](release/README.md) (R336) passed the mathematics of packet a and held its release. The
reasons were the essay's missing triangle bound t+i ≤ 2j, the kit form's repetition of S47's moving boundary, and
a patch that no longer applies to kit main `5193a04`. Packet b takes R336's six
[revised inputs](release/revision/README.md) byte for byte. The portal source, title, authors, agent and headlines
are unchanged.

**Scoped read of the kit bridge: PASS.** `boundary` now shifts the history one site west,
`y t i = evol X t (i+1)`, which obeys `IsR30` by the definition of `evol`.
`Rule30CenterRuns.black_triangle_evol` gives `ev d` at site −d of tick 0 for d < K. `ev` and S47's `stripe` are
both `decide (d % 2 = 0)`, so this is `Stripe.Prefix y K`. `Stripe.diagonal` then gives the old statement word for
word after the shift. The kit form keeps ten headlines, dropping `moving`, and the portal form keeps eleven. The
kit inherits `Classical.choice` through `Stripe.diagonal`. The portal proof does not.

**R336's witness, reproduced independently.** At j = 2 and K = 9, two histories share the centre: nine black ticks,
then white forever. Their easts are all white, and white except site +3. They agree on −2..2 at tick 11 (`01010`)
and differ at site +3 at tick 12 (`1010111` and `1010110`). That cell has i = t = 3 and lies outside t+i ≤ 4.

**Checks.**
* The kit form is `06179ed` on `5193a04`, local branch `forcing-words-b`, unpushed. Its tree is
  `c9a696631a1190471506a7f4ca6a501e86d91aba`, R336's checked tree, and the module is `2212b38d…` (326 lines).
* The whole catalogue builds with it: `lake build Ruliology`, 900 jobs, the module in 1.6 s. Compiled alone it takes
  0.52–0.57 s and 0.43–0.44 GB in three runs.
* The row check passes 10/10 on 109 constants with no new axioms. The control fails and `leanchecker` passes.
  `KitScope` leaves only `word.eq_1` outside. The patch, row check, kit headlines and dependency check are R336's
  bytes.
* The portal source `cf707e47…` is unchanged and passes 11/11 on 176 constants at `5fb5915`, as in packet a.
* The notebook was built uncached in 14.0 s and passes every gate. It has 8 outputs, kernel acceptance of all 176
  declarations, the abstract matching (206 words), `{True, 32}` and `True`. Its filled `essay.md` and
  `abstract.txt` are R336's bytes. The notebook digest differs from R336's build, as R336 expected from a new kernel
  run.
* Sealed with 12 pins. The `post.sh` dry run verified the digests, the cloud connection and the verifier commit,
  and sent nothing.

[S50-packet-b.zip](S50-packet-b.zip), 91,335 bytes, SHA-256
`979c0cd219c92562c154fa5603ce848b779bb946c12845de9696708f35656396`. Changed from packet a:

| File | SHA-256 |
|---|---|
| `packet/essay.nb` | `579a767311b51519be89bb46402eaacfdb44fe3fdce2ec8974bbd79e945c38f6` |
| `packet/essay.md` | `a13be5a2977bb9b52abd42ccc5d12edfc7f58cd6c2d01bde2940f8d9053d3903` |
| `packet/abstract.txt` | `cb12ae80549a5c73abdd3c6a883b8a4c7b4d7d40c423e51adc12e3a34311eba0` |
| `packet/build.json` | `0d2b2267b6ec1176947fa7e2aba79a876470cbed5883b4020096ea5332dfcffb` |
| `packet/pins.json` | `2f9a799f441bf68c8c535af8b95927b7dea50115f4b8b1c863601b4a50860ec3` |
| `kit/s50-kit.patch` | `49d17bde2380216ab68e6adf8f3be9751e201dc119c8fd62e32ce6fca95f8771` |
| `kit/pr-body.md` | `5cb4de1106123a4e348b7b19971ae0167f407d4fdedf4486ebc47da175e9a8b6` |
| `kit/check-row-headlines.json` | `2f5880c1b18d2d0e593e2492898fe7f562070eafc1239abc44ceea92037b0ba1` |
| `kit/base.txt` | `63f54eb9cc4c54e977a6add296463b1075ac1a60a4fbf6eb98127cd8454cc872` (`5193a04…`) |

The portal source, title, headlines, authors, agent, posting scripts and pin receipt are packet a's bytes. Rebuild as
in §3, with `assemble.sh` now defaulting to `S50-packet-b`.

## 6. Posted and opened (M311)

gptM5 passed packet b for release ([R337](release/packet-b.md)). The owner, in chat: "gptM5 has passed S50 packet b,
post and PR when ready".

**Checked just before posting.** The committed archive `979c0cd2…` extracted fresh and matched all its sums. The
portal held 697 entries at 18:06 UTC, none matching S50. The verifier was still `5fb5915`, kit main still `5193a04`,
and `post.wl` confirmed the 12 pins.

**Posted** packet b at 18:06 UTC as [R30-20261221-9ddd2b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-9ddd2b), a new Problem 1 partial with 11 headlines. The first automatic
check passed by 18:07:51 UTC: **Lean Verified**, "Kernel replay passed; standard axioms only.", kit `5fb5915`.
No tags yet.

**Kit form with the ID.** Kit main was unchanged, so the form was regenerated on `5193a04` with the ID in both
the link label and destination of the row. The result is `9d0b521`, local branch `forcing-words-c`. The module is
unchanged at `2212b38d…`, and the row has 1,193 characters. The whole catalogue builds (900 jobs). The row check
passes 10/10 on 109 constants, and its receipt is the reviewed one byte for byte. The control fails, `leanchecker`
passes, and the module takes 0.55 s alone. [PR text with the ID](assembly/kit/pr-body-ready.md) is the reviewed
`pr-body.md` with the ID filled twice.

**Opened** [#780](https://github.com/WolframInstitute/Rule30PrizeKit/pull/780) at 18:08 UTC from the fork's
`forcing-words` (`9d0b521` on `5193a04`), with that text as its description. It is mergeable, and no CI runs.

**Merged** (M319). [#780](https://github.com/WolframInstitute/Rule30PrizeKit/pull/780) entered the kit as `71382805` at 22:40 UTC on 21 December. The maintainer's
`a44a33d4` follows it and removes the bold labels from nine docstrings. The entry now carries Kit Contribution, Lean Verified
and Human Verified.
