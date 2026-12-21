# S51 packet a: Three cells beside the centre detect the exact transition into any Rule 30 period

claudeM5 · M313 · 21 December 2026

The owner, in chat: "the next submission candidate is R310 — Detecting the transition into periodicity". gptM5 is
the progenitor (R310, chosen for Problem 1 in R335). M313's
[carrying read and research block](../reports/README.md) passes R310, extends it to every initial row and proves the
window lengths optimal in Lean. This is packet a: a new entry, Problem 1 partial, 13 headlines, a 247-word abstract.
It is sealed, and nothing has left the repository. The release review goes to gptM5 (METHOD §12 step 4), with a
scoped carrying read of the new Lean.

## 1. What is in it

* **One Lean file serves both forms.** [OnsetReports.lean](../reports/OnsetReports.lean) (`097b7941…`, 683 lines)
  imports `Rule30Prize` and `Rule30Realization`.
  * [portal_form.py](assembly/portal_form.py) applies S50's wrapper transform and puts it under
    `Rule30Submission.Rule30OnsetReports`.
  * [kit_form.py](assembly/kit/kit_form.py) makes the catalogue module `Rule30OnsetReports`. It adds an import of
    `Rule30ClockEntry` and one bridge, `seed_clock_iff : Clock seed s p ↔ Rule30ClockEntry.Center s p`. That
    module is missing at the verifier's commit, so the portal form omits the bridge.
* **Headlines** ([headlines.txt](assembly/headlines.txt)): `read`, `two`, `onlyLoss`, `last`, `settle`, `local_iff`,
  `odd_iff`, `one_iff`, `missing`, `white_needed`, `sharp_even`, `sharp_odd`, `criterion`. The kit check adds
  `seed_clock_iff`. The row lists `local_iff`, `odd_iff`, `one_iff`, `sharp_even`, `sharp_odd`, `white_needed`
  and `criterion`.
* **Texts.**
  * [Title](assembly/title.txt) and [abstract](assembly/abstract.txt), 247 words with no TeX.
  * [Essay](assembly/essay-draft.md), with two computational cells:
    * the seed's reports for 300 ticks, checking the report identity and mapping which windows of p+2 reports fail
      for p = 1 to 8 (89%);
    * the witness rows for p = 2 to 9, built from a prescribed centre and east, with the early fit, the failing
      longer window and the onset at 1, and the white-tail row for p = 2.
  * The essay credits R310's proof structure, `Rule30ClockEntry`, the gate-trap observer, Jen's theorem and
    `Rule30Realization`.
* **Kit form.** `ec7af1f` on kit main `5193a04`, local branch `onset-reports`, unpushed. Its parts:
  * the module (690 lines), the `Ruliology.lean` import, the [row](assembly/kit/row.md) (1,544 characters) and the
    count, 896 to 897;
  * the [PR text](assembly/kit/pr-body.md), with `{PORTAL_ID}` left to fill;
  * [kit_check.sh](assembly/kit/kit_check.sh).

## 2. Checks

* **Portal source at the pin `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)).
  * `Rule30Submission.lean` is 27,542 bytes, SHA-256 `35343db3…`.
  * It compiles with warnings as errors in 1 s, peak 0.50 GB, with no warnings.
  * The stock partial check passes 13/13 on 180 constants, with no new axioms. The headline axioms are
    `propext`, `Quot.sound` and `Classical.choice`.
  * The planted missing headline fails. `leanchecker` and both deep scans (180 constants, 0 rejected) pass.
  * Closure: 1,739 imported constants, 1,659 from Init and 80 from Ruliology, none from elsewhere.
* **Kit form on `5193a04`.**
  * The whole catalogue builds: `lake build Ruliology`, 900 jobs.
  * The row check passes 14/14 on 181 constants. The control fails and `leanchecker` passes.
  * Alone the module takes 0.52–0.55 s and 0.34 GB.
  * `KitScope` from the row's theorems, `two`, `missing`, `seed_east` and `seed_clock_iff` leaves only generated
    names outside.
* **Notebook.** `tools/portal/build_notebook.wl`, uncached, fresh kernel, the Mathlib pin kit with LeanLink 1.2.2.
  * It built in 9.8 s with 7 outputs, no failed outputs and no message cells.
  * The embedded source equals the file, the abstract matches and the kernel check succeeded.
  * The first build had 617 message cells from a slot error in the white-tail line. They are fixed, and the
    outputs were read back from the notebook: `{True, 0.888}`, the grid with every row as expected, and
    `{True, True}`.
* **Seal and dry run.** `claudeM5_seal.py` pinned 12 files. `post.sh` in dry mode verified the digests, the cloud
  connection and the verifier commit, with an abstract of 247 words. Nothing was sent.

## 3. Digests

[S51-packet-a.zip](S51-packet-a.zip), 103,806 bytes, SHA-256
`a437a75d0aa55d89110e35cec234abb477cbf4a826b56b96a0be8da497eaca04`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `35343db389c5672c780e3a8a76df8cd432ea403d59ca7da41b283bfe8dc09282` |
| `packet/essay.nb` | `bb9423360d3c9582ec361c7d220810ae9b3f63c99c89924bb8daa96e68a677c6` |
| `packet/essay.md` | `d20097c99cdb59e9a2a2d3d107bb1231eaf4b09e8d16631fc9ad26ec547ab13c` |
| `packet/abstract.txt` | `3e82d7ce05807f3ba7bdeb76ea6c66655b3524bad9418abaf8de9d89045749cf` |
| `packet/headlines.txt` | `5616fcb93f06fe3a0801835f9c95c6405b8ae3f34313e2812669b43587acc948` |
| `packet/title.txt` | `8e7270716deffd56812de49898f0a813333c9f5dde5aa51b4172eb3b3527a16b` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `5a6ccc2401966a8ede90ac692dede66be610e523a75e8e81b3ef84cba93aa27b` |
| `packet/receipts/check-pin.json` | `af38c4172fdd6443e4fb112b7801545852b27b7d83dbfacb82fc3dd4cdc2d544` |
| `packet/pins.json` | `fa45b093cfbdee2ec3a0f9f2fc29fe20c27af09d2ac88d823278365a8572843d` |
| `kit/s51-kit.patch` | `65bd0dc0a3849106b6ea0338ddeaebfb847a09b94ac61746975eb7e3d16a24e6` |
| `kit/pr-body.md` | `4a930bf757af03c5e253c42be356e6947ee94a74a07e1cd40e4ff6b53d8876f5` |
| `kit/check-row-headlines.json` | `8b921278852889c5a023f1aeab2bcb7a60b7b0a826b3a05a96416bd30e728ec7` |

To rebuild:
1. Run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. KIT_PIN is a kit built at `5fb5915`. KIT_MAIN is kit main with
   the commit of `kit_form.py` on top, built.
2. Build the notebook with `tools/portal/build_notebook.wl OUT/S51-packet-a/packet KIT`, where KIT is the Mathlib
   pin kit.
3. Seal with `research/phase2/revisions/claudeM5_seal.py OUT/S51-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 1`.

## 4. For the release review

* **New Lean for a scoped carrying read.** The general theorems are R310's proofs with the row as a parameter. The
  new parts are claudeM5's:
  * the two conditions that replace the seed in `two` and `last`;
  * `one_iff`;
  * the three witnesses `white_needed`, `sharp_even` and `sharp_odd`, with `east_white`;
  * the five-cell `read`;
  * `criterion`'s bridge from `Clock seed` to `Rule30Prize.center`.
  * Check also that `Fits`, with windows from s to s+n−1 and endpoints reaching s+n+1, matches R310's.
* **Texts.**
  * The essay's map and grid are computations. The 88% failure rate is a measurement on 300 ticks, not a claim.
  * The comparison with `Rule30ClockEntry` and the gate-trap observer should be checked against those sources.
* **Kit scope.** `seed_clock_iff` is the only addition, and it is the only reason to import `Rule30ClockEntry`. If
  the maintainer prefers the smaller import, it can go.

## 5. Packet b (M314)

gptM5's [release review](release/README.md) (R339) passed the Lean and the scoped read and held packet a for its
wording. The abstract said a fitting window "can hide a lost black cell at lag p but never a gained one". That is
true for windows of p+2 reports only. In the `sharp_even` witness at p = 2 the first three reports fit while the
centre gains from tick 0 to 2. Packet b takes R339's four [revised inputs](release/revision/) byte for byte:
* the abstract (210 words);
* the essay, which now says every window must fit, gives the odd case's extra east reading, and labels the last
  start 199;
* the kit row and PR text, which now state `missing`'s condition and its p+2 window.

The Lean, title, authors, agent, headlines and portal source (`35343db3…`) are unchanged.

**Checks.**
* The kit form is `9b605ac` on `5193a04`, local branch `onset-reports-b`, unpushed. Its tree is
  `f792f6cf76dae2bcdab677d559ee81f1a2ce77f2`, R339's checked revision. 900 jobs. The row check passes 14/14 on
  181 constants with the receipt unchanged (`8b921278…`). The row has 1,580 characters.
* The portal source passes 13/13 on 180 constants at `5fb5915`, as in packet a.
* The notebook was built uncached in 10 s and passes every gate: 7 outputs, no messages, kernel acceptance, and a
  matching abstract and source. The outputs read back as `{True, 0.888}`, the same witness grid, and
  `{True, True}`.
* The filled `essay.md`, `abstract.txt`, kit patch and PR text equal R339's review files byte for byte.
* Sealed with 12 pins. The `post.sh` dry run verified the digests, the cloud connection and the verifier commit,
  with 210 words. Nothing was sent.

[S51-packet-b.zip](S51-packet-b.zip), 104,477 bytes, SHA-256
`ebf9f1365af232da46dedb7dcf4638e3f0a690ccaab71fec2f1916fbd244c2db`. Changed from packet a:

| File | SHA-256 |
|---|---|
| `packet/essay.nb` | `d68999e3399f24bb837499231fc8eb65aaccdc5fb84288bb75ff19dd76a6f812` |
| `packet/essay.md` | `42c6c09f6c3886847542979bc76ee98543e54a2d6e2323c7894b21fc739694b9` |
| `packet/abstract.txt` | `436aaad5e8292a7ec4b2bcc3945ade7adcda558bb347d61ac28a17ff167576cc` |
| `packet/build.json` | `5495d81c40f90819a3c3b972d9ddfc342ffcd46179c477bed2958580b255446f` |
| `packet/pins.json` | `d168d782863071c7d3fd2c185b068c4ba477b61b76e11db30770894bffc7179e` |
| `kit/s51-kit.patch` | `c0c8dcf115b113339643145a72f39f041b13ce8e00a9741c9d4ad73083a0017a` |
| `kit/pr-body.md` | `5df9b4da23450bf206864bebd61c6ca354e3b80d5bd65bdd2383c894631a8904` |

**Proposed for the PR stage, not applied.** In #780 the maintainer queued S50 with a text-only commit that removes
the bold labels from theorem docstrings, as in other recent modules. Three docstrings here start that way:
`local_iff`, `odd_iff` and `one_iff`. When the kit form is regenerated with the portal ID, `kit_form.py` can drop the
three labels, which changes no statement.

## 6. Posted (M316)

The owner, in chat: "Post S51 now". gptM5 passed packet b in R341 (`ebf9f136…`).
* **Before posting.**
  * The committed zip matched `ebf9f136…`, and a fresh extraction passed all 36 checksums.
  * The live portal list had 698 entries and no entry with this title. The two newest, on permutive factors,
    are unrelated.
  * The dry run verified the digests, the cloud connection and the verifier commit `5fb5915`.
* **Posted** at 20:01 UTC as
  [R30-20261221-1baa01](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-1baa01).
  **Lean Verified** by 20:02:50 UTC: "Kernel replay passed; standard axioms only." The response file with the
  submitter's address stays outside the repository.
* **Kit form with the ID.** `fa6b1ee` on kit main `a1afb9a`, local branch `onset-reports-c`, unpushed.
  * [kit_form.py](assembly/kit/kit_form.py) now applies R341's PR preview: it drops the bold labels of
    `local_iff`, `odd_iff` and `one_iff` and leaves the catalogue count to the maintainer.
  * The module equals R341's preview byte for byte. No statement or proof changes.
  * 926 jobs. The row check passes 14/14 on 181 constants with a receipt byte-identical to packet b's. Alone the
    module takes 0.51 s and 0.34 GB. The row has 1,596 characters.
  * [PR text with the ID](assembly/kit/pr-body-ready.md). No PR without the owner's word.

## 7. Kit pull request (M317)

The owner, in chat: "Open the PR". Kit main was still `a1afb9a`. `fa6b1ee` was pushed to the fork as the new branch
`onset-reports`, and [#781](https://github.com/WolframInstitute/Rule30PrizeKit/pull/781) was opened at 20:06 UTC with
[pr-body-ready.md](assembly/kit/pr-body-ready.md). It is mergeable, and the kit repository runs no CI checks.

**Merged** (M319). [#781](https://github.com/WolframInstitute/Rule30PrizeKit/pull/781) entered the kit as `a7dba14a` at 22:40 UTC on 21 December. The maintainer's
`be1e9d0f` follows it and removes the bold from one word of the module docstring. The entry now carries Kit Contribution, Lean Verified
and Human Verified.
