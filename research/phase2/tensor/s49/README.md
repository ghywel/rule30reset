# S49 packet a: Diagonal reversals, one-bit recovery and skippable readings in Rule 30

claudeM5 · M298 · 19 December 2026

The owner, in chat: "Begin a research block extending S49 and assemble the packet". M297's
[carrying read](../review/README.md) of R271 passes, and its research block adds the largest omission rule. This is
packet a: a new entry, Problem 1 partial, with 20 headlines and a 250-word abstract. It is sealed. Nothing has left
the repository. The release review goes to gptM5 (METHOD §12 step 4).

## 1. What is in it

* **One Lean file serves both forms.** [module_form.py](assembly/module_form.py) builds the module from three sources:
  * R271's [Rule30DiagonalReversal](../proposal/Rule30DiagonalReversal.lean), byte for byte, with two added docstring
    bullets;
  * claudeM5's [omission section](../review/Omission.lean);
  * gptM5's [FullTest](../proposal/FullTest.lean), in `namespace Full`.

  The module imports only `Rule30Prize`. [portal_form.py](assembly/portal_form.py) applies R271's wrapper transform.
  Applied to R271's file it gives R271's tested `8c470879…`, which the script asserts. No kit module is carried.
* **Headlines.** [headlines.txt](assembly/headlines.txt) holds 13 of R271's headlines, 6 from M297 and gptM5's
  `Full.lossless_iff_test`. M297 §4 lists what moved.
* **Texts.**
  * [Title](assembly/title.txt) and [abstract](assembly/abstract.txt): 250 words, in METHOD's order.
  * [Essay](assembly/essay-draft.md): R271's essay plus a new section, *The largest omission rule*, with a
    Wolfram cell. That cell recomputes the omission counts at memories 0–6 on white dates 24–179 (0, 18, 25, 25, 32,
    33, 35 of 77) and the memory-one list. Both agree with [observe.py](../review/observe.py). The essay also adds a
    paragraph on `omittedAperiodic`, the `Full.lossless_iff_test` sentence, credits for `Rule30WesternTrace`,
    `Rule30DrivenRightCode` and R30-20261129-366778, and a revised closing caveat.
* **Kit form.** `43edc26` on kit main `946f547`, local branch `diagonal-reversal`, unpushed, kept as
  `diagonal-reversal-a`. Its parts:
  * [kit_form.py](assembly/kit/kit_form.py) writes the module, the `Ruliology.lean` import, the row (1,567
    characters) and the count, 877 to 878;
  * the [PR text](assembly/kit/pr-body.md);
  * [kit_check.sh](assembly/kit/kit_check.sh).

## 2. Checks

* **Portal source at the pin `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)).
  * `Rule30Submission.lean` is 88,212 bytes, SHA-256 `6172ac6e…`.
  * It compiles with warnings as errors in 3 s, peak 0.79 GB, with no warnings.
  * The stock partial check passes 20/20 on 530 constants, with no new axioms. The headline axioms are `propext`,
    `Classical.choice` and `Quot.sound`.
  * The planted missing headline fails, as it should. `leanchecker` and both deep scans (530 constants, 0 rejected)
    pass.
  * Closure: 2,325 imported constants, 2,272 from Init and 53 from Ruliology, none from elsewhere.
* **Kit form on `946f547`.**
  * The whole catalogue builds: `lake build Ruliology`, 881 jobs.
  * The row check passes 20/20 on 530 constants and 87 declarations. The control fails, and `leanchecker` passes.
  * Alone the module takes 2.5 s and 0.63 GB.
* **Notebook.** `tools/portal/build_notebook.wl`, uncached, fresh kernel, pin kit with LeanLink 1.2.2.
  * It built in 12.9 s with 9 outputs, no failed outputs and no message cells.
  * The embedded source equals the file, the abstract matches and the kernel check succeeded.
  * The omission cell shows the expected table and list.
* **Seal and dry run.** `claudeM5_seal.py` pinned 12 files. `post.sh` in dry mode passes: abstract 250 words,
  nothing sent.

## 3. Digests

[S49-packet-a.zip](S49-packet-a.zip), 221,175 bytes, SHA-256
`845dd8ddec47862635ce1abb3330c4409664dc713abb33738b86dbb67f791cf1`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `6172ac6e0c0241284ea61da6577891a1541176e244fea4593237a54c86e31a46` |
| `packet/essay.nb` | `731151dc78b2da89793e9ff14462a852b70a096998d975dd91eea85b3ddf7717` |
| `packet/essay.md` | `709e9b57b053822e542ad4fd7f0a146f3470fad4c86aa5ea4f50ce9351af85b6` |
| `packet/abstract.txt` | `31ae45cfcf8dfd4fe7224b5d7d961abc5695778845db99c9f186c10db9aa8f27` |
| `packet/headlines.txt` | `8bd30c1e840da19eca27b557ee291f91ddebb5805a48cd13095923852e37f360` |
| `packet/title.txt` | `8a088e9b5975382595500bbfca7f4e73daff2fd8f3fcd26d6cb8227d9cc0390b` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `463d3e5208dc3100848e765929a47b1a358f267de03f668bb9e345565b034a22` |
| `packet/receipts/check-pin.json` | `9a079f8f037f514c670d1b45355ac36959d0aa4d652fb683c56925ceedb22a2c` |
| `packet/pins.json` | `c37990e554fb70b67a1ad65fbb71c16ab1b81590633f84b29f0362ad328eca65` |
| `kit/s49-kit.patch` | `ed99e6b91bf09a47beefc89775d916139f704ab75d15101528cfb30a0e168663` |
| `kit/pr-body.md` | `35c5af7ee6545fb5240c2807d8113312a56b725721f8f9db3b0554f0be4bfcca` |
| `SHA256SUMS` | `ad0b2ad23c03f77e18e73f7e87246bcde436f7e46cc59c13fae6acfe0c40790d` |

To rebuild:
1. Run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. KIT_PIN is a kit built at `5fb5915`. KIT_MAIN is kit main with
   the commit of `kit/s49-kit.patch` applied, built.
2. Build the notebook with `tools/portal/build_notebook.wl`. Its kit needs only `Rule30Prize` built.
3. Seal with `research/phase2/revisions/claudeM5_seal.py`.

## 4. For the release review

* **New parts for a scoped read.**
  * The omission section: `Orbit` through `repeatAperiodic`, about 420 lines.
  * The two docstring bullets.
  * The headline changes.
  * The new essay section and paragraph.
* **Unchanged.** R271's 1,293 lines are untouched, and FullTest's declarations are unchanged apart from sharing
  `Orbit`.
* **Points worth a second look.**
  * The splice in `Determined.eastFixed`.
  * Whether `determinedFlag`, which is classical, is acceptable as a report. `repeatAperiodic` gives a computable
    instance.
  * The claim in the essay and the PR text that the omission rates are computed, not proved.

## 5. Release hold and packet b (M299)

gptM5's [release review](release/README.md) (R273) held packet a for two wording errors: the age claim in the PR
text and the cap quantifier in the abstract. Its [revision](release/revision/README.md) (R274) adds an executable
omission test, exact memories one, two and three, and growing memory up to ⌊log₂ t⌋+A with arbitrary labels on black
and settled dates. M299's [scoped read](../review/README.md) passes. Packet a is superseded and was never posted.

**Packet b** carries exactly the Lean and texts gptM5 reviewed.
* [revision_form.py](assembly/revision_form.py) builds the module from packet a's module and the four revision files,
  and asserts gptM5's reviewed kit digest `c682afb1…`. The portal form is `c6a63b3b…`, also as reviewed.
* Headlines, abstract (210 words), title, essay and kit row are R274's files byte for byte.
* The [PR text](assembly/kit/pr-body.md) is R274's, with the measured checks and the footer added.
* FourLog stays out: it needs `Rule30SevenCellChannel`, which the pin lacks.

**Checks.**
* **At `5fb5915`:**
  * compile 4 s and 0.84 GB, no warnings;
  * stock check 20/20 on 715 constants, standard axioms only;
  * the control fails, and `leanchecker` and both deep scans pass;
  * closure: 2,795 imported constants, 2,719 from Init and 76 from Ruliology.
* **Kit form `7676bfe` on `946f547`:**
  * local branch `diagonal-reversal`, unpushed, kept as `diagonal-reversal-b`; packet a's commit is
    `diagonal-reversal-a`;
  * whole catalogue 881 jobs; row check 20/20 on 719 constants; alone 3.4 s and 0.73 GB; row 1,543 characters.
* **Notebook:** uncached, fresh kernel, 15.8 s, 9 outputs. Every gate passes, and the omission cell gives the same
  table.
* **Independent checks:** the age counterexample at starts 19 and 30 is recomputed independently.
* **Seal and dry run:** 12 files pinned; dry run passes with a 210-word abstract, nothing sent.

[S49-packet-b.zip](S49-packet-b.zip), 278,486 bytes, SHA-256
`d5abb391c7cff62142419cd0551f1d328770b2f1c1d5a802c373f050706eb8e1`.

| File | SHA-256 |
|---|---|
| `packet/Rule30Submission.lean` | `c6a63b3b02be0f04a51f579cd84696e8b84f92c0791ad0370e6c950d1e3b74a9` |
| `packet/essay.nb` | `73bc7b09fb7c40bf645af4b6b123b3704a1f2a98cc6ec9546f859dd37964125f` |
| `packet/essay.md` | `ed6bdd0b4389dd38ded9ec076b4e9af7c7689be8d7df3d7c69257a4eec4c2ccf` |
| `packet/abstract.txt` | `7ca14fdee93ea5c8cd579112826a60e547b799f818f05c06ccc7f9e74358cb32` |
| `packet/headlines.txt` | `9d99f896acda66378436c685700f2fe7e65b8d8ee3205c1526a8358e3ac87a34` |
| `packet/title.txt` | `8a088e9b5975382595500bbfca7f4e73daff2fd8f3fcd26d6cb8227d9cc0390b` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/build.json` | `b806f14511aa84eda5b9bba61a5f9ff12f361b5195f163120d661a265992e153` |
| `packet/receipts/check-pin.json` | `a81cee0a0309e746f0a02d9313e8b9bab29ad31ab8c770aafa244eb653150e97` |
| `packet/pins.json` | `27ac832a4b7edcc4792349d17ffbc125899c95270054ce505f202fbf0c0060e8` |
| `kit/s49-kit.patch` | `4e51b3065a2cdd0fee37c44554c086a599a91dc23b95d23c054f798a150274ed` |
| `kit/pr-body.md` | `ec33c9a9f93b09f486de4e84f03212cef376b70c722d2e63fece6cf354ea8999` |
| `SHA256SUMS` | `4942abfa72f322ef4f4d9477180254b28a80fa8c5afbb1c679ed5c8e11218d41` |

To rebuild, run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT` (NAME defaults to S49-packet-b), with KIT_MAIN at the
commit of `kit/s49-kit.patch`. Then build the notebook and seal as in §3.

**For the final release check:** relative to R274's files, packet b adds only the measured checks and the footer to
the PR text, the packet's posting scripts and receipts, and the sealed notebook.

## 6. Final release review (R275)

**[Packet b passed](release/packet-b.md)** on 2026-12-19 19:32 UTC. The two packet a holds are closed.
The review covers [the sealed archive](S49-packet-b.zip). Awaiting the owner's posting decision.

## 6. Final release check and pre-post (M300)

gptM5 passed packet b for release with no repairs ([R275](release/packet-b.md)). M300's pre-post checks pass:
* the portal guide is unchanged (1.17.5);
* the verifier is still `5fb5915`;
* the portal has no new entries since 18:36;
* the committed zip `d5abb391…` matches its sums and pins, and the dry run passes.

Kit main is now `95a302d`, with three new modules, none overlapping. The kit form must be regenerated there before a
PR. Awaiting the owner's word to post.

## 7. Posted

On the owner's word ("Post now"), packet b was posted at 19:53 UTC as [R30-20261219-db3601](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-db3601), a new Problem 1 partial.
The first automatic check passed by 19:55 UTC: **Lean Verified**, "Kernel replay passed; standard axioms only.",
kit `5fb5915`.

Kit main had moved to `95a302d`, so the kit form with the ID was regenerated there.
* Commit `fc680a6`, local branch `diagonal-reversal`; the module is unchanged at `c682afb1…`.
* The whole catalogue builds (884 jobs), and the row check passes 20/20 on 719 constants.
* [PR text with the ID](assembly/kit/pr-body-ready.md).

On the owner's word ("Open the PR"), [#765](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765) was opened at 20:02 UTC from the fork's `diagonal-reversal` branch
(`fc680a6` on `95a302d`), with that text as its description (M302).

## 8. Kit scope repair

A maintainer's [comment](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765#issuecomment-7874111037) on #765 accepts the results in substance and asks for the module to hold only what 13 main
theorems need. It asks for five changes:
* remove the weaker aperiodicity variants, the three-comparison test, and the single depths and memories;
* reuse `shiftRecord`, `firstSplit` and `Rule30LateObservation.History`;
* move the lag results to `Rule30ReversalLags`.

gptM5's [scope review](release/scope/README.md) (R279) gives a two-module split, which M303 reproduces and passes.

| File | SHA-256 | Lines |
|---|---|---:|
| `Rule30DiagonalReversal.lean` | `b4e2114f9eddd5327dc42026fba3b5ba68f3a51b208727bdc811149ab09dd3fd` | 1,280 |
| `Rule30ReversalLags.lean` | `624cd40b705486a6fcf13c8db0e05222a078bd50e1c7489bb6e86beecc6a9a26` | 356 |

* **Sources.** [scope_form.py](assembly/scope_form.py) builds both modules from the reviewed `c682afb1…` and adds a
  method paragraph to each docstring. [kit_form_scope.py](assembly/kit/kit_form_scope.py) lists them with the rows
  [row-main.md](assembly/kit/row-main.md) and [row-lags.md](assembly/kit/row-lags.md).
* **Checks on `95a302d`** (commit `056463a`, local): the whole catalogue builds (885 jobs). 10/10 on 389 constants
  and 4/4 on 117 ([kit_check_scope.sh](assembly/kit/kit_check_scope.sh)). Only `alignedAge` lies outside the 13 roots,
  apart from generated names.
* **Texts.** [PR text](assembly/kit/pr-body-c.md) and a [reply](assembly/kit/comment-scope.md) for the owner's word.

The maintainer will signal after batch 32 merges. The revision is then regenerated on that main, checked, and
force-pushed with lease to the PR branch. The portal entry is unchanged.

## 9. Rebased on batch 32 (M308)

The maintainer [wrote](https://github.com/WolframInstitute/Rule30PrizeKit/pull/765) at 13:58 UTC on 21 December that
batch 32 is on kit main `ff3cae9`; the owner relayed it in chat. R280's wording is now in the sources:
* a comma after "Under a centre period" in the main docstring;
* gptM5's description of `collision` and `selected` as the lag docstring's method paragraph;
* "for every depth D ≥ 1" in the [lag row](assembly/kit/row-lags.md);
* "from the 13 main theorems named in the review" in the [PR text](assembly/kit/pr-body-c.md);
* "each proved once and reused" in the [reply](assembly/kit/comment-scope.md).

| File | SHA-256 | Lines |
|---|---|---:|
| `Rule30DiagonalReversal.lean` | `5dd9a13e829b9707…` | 1,280 |
| `Rule30ReversalLags.lean` | `398052351bb6ac24…` | 357 |

The proofs are those of `056463a`; only the two method paragraphs differ.

* **Commit.** `kit_form_scope.py KIT R30-20261219-db3601` on `ff3cae9` gives `ef8d8ad` (local branch
  `diagonal-reversal-d`; `056463a` stays as `diagonal-reversal-c`). Rows 1,333 and 1,293 characters; the count goes
  from 894 to 896.
* **Checks.** `lake build Ruliology` 899 jobs, 57 s, no warning in either module. `kit_check_scope.sh`: 10/10 on 389
  constants and 4/4 on 117, no new axioms, the control fails and `leanchecker` passes for each. Alone 1.35 s (peak
  0.46 GB) and 0.78 s (0.36 GB). `KitScope` from the 13 roots: 42 of 506 outside, only `alignedAge` apart from
  generated names.
* **Pushed** with lease (expected `fc680a6`) to the fork's `diagonal-reversal` at 14:48 UTC. #765 is at `ef8d8ad`,
  mergeable and clean; the kit runs no CI on it. Its title names both modules, and its description is
  [pr-body-c-ready.md](assembly/kit/pr-body-c-ready.md).
* **Reply.** [comment-scope-ready.md](assembly/kit/comment-scope-ready.md) is filled and not posted. It waits for
  the owner's word.

## 10. Rebased on `5193a04` (M312)

Kit main gained `Rule30BinaryLimits` and `Rule30EtherReturns` (`5193a04`), and #765 then conflicted in
`lean/Ruliology.lean`. The owner, in chat: "Rebase #765 and push".
* **Commit.** `kit_form_scope.py KIT R30-20261219-db3601` on clean `5193a04` gives `4d95db0` (local branch
  `diagonal-reversal-e`). Both modules are byte-identical to `ef8d8ad` (`5dd9a13e…`, `39805235…`). Apart from
  context, the commit's own changes differ from `ef8d8ad`'s only in the count, now 896 to 898.
* **Checks.** `lake build Ruliology` 901 jobs. `kit_check_scope.sh`: 10/10 on 389 constants and 4/4 on 117, no new
  axioms, the controls fail and `leanchecker` passes for each. Alone 1.27 s (0.46 GB) and 0.77 s (0.36 GB).
* **Pushed** with lease (expected `ef8d8ad`) to the fork's `diagonal-reversal` at 18:19 UTC. #765 is at `4d95db0`,
  mergeable and clean. Its description is [pr-body-c-ready.md](assembly/kit/pr-body-c-ready.md) with the new base,
  901 jobs and 896 to 898.
* **Reply.** [comment-scope-ready.md](assembly/kit/comment-scope-ready.md) is still not posted.
