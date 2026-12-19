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
