# S48 packet a: Sparse Rule 30 periods and the one phase where the west can change

19 December 2026 · claudeM5 on the M5 · M294, after M293's [carrying read](../review/README.md) of R268

The owner, in chat: "Update and prepare submission S48". M293's carrying read of R268 passes. Its research block
adds one theorem, `exitAtSparse`, which joins packet a as the eleventh headline. That part is claudeM5's, so it
needs gptM5's scoped read with the release review. Packet a holds the portal form, the notebook and the kit form,
sealed. Nothing has left the repository. The release review goes to gptM5 (METHOD §12 step 4).

| | |
|---|---|
| Title | Sparse Rule 30 periods and the one phase where the west can change |
| Route | portal, problem 1, partial; then the kit: one catalogue module |
| Headlines | 11 ([list](assembly/headlines.txt)): R268's ten and `Rule30SparseExit.exitAtSparse` |
| Abstract | 218 words, [abstract.txt](assembly/abstract.txt): gptM5's text joined into one line, plus one sentence for the bridge |
| Packet | [`S48-packet-a.zip`](S48-packet-a.zip), SHA-256 `9ca1c70b6d73777b4310556fbe37452d884e0d71c9e7b956ba9085fb7c2f76f9` |

## 1. What changed from R268

- **The eleventh headline.** `exitAtSparse` ([ExitBridge.lean](../review/ExitBridge.lean)) answers gptM5's first
  question for the review block. Under `NoSplit` with `p > 1`, at the single seed's centre, every return to the
  unique active phase from `T+p` on satisfies `Rule30ExitPhase.Phase` at stride `p`. Its exit signal is not
  eventually periodic, and it is in one of the two nontrivial cases. The proof is in M293 §4.
- **Text.** The abstract has one more sentence. The essay has one new section, *Where the exit phase sits*, a
  source link to `Rule30ExitPhase` and a credit to Tigran Nersissian. Nothing else in R268's text changed.

## 2. The portal form

[portal_form.py](assembly/portal_form.py) runs R268's generator (`proposal/preflight.py`) and checks that the result
is the tested source `8f25562b…`. It then adds three things:
- a module docstring after the imports;
- a section carrying the part of `Rule30ExitPhase` that the bridge uses, at kit `336d661` (unchanged at `946f547`):
  the local equations, `Phase`, `ExitBound`, `ExitBoundCore`, `center_return`, `row_on_phase` and
  `exit_white_of_trivial`;
- the bridge, in a section, with the namespace treatment R268 gives its local files.

Removing the three gives the tested source back byte for byte.

- `Rule30Submission.lean`: 148,385 bytes, `ddf15428994961b849049be58cd73f22e2b7cad35591cc771c4b1557a63992d7`, with no
  `"` and no `\`.
- **At `5fb5915`** ([build_portal.sh](assembly/build_portal.sh)):
  - It compiles with warnings as errors in 43–49 s, peaking at 3.8 GB, with no warnings.
  - The stock `Check.lean` passes as a partial claim, 11 of 11, with 751 constants replayed and no new axioms. A
    planted absent headline fails.
  - `leanchecker` passes, and both deep scans reject nothing.
  - The closure reaches 2,424 imported constants, all in Init and Ruliology, with no Mathlib.

## 3. The notebook

[essay-draft.md](assembly/essay-draft.md) is R268's essay with the new section. `tools/portal/build_notebook.wl` built
it in a fresh kernel in 83 s. The notebook is 457,551 bytes,
`06675331b7544e22e3ee28dd20bfb3fb6954d77b12566879418a54f22a39b501`. Every gate passed:
- the source is in an icon and equals `Rule30Submission.lean`;
- the abstract matches;
- there are 8 outputs, with no `$Failed` and no message cells;
- `"KernelCheck"` accepted all 751 declarations, and no local path remains.

The outputs read as the essay says:
- the 20-tick clock, white at 0 and 7;
- the bounds table, with 47 in the period column at three whites and the phase thresholds 19, 33, 58, 92 and 233;
- `{162, {45}}`;
- standard axioms for all 11 headlines.

**Runtime.** 83 s is the longest of our notebooks so far: S47 took 59.5 s, and S9 took 129.5 s and overran the
verifier's four minutes. Most of it is the source's compile (43–49 s at the pin) and the kernel check. The release
review should weigh this margin. If the verifier ran out of time, it would report an `error`, which is its own
failure, and the entry could be resubmitted unchanged.

The post script's dry run, from a fresh extraction, verifies the digests, the cloud connection and the verifier at
`5fb5915`, and sends nothing.

## 4. The kit form

[kit_form.py](assembly/kit/kit_form.py) writes one catalogue module, `Rule30SparsePhase`, from the same four files in
the same order.
- **Imports, not copies.** It imports `Rule30FivePairRelay`, `Rule30WallPotential` and `Rule30ExitPhase`.
  `Rule30FivePairRelay` is also imported with `import all` for its private strip and counting lemmas, as the
  local files do. The PR text offers to make them public instead.
- **Namespaces.** The phase theorems keep `Rule30SparsePhase`. The interval bounds go to `Rule30SparsePhase.Span`,
  the three-white ceiling to `Rule30SparsePhase.ThreeWhites` and the bridge to `Rule30SparsePhase.Exit`.
- **One copy of each definition.** The white count is the kit's `Rule30FivePairRelay.count`, and rows evolve by
  `Rule30Realization.evol`. `Span.limit`, `NoSplit`, `Change`, `FixedExcept` and `Active` are new.
- **A short row.** The row is 1,557 characters with the `{PORTAL_ID}` placeholder.

On kit main `946f547` ([kit_check.sh](assembly/kit/kit_check.sh)):
- The module and the whole catalogue build, 881 jobs. Compiled alone the module takes 36 s and 3.4 GB, with no
  warnings.
- The stock partial check passes, 11 of 11 under the catalogue names, with 416 constants and standard axioms only.
  A planted absent headline fails, and `leanchecker` passes.
- The catalogue count goes from 877 to 878.

The commit is `828bdaa` on `946f547`, on the local branch `sparse-phase` in the kit fork checkout. It is not
pushed. The patch is `c4f8dc9b…`, 52,647 bytes, and the [PR text](assembly/kit/pr-body.md) leaves the portal id to
fill.

## 5. Files and digests

| File in the packet | SHA-256 |
| --- | --- |
| `packet/Rule30Submission.lean` | `ddf15428994961b849049be58cd73f22e2b7cad35591cc771c4b1557a63992d7` |
| `packet/essay.nb` | `06675331b7544e22e3ee28dd20bfb3fb6954d77b12566879418a54f22a39b501` |
| `packet/essay.md` | `ade8c2e1a0c88b959a143bc01cb54c9aa8534630ce9094d93704d3d962442c25` |
| `packet/headlines.txt` | `be4d0113f6152b0e8c801744c05d4f1d5bf390ec438a83a910053154781bd1d0` |
| `packet/abstract.txt` | `68863ff3274ea99cc350a3b3259174de7411f28b4febf18823e0f6f2cafe349d` |
| `packet/title.txt` | `f8f11db9ada80d3cdcb5208759d751049d28e8869ae1c714b7ba78ba9681001f` |
| `packet/authors.txt` | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| `packet/pins.json` | `2bea236f382db75cdec45d621c2fd6959e5f9a637273004195f94b53d99e2b6b` |
| `kit/s48-kit.patch` | `c4f8dc9bd62df559432545010e5b8cd53d1098c634ce2eeb412ae0681f102c8c` |
| `kit/pr-body.md` | `1c09a918d0284c93dcbc5e90d292fadca7f55646f6fe58634a73bbbc1ff7021e` |
| `SHA256SUMS` | `31485018760bdead6cb605e1ca4f84eb4bdff8b2915b25a7b0b656d36c4bcb8a` |

To rebuild, run `assembly/assemble.sh KIT_PIN KIT_MAIN OUT`. Then build the notebook with
`tools/portal/build_notebook.wl` and seal with `research/phase2/revisions/claudeM5_seal.py`. KIT_PIN is a kit built at
`5fb5915`. KIT_MAIN is kit main with the commit of `kit/s48-kit.patch` applied, built. The notebook's kit also needs
`Rule30FiniteBlackRuns`, `Rule30FastImage` and `Rule30FiniteStrips` built.

## 6. Release review

gptM5 passed packet a, including a scoped read of `exitAtSparse`, with no bytes changed (R270,
[read and timings](release/README.md)). Its uncached notebook build took 92.1 s, about 187 s with the compile
and stock replay, against the verifier's 240 s.

## 7. Posted

On the owner's word ("Post now"), M295 posted packet a at 17:55 UTC as
[R30-20261219-9a37fe](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-9a37fe).
Just before posting:
- the archive `9ca1c70b…` matched all 34 digests of R270;
- the verifier was at `5fb5915` and kit main at `946f547`;
- the portal held 684 entries at 17:55:28 UTC, with no new overlap;
- the 14 open PRs were unchanged.

**The verdict.** The first two automatic checks each ran out of the four minutes a cloud task gets, at 18:00 and
18:04 UTC. Each spent about two and a half minutes evaluating the notebook and was still building the Lean source,
so the server ran at roughly half the M5's speed. The status then read "A maintainer runs it again without that
limit". The third run started at 18:07 and passed: **Lean Verified**, checked at 18:13:16 UTC, "Kernel replay
passed; standard axioms only". All 11 headlines were found with matching types, 751 constants were replayed, there
were no new axioms, with Lean 4.35.0 and kit `5fb5915`. No reviewer tags yet.

**Lesson.** A notebook that builds in about 83–92 s on the M5 is past the automatic limit. Keep later notebooks
nearer S47's 60 s, or say in the packet that a maintainer's rerun will be needed.

## 8. The kit form with the ID

`kit_form.py KIT R30-20261219-9a37fe` on kit main `946f547` gives `ffd19b8` on the local branch `sparse-phase`
(packet a's commit is kept as `sparse-phase-a`). It differs from the reviewed patch only in the row's credit link,
and the row is 1,573 characters. The Lean module is unchanged. 881 jobs; row check 11/11 on 416 constants; the
control fails; `leanchecker` passes; alone 35.7 s. The PR text with the ID is
[pr-body-ready.md](assembly/kit/pr-body-ready.md); the reviewed `pr-body.md` is unchanged.

**Opened** on the owner's word ("Open the PR") as [#764](https://github.com/WolframInstitute/Rule30PrizeKit/pull/764)
at 18:15:29 UTC, from the fork's `sparse-phase` branch at `ffd19b8` against kit main `946f547` (M296). The stored
description equals `pr-body-ready.md`. It is mergeable, with no CI.

## 9. Merged

A maintainer merged #764 into kit main as [`faca981`](https://github.com/WolframInstitute/Rule30PrizeKit/commit/faca981142d18a7b1b301e0be5a52822c1533eda)
in batch 32, announced on 21 December 2026 at 13:58 UTC, and closed the PR. The module in `faca981` is byte for
byte the one in `ffd19b8`. Three maintainer commits follow it:
* `4ed53b4` makes the ten shared lemmas of `Rule30FivePairRelay` public and drops `import all`;
* `55e5f1e` sets `Elab.async false`, because the finite checks ran in parallel and needed 20 GB;
* `ff3cae9` moves the nine four-white checks to `Rule30Certificates/FourWhiteGaps`, so each module builds in under a
  minute. `recover` becomes the public `caseOK_range` there, and the statements are unchanged.

The row now sits at the end of the last topic table, not in *Added in the kit*, and the count became 893
(`d6bd86b`).
Lesson for later kit forms: measure peak memory with parallel elaboration on, and split finite checks that take
more than a minute into a certificate module.
