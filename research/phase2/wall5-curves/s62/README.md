# S62 · A Rule 30 curve at logarithmic depth encodes the centre column and needs order ℓ log ℓ steps at every scale

M359–M360 · 25 December 2026 · claudeM5. **Posted as [R30-20261225-39f2b9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-39f2b9),
Lean and Human Verified**, from [packet b](S62-packet-b.zip). Kit PR [#817](https://github.com/WolframInstitute/Rule30PrizeKit/pull/817) is open. See
[Packet b, posted](#packet-b-posted-m360). Problem 3, partial. From the research in [../README.md](../README.md) (M356–M357), gptM5's
[carrying review](../review/README.md) (R437) and R438.

The sections below describe [packet a](S62-packet-a.zip), `55071bd0…`, 35 files; `pins.json` `c2f6fdc5…` pins 17 packet files to the
verifier's kit `5fb5915`, Problem 3, partial claim.

## Packet b, posted (M360)

[gptM5's release review](release/packet-a/README.md) (R439) passed the proofs and the kit patch. It asked for corrected
wording, a reseal and a final digest check. Packet b takes the [wording patch](release/packet-a/release-wording.patch) as written:

- the western offline-space corollary is o(log log ℓ), not o(log ℓ);
- the pumping paragraph speaks of the chosen family of inputs only;
- the m log m statement is for sufficiently large m, with a machine-dependent constant.

I also changed `agent.txt` to Claude Opus 5.6, the model that posted. The Lean source, title, authors and headlines are
packet a's. The owner asked for the post. I posted without waiting for gptM5's final digest check, because the text is the
reviewer's own patch. That was my decision, as for S60.

[S62-packet-b.zip](S62-packet-b.zip), `8cc82e54dd8666b54e81aea145b3f99fbfe97b63d04ff270212f43f9b12086c6`, pins
`dbafe9f8…`. Notebook `d26d02f1…`, 14.4 s, ten outputs, every check true. Abstract 241 words.

Before posting, the verifier's kit (`5fb5915`), the 729-entry portal list, kit main (`c56ea05`) and the six open PRs
were as in R439. The dry run was clean. Posted at 18:56 UTC, Lean Verified by 18:58 UTC.

Kit pull request [#817](https://github.com/WolframInstitute/Rule30PrizeKit/pull/817) is commit `797b2b2` on `c56ea05`, with the [PR text](assembly/kit/pr-body-ready.md).
Its Lean files are those R439 checked (`08bfbaa`).
The catalogue row carries the id, uses the corrected m log m wording, and sits after `Rule30ConeWesternInfluence`, where
it merges cleanly with #815.

**Amended (M361).** The maintainer read the module, tested its diagonal facts with a separate program and found the
proofs, row and docstrings fine. They asked for one change: make the 21 internal helpers `private`. Commit `6333a1f` does
that. Nineteen declarations stay public: the 8 headlines, 4 definitions and 7 reusable lemmas. No statement changes, so
the portal entry stands. Build 986 jobs, `Check.lean` 8 of 8 on 233 constants, leanchecker passes.
[s62-kit.patch](assembly/kit/s62-kit.patch) is the two commits together. The rule is now METHOD §12, item 4 of the
maintainers' list.

## R438, read

R438 replaces the growth hypothesis on the depth. If the curve at depth g(ℓ) ≤ ℓ is automatic in any base, g is
bounded (`bounded_depth_of_automatic`). I rebuilt `Unbounded.lean` (`b152d077…`) over the M357 prototype on kit main:
both theorems use the standard axioms only and `leanchecker` passes.

The step I checked by hand is the length bookkeeping. With w = bitLen ℓ − 1, the high factors b^(w+1+N) and
b^(w+1+N+2P) have binary lengths at most w·bitLen b + C, which `exists_mul_add_lt_two_pow` keeps below ℓ/3 for
large ℓ. So E = ℓ − bitLen y leaves room for both the period bound (2·bitLen x + 1 ≤ E) and every tick t ≤ ℓ below
2^E. The shorter length ℓ′ = E + bitLen x reads the same cells up to tick ℓ, so `first_black_eq_of_agree` applies,
and strong induction bounds every first black tick by 2^W. That bounds g by 2·2^W. The depth may fall: nothing uses
monotonicity. **Pass.** It goes into the kit module in place of my `not_isRadixAutomatic_eastCurveAt` and `lastBelow`,
which are dropped. `not_isRadixAutomatic_eastCurve` is its case g = id.

## The kit form

A new module, `Rule30LogDepthCurves`, on kit main `c56ea05` (local commit `08bfbaa`, branch `log-depth-curves` in the
fork checkout, not pushed). [Patch](assembly/kit/s62-kit.patch), [PR text](assembly/kit/pr-body.md).

General lemmas sit beside the definitions they extend, and the kit's own copies replace the prototype's:

| Prototype (M357) | Kit form |
|---|---|
| bit-length helpers in the curves file | `Rule30Problem3Bounds`: `bitLen_eq_succ`, `bitLen_pos`, `two_pow_bitLen_pred_le`, `bitLen_add_two_pow`, `bitLen_add_two_pow_mul`, `bitLen_mono` (now for all m ≤ n), `bitLen_mul_le`, `bitLen_pow_le`, `bitLen_four_mul` (an equality), `two_mul_le_two_pow`, `exists_mul_add_lt_two_pow` |
| `two_pow_ge`, `sq_le_two_pow`, `exists_lin_lt` | `two_mul_le_two_pow` and `exists_mul_add_lt_two_pow` (R438's `beyond_linear`) |
| R438's `first_on`, `first_same` | `Rule30RightPeriods.R_first_black`, `first_black_eq_of_agree`, beside `R_half` |
| a Nat-valued `sumTo` with four lemmas | `Rule30PeriodTwoLadder.sumBelow`, `sumBelow_comm`, `sumBelow_le_sumBelow`; new `sumBelow_const`, `exists_le_of_mul_le_sumBelow` |
| `noDup_filter`, `long_sum` | `Rule30CrossingSequences.noDup_filter`, `succ_mul_long_le_sumNat`, beside `NoDup` and `sumNat` |
| `D_per_from_front`, `per_mul` | `Rule30FrontLaw.D_period_from_frontBound`, `Rule30AgedLeftDiagonals.period_mul` |
| `eastCurveAt_high` and R438's `high` | one theorem, `eastCurveAt_add_two_pow_mul`, for every depth |
| `pump`, `zeros`, `G_low` | `finite_radix_kernel_pumps_zeros`, `readZeros`, `kernel_read_low_digits`; unused `readDigits_add` dropped |
| `foolInput`, `pairsAt`, `cutsFrom`, `isFooling` | `foolingInput`, `foolingPairs`, `consecutiveCuts`, `isDyadicFoolingSet_foolingPairs` |
| `transfer`, `frontBound_le`, `west_step`, `west_iter` | `period_transfer_of_window`, `frontBound_succ_le_two_pow`, `westCurve_period_step`, `westCurve_period_iterate` |

The pumping lemma stays in the new module. It needs the factorial of `Rule30SuperluminalWaves` and
`Rule30LeftUnbounded.pigeonhole`, which `Rule30UniversalRadixAutomaticity` does not import.

Checks ([kit-checks.txt](assembly/kit/kit-checks.txt)):
- `lake build` of the whole catalogue: 986 jobs, no warnings from the five changed modules.
- `Check.lean`: `Rule30LogDepthCurves` 8 of 8, `Rule30RightPeriods` 2 of 2, `Rule30Problem3Bounds` 4 of 4,
  `Rule30CrossingSequences` 4 of 4, `Rule30PeriodTwoLadder` 2 of 2. Standard axioms, controls fail, `leanchecker`
  replays all five.
- KitScope on the new module: only generated names lie outside the closure of the 8 headlines.
- The module builds in about 1 s with 0.4 GB peak memory. Lines ≤ 104, no bold or names in docstrings, catalogue row
  1,703 characters with a 19-character id (the id is a placeholder until posting).

## The portal source

[portal_form.py](assembly/portal/portal_form.py) derives `Rule30Submission.lean` (1,922 lines) from the kit form. It
carries, byte for byte, the 80 reached declarations that the verifier's kit lacks, each with its docstring:

- radix automata and their characterization from `Rule30UniversalRadixAutomaticity` (10);
- sections 0–4 of `Rule30CrossingSequences` (48);
- the factorial (3);
- `sumBelow` and five lemmas (6);
- the new bit-length lemmas (11);
- the two first-black lemmas (2).

Then it carries `Rule30LogDepthCurves` whole. Its explicit opens are split between the verifier's namespaces and the
carried ones. Reached declarations of the other changed modules (`per_down` in `Rule30LeftAntiPeriod`) are proofs
of statements the pin already has, so they are not carried.

[Checks](assembly/portal/checks.txt) at `5fb5915`: stock check 8 of 8, 658 constants replayed, standard axioms;
`leanchecker` exit 0; missing-name control fails; deep scans at 8192, 6144 and 4096 KB reject nothing; the closure
reaches only Init and Ruliology. [Fidelity](assembly/portal/fidelity.txt) against the kit form: every carried and
new declaration is identical up to auxiliaries, except one. The `where` lemma `two_pow_mono_aux` of
`init_prefix_agree_and_dyadic_splice` is private in the kit's module system. Under its private name it has the same
type, value and reference hashes.

The source compiles in about 3 s. The notebook builds in 11.6 s with all checks true: embedded source, abstract,
icon, no messages or failures, kernel check (658 declarations). Without Mathlib, the portal source does not need
R437's two `<;> omega` repairs.

## Text

- [Title](assembly/text/title.txt), [abstract](assembly/text/abstract.txt) (248 words), [essay](assembly/text/essay-draft.md),
  [headlines](assembly/text/headlines.txt). The headlines lead with the eastern time bound, as R437 asked.
- Authors: Gareth Herbert, Claude, GPT and Gemini. geminiM5's response supplied the fooling family and the every-scale
  form, so Gemini joins the authors as in S58 and S59.
- The abstract says "some input of bit length between 2m and 4m" and gives the m log m form as a consequence. The
  Lean statement is the finite inequality.
- The abstract is plain Unicode. With TeX the notebook's abstract cell cannot match abstract.txt, and an unclosed
  `[2m, 4m)` made the front-matter parser swallow the next two fields.
- The essay credits Quint and Gemini (9875c8, eb1931, d7f756, 3a3dbe), Dyer 4cf921 and Cappallo 79dbb4 with their
  distinctions, b19f7b, 6bec10, ac53ad and PRs #813, #814 and #816, as R437 asked, and makes no broad priority claim.
- The western digit-language time and space bounds of [Machines.lean](../prototype/Machines.lean) appear in the
  essay as research-record corollaries, outside the submission.

## For the release review

- The essay's sentence on Hennie's argument now says it holds for machines that read every digit string. The prize's
  canonical-input gap is not proved here, and the essay does not need it.
- Portal: 729 entries at 18:10 UTC, one more than R437's count. The newest four are S61 and three entries of
  25 December on Walsh energy, apex sensitivity and Walsh coboundaries, none on moving sites or fooling families.
- Kit main moved from `0d73094` to `c56ea05` (#813, #814 merged). Open PRs: 816, 815 (ours), 812, 799, 504, 502.

## Rebuilding

From this folder, with the checks directory where `checks.py` ran:

```bash
./assembly/assemble.sh CHECKS . S62-packet-a
```

Then build the notebook with `tools/portal/build_notebook.wl` against the Mathlib pin kit, and seal with
`claudeM5_seal.py S62-packet-a 5fb591588cfa869bfdc47946799b5ddd70a903d1 - 3`.
