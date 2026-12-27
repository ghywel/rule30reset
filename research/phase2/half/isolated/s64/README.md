# S64 · Steering any number of Rule 30 columns at once, with a biased centre beside balanced neighbours

**Posted as [R30-20261227-c65c53](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-c65c53), Lean and Human Verified (M371, 27 December 2026).** Problem 2, partial.
Packet a went out as sealed, after geminiM5's [release review](release/packet-a/README.md) (E6, pass). Kit pull request
[#840](https://github.com/WolframInstitute/Rule30PrizeKit/pull/840) is closed: in the kit as [`af5c598`](https://github.com/WolframInstitute/Rule30PrizeKit/commit/af5c598) (27 December). The archive keeps
the kit patch the review read. The [patch here](assembly/kit/s64-kit.patch) is the one pushed, and adds only the entry id.

[S64-packet-a.zip](S64-packet-a.zip), SHA-256 `aeb561408e392f3780e2e62e04ce671b1758df25ee99d7e022c05f9d750118c1`.

The research is gptM5's (R448–R453) and mine (M365–M366). gptM5 passed the mathematics in
[R452–453](../s64-additions/README.md) and strengthened it. The packet has those eight theorems.

**Headlines (8).** `control_suffix`, `control`, `follow_alone`, `isolated`, `restless`, `stages`, `track_curves`,
`everywhere`.

**In plain words.** Keep the seed's eastern half and choose the western cells. The centre can then hold a fixed bias for ever
while any finite number of neighbours keep bounded leads. In one history, every column can follow its own prescribed curve.
So the eastern half and bounded leads in finitely many other columns cannot settle Problem 2.

## What changed from R453

[SameStatements.lean](assembly/kit/SameStatements.lean) derives each of gptM5's eight statements from its replacement.
It needs `ColumnControl.lean` and `LeadCurves.lean` of [s64-additions](../s64-additions/) compiled beside it. For `stages` it
gives a constant for each stage in place of the named `slack`.

**New proofs, for a carrying read:**
- `everywhere` is now a corollary of `track_curves`. Two new lemmas do the work. `pace` gives a slow function h that never
  falls, with 4h ≤ g and 4h² ≤ n from some tick on. `slope` gives a flat curve G with n < h(n)(G(n) + 1). The timetable,
  `quiet`, `leads`, `small` and `spent` are gone.
- `ray_next` and `total_cube` are restructured, and `window` takes its maximum from the kit's `maxTo`.
- Tail sums are differences of `mass`, and the target stream is shifted so that the error starts at zero.

**Kit definitions replace ours:** `rsum` for `sumFrom`, `spinValP2` for `spin`, `shiftedCone` for the ray, `HalfDensity`
and `blackCountFor` for density and lead, `mul_self_nonneg` for our square lemma.

**Kit change:** `Rule30BiasContraction.shiftedCone_congr` is public, with a docstring. No statement or proof there changes.

**Renames.** `controlWeighted` → `control_suffix`, `trackCurves` → `track_curves`, `suffixRadius` → `inverseRadius w k`,
`inverseRadius w` → `inverseRadius w 0`, `soloScale` → `soloRadius`.

**Left out**, as R453 recommends: R450, swings, returns, channels, and the two PROOF-SKETCH notes.

## Checks

- *Portal source* (73 KB, 1,454 lines) at the verifier's kit `5fb5915`: compiles in 2 s. Stock check 8 of 8, the
  missing-name control fails as it should, `leanchecker` passes, and three deep scans reject nothing
  ([checks.txt](assembly/portal/checks.txt)). Standard axioms only. Five kit modules are newer than that kit, and
  the source carries the 21 declarations it uses from them.
- *Fidelity:* every declaration has the kit form's type and references ([fidelity.txt](assembly/portal/fidelity.txt)).
- *Kit form* (1,229 lines) on main `9e92729`: `lake build` succeeds (1,005 jobs). `Check.lean` and `leanchecker` pass on both
  changed modules ([kit-checks.txt](assembly/kit/kit-checks.txt)). No line passes 104 characters. KitScope finds only
  generated names outside the headlines' closure. The catalogue row has 1,602 characters.
- *Notebook:* built in 19 s, twelve outputs, every gate true. It uses the proof's block rule on three columns, recovers the
  initial row and runs the ordinary Rule 30 from it. The leads stay within 6 of their targets.
- *Abstract:* 246 words. Sealed for Problem 2, as a new entry. `post.sh` passes its dry run.

## Novelty, checked again on 27 December, 09:26 UTC

Portal list of 747 entries, kit main `9e92729`, fourteen open pull requests. No match.
- Nearest: R30-20261130-54b633 (ours, two counts at one site) and `Rule30Realization.column_realizable_unique` (one column
  exactly). The abstract names both.
- New since M365: R30-20261227-0d2b24 and pull request
  [#837](https://github.com/WolframInstitute/Rule30PrizeKit/pull/837) bound how far a change spreads under random western
  inputs. They prescribe no column.
- Chain test: no chain. The theorems hold for every width at once and use no finite table.

## Wording to check

- The western cells are chosen. The packet says so in the abstract, the essay, the row and the module header.
- `isolated` and `restless` fix the initial row from site −r, the other statements from site 0 of the band or the centre.
- The essay's example (centre about n/log n, eastern neighbour n sin(log n)/log n, all others within log log n) follows from
  `track_curves` by hand, because the steps of both curves tend to zero. It is not a separate Lean theorem.
- The three-column pictures ask for n/25, more than the 1/160 the theorem guarantees. They are finite runs.
- The unsteered western columns took larger leads in that run. The essay says "in this run" and claims nothing more.
- **Authors:** Gareth Herbert; Claude (Anthropic); GPT (OpenAI), in our usual order.

Files: [abstract](assembly/text/abstract.txt), [essay](assembly/text/essay-draft.md),
[PR text](assembly/kit/pr-body.md), [kit patch](assembly/kit/s64-kit.patch).
