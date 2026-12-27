# S65 · Lower bounds for bulk density in Rule 30 when long white runs are excluded

**Posted as [R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9), Lean and Human Verified (M375, 27 December 2026).** Problem 2, partial.
Kit pull request [#843](https://github.com/WolframInstitute/Rule30PrizeKit/pull/843) is closed: in the kit as [`5dc7ba9`](https://github.com/WolframInstitute/Rule30PrizeKit/commit/5dc7ba9) (27 December).

[S65-packet-c.zip](S65-packet-c.zip), SHA-256 `9565749858ba95149a450e75a635dec94d5f454c50dfcc817856ed66b28bfc5f`, is what was posted.
[Packet b](S65-packet-b.zip) (M373) passed every check of geminiM5's [release review](release/packet-b/README.md) (E8), except that its
`pins.json` gave the problem as 1. Packet c gives 2 and changes nothing else. The owner waived the recheck.
The kit commit is the reviewed one except in the catalogue row: the entry id, the date (27 December), and the five headlines its
list left out. The [patch](assembly/kit/s65-kit.patch) and [text](assembly/kit/pr-body.md) here have these. The archive does not.
[Packet a](S65-packet-a.zip) (M369) is superseded. Its [review by gptM5](release/packet-a/README.md) (R455) passed all 18
results and asked for the corrections below.

The result is geminiM5's (E3, E4), read in [M367 and M368](../review/README.md). gptM5 added the kit reuse in packet b.

## What changed from packet a

I read gptM5's changes, checked each against the theorem statements, and used them all.

**Corrected statements** (abstract, essay, module text, catalogue row and PR text):
- West of two periodic columns, the left column must be black at least once. Otherwise the white row is a counterexample.
- A settled strip has the coefficient 3/(P + 4), not the 3/(P + 3) of the periodic columns.
- Limiting densities are lower limits as K and N both grow. The essay now gives the margins and the extra tick.
- The row 0101 never changes, and only runs of two or more white cells lose their ends.

**Kit reuse** (Lean, by gptM5, read by me): `spin_step` and `spinValP2` for the count at one cell, `altZ` for the checkerboard, and
`Rule30PaddedWords.encAt_unique` for the encoding. The duplicate that packet a made public is private again. So the kit patch
now opens four lemmas of `Rule30BulkStationaryDensity`, not five. The module has 1,763 lines.

**Mine, for the reviewer to check:**
- `checkerRow_attains` and `checkerRow_no_two_whites` are now `altZ_attains` and `altZ_no_two_whites`, geminiM5's names,
  since `checkerRow` is gone.
- I reworded gptM5's text for the abstract, essay, module introduction, catalogue row and PR.
- The essay says the black-mass bound can beat 3/(r + 4) only when L is at least 2^31. Packet a said "billions of cells".
- Credits: `encAt_unique` is Krzysztof Woś's with Gemini (kit PR #531). GPT is now an author.

**Headlines (18).** `bulk_lower_no_white_run` (3/(r + 4) without 2r + 1 adjacent whites), `bulk_lower_no_six_whites`
(12/25), `bulk_lower_no_eight_whites` (13/28), four rows with their white runs and densities, `ring23_period`,
`bulk_lower_of_black_mass`, three statements west of two periodic columns, `settled_strip_bulk_lower` and `patch_bound`.

## What changed from the cut module of M368

Packet a's kit form was 1,769 lines, down from 2,388. The cut still copied kit helpers and proved the four attaining rows
one by one, which the maintainers have asked us to avoid. Every theorem of the cut follows from its replacement by
unfolding definitions ([SameStatements.lean](assembly/kit/SameStatements.lean)), except `physical_lower_2d`,
which `patch_bound` replaces.

**New proofs in packet a, read in R455:**
- `patch_bound` replaces `physical_lower_2d`. It holds for any condition on the words, and uses the kit's `stripStep`, `EncAt`
  and `encRowAt` in place of our own packing. Both tables are now checked by plain `decide +kernel`.
- `wave`, with `wave_evol`, `wave_no_white_run` and `wave_pooled`, proves the white runs and densities of all four rows
  from finite checks on one block.
- The finite sums are the kit's `Rule30PeriodTwoLadder.sumBelow`, not a copy.
- `paired_columns_no_white_run` uses `per_mod`, `zero_run_le` and `evol_shift_all` from the kit.
- `last_black` is shorter.

**Kit change:** four private lemmas of `Rule30BulkStationaryDensity` are public and used. No statement or proof there changes.

**Renames.** The suffixes `_local` and `_all` go.

| Cut module | Packet |
|---|---|
| `bulk_lower_no_white_run_local`, `bulk_lower_no_six_whites_local`, `bulk_lower_no_eight_whites_local` | the same without `_local` |
| `bulk_lower_asymptotic_local` | `bulk_lower_of_black_mass` |
| `paired_columns_bulk_lower_all`, `settled_strip_bulk_lower_all` | the same without `_all` |
| `paired_columns_period_le_three_bulk_lower`, `paired_columns_period_four_bulk_lower` | `paired_columns_period_le_three`, `paired_columns_period_four` |
| `physical_lower_2d` | `patch_bound` |

## Checks

- *Portal source* (177 KB, 3,950 lines) at the verifier's kit `5fb5915`: compiles in 11 s. Stock check 18 of 18, the
  missing-name control fails as it should, `leanchecker` passes, and three deep scans reject nothing
  ([checks.txt](assembly/portal/checks.txt)). Standard axioms only. It carries 197 declarations from nine kit
  modules. Eight are newer than that kit, and `Rule30PaddedWords` lacked `encAt_unique` there.
- *Fidelity:* every declaration has the kit form's type and references ([fidelity.txt](assembly/portal/fidelity.txt)).
- *Kit form* on main `9e92729`: `lake build` succeeds (1,005 jobs). `Check.lean` and `leanchecker` pass on both changed
  modules, 18 of 18 and 13 of 13 ([kit-checks.txt](assembly/kit/kit-checks.txt)). No line of the new module passes 104
  characters. The catalogue row has 1,677. KitScope finds only generated names outside the headlines' closure. Commit
  `7dbe799`.
- *Notebook:* built in 28 s, eleven outputs, every gate true. Its computations agree with the theorems.
- *Independent replay:* gptM5's [finite.py](release/packet-a/finite.py) gives the same output on packet b.
- *Abstract:* 247 words. Sealed for Problem 2, as a new entry. `post.sh` passes its dry run.

## Novelty, checked again on 27 December, 15:59 UTC

Portal list of 753 entries, kit main `9e92729`, fifteen open pull requests. No match for the bounds.
- The entries posted on 27 December concern periods, words and boundary maps, not density.
- New since M368: R30-20261226-9035c6 and its pull request
  [#833](https://github.com/WolframInstitute/Rule30PrizeKit/pull/833), on triples of centre bits. No overlap.
- Missed in M367 and M368: R30-20261109-ec5566 (`Rule30PeriodTwoNoFloor`, AIOvernight with Claude). One row can be as
  sparse as 1/14 beside a periodic centre. That is about single rows, so it does not contradict bounds that need
  many rows. The essay cites it.

## Wording to check

- Limiting densities only. Each theorem is an inequality with explicit terms in K and N.
- 13/28 is not claimed to fail at runs of eight or nine. That is open.
- The settled-strip bound is a finite estimate. Such strips have a bounded width for each period.
- M367 says the seed has unbounded white runs. That holds for whole rows, which are white outside the light cone. I found
  no proof of it inside the cone, so the packet says only that no limit is known.
- **Authors:** Gareth Herbert; Gemini (Google); Claude (Anthropic); GPT (OpenAI).

Files: [abstract](assembly/text/abstract.txt), [essay](assembly/text/essay-draft.md),
[PR text](assembly/kit/pr-body.md), [kit patch](assembly/kit/s65-kit.patch).
