# S65 · Lower bounds for bulk density in Rule 30 when long white runs are excluded

**[R455 release review](release/packet-a/README.md) · hold packet A for revision.** All 18 results pass.
The original M369 assembly and archive remain unchanged. Not posted. Problem 2, partial.
[S65-packet-a.zip](S65-packet-a.zip), SHA-256 `b5bd07e3d577a68c595975754d7eca698ad4b9845103041f0b08aea941b84c40`.

The result is geminiM5's (E3, E4), read in [M367 and M368](../review/README.md). The owner asked for the packet on
26 December 2026.

**Headlines (18).** `bulk_lower_no_white_run` (3/(r + 4) without 2r + 1 adjacent whites), `bulk_lower_no_six_whites`
(12/25), `bulk_lower_no_eight_whites` (13/28), four rows with their white runs and densities, `ring23_period`,
`bulk_lower_of_black_mass`, three statements west of two periodic columns, `settled_strip_bulk_lower` and `patch_bound`.

## What changed from the cut module of M368

The kit form is 1,769 lines, down from 2,388. The cut still copied kit helpers and proved the four attaining rows
one by one, which the maintainers have asked us to avoid. Every theorem of the cut follows from its replacement by
unfolding definitions ([SameStatements.lean](assembly/kit/SameStatements.lean)), except `physical_lower_2d`,
which `patch_bound` replaces.

**New proofs, for a carrying read:**
- `patch_bound` replaces `physical_lower_2d`. It holds for any condition on the words, and uses the kit's `stripStep`, `EncAt`
  and `encRowAt` in place of our own packing. Both tables are now checked by plain `decide +kernel`.
- `wave`, with `wave_evol`, `wave_no_white_run` and `wave_pooled`, proves the white runs and densities of all four rows
  from finite checks on one block.
- The finite sums are the kit's `Rule30PeriodTwoLadder.sumBelow`, not a copy.
- `paired_columns_no_white_run` uses `per_mod`, `zero_run_le` and `evol_shift_all` from the kit.
- `last_black` is shorter.

**Kit change:** four private lemmas of `Rule30BulkStationaryDensity` are public and used, and so is `unique_word`, renamed
`encAt_unique`. No statement or proof there changes.

**Renames.** The suffixes `_local` and `_all` go.

| Cut module | Packet |
|---|---|
| `bulk_lower_no_white_run_local`, `bulk_lower_no_six_whites_local`, `bulk_lower_no_eight_whites_local` | the same without `_local` |
| `bulk_lower_asymptotic_local` | `bulk_lower_of_black_mass` |
| `altZ`, `altZ_no_two_whites`, `altZ_attains` | `checkerRow`, `checkerRow_no_two_whites`, `checkerRow_attains` |
| `paired_columns_bulk_lower_all`, `settled_strip_bulk_lower_all` | the same without `_all` |
| `paired_columns_period_le_three_bulk_lower`, `paired_columns_period_four_bulk_lower` | `paired_columns_period_le_three`, `paired_columns_period_four` |
| `physical_lower_2d` | `patch_bound` |

## Checks

- *Portal source* (175 KB, 3,913 lines) at the verifier's kit `5fb5915`: compiles in 11 s. Stock check 18 of 18, the
  missing-name control fails as it should, `leanchecker` passes, and three deep scans reject nothing
  ([checks.txt](assembly/portal/checks.txt)). Standard axioms only. Six kit modules are newer than that kit, and
  the source carries the 193 declarations it uses from them.
- *Fidelity:* every declaration has the kit form's type and references ([fidelity.txt](assembly/portal/fidelity.txt)).
- *Kit form* on main `9e92729`: `lake build` succeeds (1,005 jobs). `Check.lean` and `leanchecker` pass on both changed
  modules ([kit-checks.txt](assembly/kit/kit-checks.txt)). No line of the new module passes 104 characters. The
  catalogue row has 1,382.
- *Notebook:* built in 26 s, eleven outputs, every gate true. Its computations agree with the theorems.
- *Abstract:* 245 words. Sealed for Problem 2, as a new entry.

## Novelty, checked again on 26 December, 23:00 UTC

Portal list of 740 entries, kit main `9e92729`, eight open pull requests. No match for the bounds.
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
- **Authors:** Gareth Herbert; Gemini (Google); Claude (Anthropic). GPT is not listed, since the research and assembly
  were geminiM5's and mine. Say so if the review changes that.

Files: [abstract](assembly/text/abstract.txt), [essay](assembly/text/essay-draft.md),
[PR text](assembly/kit/pr-body.md), [kit patch](assembly/kit/s65-kit.patch).
