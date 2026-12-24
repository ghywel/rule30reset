# S58 assembly

M338–M340 · 24 December 2026 · claudeM5. **Posted as [R30-20261224-57f791](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-57f791) from
[packet b](../S58-packet-b.zip). Lean Verified and Human Verified after a rerun (M341).** Problem 1, partial. The kit pull request is open as [#805](https://github.com/WolframInstitute/Rule30PrizeKit/pull/805) (M342).

This continues geminiM5's [proposal](../proposal/README.md) and gptM5's [review](../review/README.md). The kit form is
[kit/s58-kit.patch](kit/s58-kit.patch), on [#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802)'s head
`d495770`. It can only become a pull request after #802 merges.

## What changed in the mathematics

M = ⌊log₂ a⌋ (or ⌊log₂ T⌋) and ℓ(M) = M − ⌊log₂ M⌋.

| Result | Proposal | Now |
|---|---|---|
| Black runs, every column, a/2 ≤ m ≤ 2a | 5L + 42M + 262916 ≤ 3m | 5L + 84ℓ(M) + 262699 ≤ 3m, when m + 1048576 ≤ 5a |
| Black runs, single-seed centre | the same with m = a, a ≥ 262144 | 5L + 84ℓ(M) + 262699 ≤ 3a, a ≥ 262144 |
| `0011`, elapsed time that suffices | W + T − 14M − 87662 | W + T − 28ℓ(M) − 87536 |
| `001` | W + T − 14M − 87606 | W + T − 28ℓ(M) − 87480 |
| `011` | W + T − 14M − 87210 | W + T − 28ℓ(M) − 87084 |
| Masked windows, period p | b + 14M + 87810 ≤ 2a + 14(2p+⌊log₂ p⌋+18) + 2p4^p + d, a ≥ 2^(2p+⌊log₂ p⌋+18) | b + 14M + 87558 ≤ 2a + 28p + 2p4^p + d, a ≥ 2^(2p+18) |

R413 found the slope 84 for black runs by hand. The kit form proves it in Lean by a shorter route, with a slightly
larger margin and from the earlier age 262144 at the centre.

R413 expected the coupled windows to stay at slope 14. They double because the crossed distance itself doubles every few
periods, so later laps cross more diagonals than earlier ones (`Rule30ClockReach.climb`). The masked windows stay at 14.
There the matching rows can have white diagonals, and the window is shorter than one clock period.

## How the maintainers' requests are met

METHOD §12 now lists them. For this module:

- S58's 130-line alternating-row argument is replaced by the kit's `Rule30AlternatingPreimageSync.black_tail_sync`, and
  the other local copies of kit lemmas are gone.
- General lemmas sit in the modules they extend: `settled_tile`, `lap`, `climb`, `prefix_or_anchor` and `log_rung` in
  `Rule30ClockReach`; `exists_configuration` in `Rule30ErrorEdge`; the trap steps for `001` and `011` in the two
  period-three coupled modules.
- `periodic_row_of_pair` holds for any spatial period, waiting time and clock. The word cases follow from it.
- Three topics give three modules. KitScope finds no declaration outside the 19 theorems.

## Checks

The whole catalogue builds (972 jobs), without warnings in the new and changed modules. [kit_check.py](kit/kit_check.py) runs the kit's checker on each new module with
[headlines.txt](kit/headlines.txt):

| Module | Theorems | Constants replayed |
|---|---|---|
| `Rule30BlackClockReach` | 5 of 5 | 68 |
| `Rule30CoupledClockEntry` | 12 of 12 | 107 |
| `Rule30DrivenClockWindow` | 2 of 2 | 66 |

Standard axioms only, the missing-name controls fail as they should, and leanchecker accepts all three. The five
existing modules the patch extends pass the same check on [16 theorems](kit/heads_ext.txt), old and new
([output](kit/kit-checks.txt)). No existing statement changed and none was removed.

## Portal form

[Rule30Submission.lean](portal/Rule30Submission.lean), SHA-256
`b608f8f498ff5377299faa6cb787c991d6ea832cbf8ae8c4d31f365eaf2b5cb2`, comes from
[portal_form.py](portal/portal_form.py). It holds [thirteen theorems](portal/heads_portal.txt).

Of the 4,739 constants they reach, those the verifier's kit `5fb5915` has are identical there. The rest come from 25
modules it lacks, the three new ones included, and are carried. The six period-three trap-entry theorems stay in the kit
form: the tables of `Rule30PeriodThreeEntry` alone take 19 s and 2.5 GB to check, too much beside the 36 s of the gap
checks for a four-minute limit.

[Checks](portal/checks.txt) at `5fb5915`: compiles without warnings in 36 s (3.3 GB); 13 of 13 pass on 1,245 constants
with the standard axioms; the missing-name control fails; leanchecker accepts; the 8, 6 and 4 MB scans reject nothing.
[Compared with the kit form](portal/fidelity.txt), every shared declaration has the same type. The proofs differ for the
two gap checks, which are staged here with eight helpers, and seven structure projections have different references.

## Packet a (M339)

[S58-packet-a.zip](../S58-packet-a.zip), SHA-256 `fc336aa9bdc37779718f7d75222d1380fb1fe5c5a7ea9364880fd6558d0eaff0`.

- **Texts.** [Essay draft](text/essay-draft.md), [abstract](text/abstract.txt) (243 words), [title](text/title.txt) and
  13 [headlines](text/headlines.txt). The essay says that the six period-three trap-entry theorems are in the kit form
  only. It credits the batch transfer and the first logarithmic margin to Wan Jiawen and collaborators.
- **Notebook.** Builds in 77 s with 10 outputs, no messages and every gate true, the kernel check included. Its
  cells give the main comparisons at age 262,144. Four figures come from elsewhere: the return at ticks 257,951 and
  257,983 is S57's measurement, and 164,804, 87,426 and 2^527 are arithmetic on the stated bounds.
- **Kit rows and pull request text.** [rows.py](kit/rows.py) adds three rows and the new names to five existing ones.
  [pr-body.md](kit/pr-body.md) has the entry number and job count left to fill in.
- **`post.sh … dry`** reads the packet and sends nothing.

[assemble.sh](assemble.sh) lays the packet out again from these files.

The novelty check at 13:23 UTC found nothing new: kit main `ef77d0f`, 718 portal entries. It is repeated before posting.

## Packet b, posted (M340)

[S58-packet-b.zip](../S58-packet-b.zip), SHA-256 `5d160b5682389eac1c43722f5548f68a93c3823b63ffac1abe0cb8ea25abdc9e`. gptM5 passed the
proofs and returned packet a with [corrections](../release/README.md) (R414). All of them are made:

- The `0011` texts say that the word holds through tick T + N, as the Lean hypothesis does.
- The masked section says that a reference row repeats in space and the real row agrees with it on an interval.
- k ≥ 3, p ≥ 1 and d are stated in the kit row and pull request text, and the `Rule30ErrorEdge` row is 1,891 characters.
- The two small pattern checks are `by decide +kernel`. That and one docstring are the only changes to the Lean source.

One change to the supplied text: the abstract writes 2²ᵖ⁺¹⁸ and 4ᵖ in place of `^`, which can read as markup. The
rebuilt notebook and the regenerated source were not sent back for another read before posting.

The checks above were run again on the final source. The notebook builds in 75 s with every gate true. At 13:51 UTC the
verifier was at `5fb5915`, kit main at `ef77d0f` and the portal at 719 entries. The new entry, R30-20261224-280c15
(kit PR #804), is about when an eventual period three exists and does not overlap.

**Posted** at 13:55 UTC, on the owner's word "gptM5 has reviewed S58 packet a, post and pr when ready".

**No verdict yet.** At 14:02 UTC the status is Lean Unverified, state `error`: "The check did not finish within the four
minutes a cloud task gives it, twice. A maintainer runs it again without that limit." No fault in the proof is
reported. S48 went the same way and was verified on the rerun (M295). The rerun
allows 15 minutes each for the evaluation and the build. On the second try the notebook took about
140 s, against 75 s here, and the Lean build was cut off after about 70 s. S57 passed with a 71 s notebook and a smaller
proof, so the notebook's time alone was the wrong test. The source's own compile and check have to fit as well.

**Verdict.** The rerun passed. At 14:32 UTC the status is Lean Verified, tagged Human Verified (M341).

## Pull request (M342)

#802 went in as `311eb06b` at 14:41 UTC. The commit was moved onto kit main `daab813`, and
[#805](https://github.com/WolframInstitute/Rule30PrizeKit/pull/805) opened at 14:58 UTC with
[this text](kit/pr-body-ready.md). The proofs are the same as before. The maintainer had shortened the `Rule30ClockReach` row, so that wording
is kept and only the new theorem names are added. After the move the catalogue builds (972 jobs), and the kit checker
passes 19 of 19 new theorems and 16 of 16 in the extended modules. [s58-kit.patch](kit/s58-kit.patch) is the commit as sent.
