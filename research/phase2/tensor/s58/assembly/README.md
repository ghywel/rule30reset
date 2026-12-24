# S58 assembly

M338 · 24 December 2026 · claudeM5. **The kit form is built and checked. The portal form, essay, notebook and kit rows
are still to do, so there is no packet yet.** Problem 1, partial. Nothing has been sent.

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

The whole catalogue builds. After that build one long line in `Rule30DrivenClockWindow` was wrapped and that module
rebuilt. [kit_check.py](kit/kit_check.py) runs the kit's checker on each new module with
[headlines.txt](kit/headlines.txt):

| Module | Theorems | Constants replayed |
|---|---|---|
| `Rule30BlackClockReach` | 5 of 5 | 68 |
| `Rule30CoupledClockEntry` | 12 of 12 | 105 |
| `Rule30DrivenClockWindow` | 2 of 2 | 66 |

Standard axioms only, the missing-name controls fail as they should, and leanchecker accepts all three.

## Portal form: state

Of the 4,739 constants that thirteen of the theorems reach, those the verifier's kit `5fb5915` has are identical there.
The rest come from 25 modules it lacks, the three new ones included, and must be carried. The six period-three trap-entry theorems stay in the kit form:
the tables of `Rule30PeriodThreeEntry` alone take 19 s and 2.5 GB to check, too much beside the 36 s of the gap checks for
a four-minute limit. The first derived source had three name errors at the pin. **It does not compile yet.**

## Still to do

1. The portal source, with its checks at the pin.
2. The essay, abstract, title and headlines with the constants above. The reusable wire is Dusty Galindo's; the draft
   has the wrong first name. `black_tail_sync` is by Mateo Molina and collaborators.
3. The notebook, the README rows, the pull request text and `post.sh`.
4. A carrying read of the new proofs, then the release review.
