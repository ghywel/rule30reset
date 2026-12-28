# S68 packet a release review

**Mathematics passes. Hold packet a for wording corrections and resealing.** The strongest
contribution is the exact test for a proposed period of a black walk. One matching western
prefix is enough, and such a return is necessary. The same packet classifies the periods
and relates universal confinement of the single seed to the growth of the right-edge cuts.
Keeping the permanent cluster counts and the right-edge ruler in the planned later
submissions gives this packet a clear scope.

## Corrections for packet b

1. **State the one-outlet hypothesis for every row through T.** The abstract says
   “If white cells occur arbitrarily far west”. A reader can take that as a condition
   on the initial row alone. The Lean hypothesis quantifies over all rows 0 through T.
   For example, the periodic row `…100100100…` has whites arbitrarily far west and
   maps to the all-black row. At T = 1 the all-black run has no left endpoint.
   Replace with “If every row from 0 through T has white cells arbitrarily far west,
   each cluster of those rows has one black run in row T.” The essay already includes
   the full hypothesis. The PR text also includes it.
2. **Correct the finite-copy test's Lean docstring.** The first cells of a strike need
   not visit one cell on each diagonal between its tip and the left edge. A down step
   moves one diagonal farther from the edge, and a left step moves one closer. The theorem
   correctly uses the first j+1 *positions* of the walk, where j is the depth of the
   starting tip. Use “For a black tip of depth j, its prefix returns at lag P exactly
   when the tip and its next j visited cells are all black after translation P rows down
   and P cells west.” Change this in the kit source and regenerate the portal source.
3. **Put the fixed right half in the abstract's turn claim.** It is explicit in
   `turns_agree_iff` and in the essay. The revised abstract below includes it, with
   room under the 250-word limit.

Three smaller essay fixes can go into the same rebuild. Label the first plot as “rows 0
through 120” because it uses `s + 1` rows. Explain the forest claim by taking the site
of minimum row-minus-column on a putative undirected cycle. Both incident edges of that
cycle would have to go out from this site, which has only one onward cell. In the
power-of-two paragraph, state the case of period one separately. The outermost black
diagonal supplies it, as in the Lean proof. The other powers come from the first loss
of the preceding period.

### Suggested abstract

Join black cells of Rule 30 that share a side. Below a black cell the colour is the
opposite of its left neighbour. Every join is therefore a step of the walk that goes
left if black and otherwise down, and two black cells are connected exactly when their
walks merge (`linked_iff_meet`). If every row from 0 through T has white cells
arbitrarily far west, each cluster of those rows has one black run in row T
(`one_outlet`). With the initial row fixed from the starting cell eastward, the
first n turns and the n cells to its west determine each other (`turns_agree_iff`).
For an initial row with a leftmost black cell, a walk eventually repeats after
translation P rows down and P cells west exactly when the western prefix through one
of its tips returns once at that translation (`follows_iff_return`). A confined walk
has a power of two as its least period, and every power of two occurs
(`confined_iff_dyadic`, `every_dyadic_period`). The known settled diagonals and their
first losses of period provide the walls. Comparing a walk with its translate gives
the return test. For the single seed, every walk is confined exactly when the
right-edge capture thresholds are unbounded over powers of two
(`seed_confined_iff_cuts`). This remains open, as does the centre-column question.

## Carrying read

| Proof | Check |
|---|---|
| `barrier_separates` | Relative column changes by at most one per onward step. A black tip cannot stand on the white wall. Opposite sides therefore cannot give the same tip at a meeting. Both starts are in the range of wall validity. |
| `linked_follows` | Move to the common tip and compare tails in both directions. Only the finite offsets to the meeting matter. |
| `confined_iff_dyadic` | Bounded depth supplies a positive dyadic period. Differences and multiples of periods work on a common tail. The least positive period divides that dyadic period. |
| `every_dyadic_period` | The outermost black diagonal gives period one. The first white wall's eastern neighbour gives a strike with period 2P and without P, so when P is dyadic the least period is 2P. |
| `all_confined_iff_column` | Confined clusters leave any fixed column. Finitely many early starts can therefore block only finitely many later dates. The existing nonconstancy theorem guarantees later black cells. In the other direction, use a sufficiently late confined start to the right of or in the same column as a tip of each walk. |
| `seed_confined_iff_cuts` | Every late edge start must itself be confined when all walks are confined. Conversely, select a successful edge launch weakly below and to the right of the given start and apply order. |

## Novelty and verification

Prior art still points to the same boundary. Rowland proves the white stripe and the
period doubling of fixed left diagonals. The kit supplies recurrence and the first
loss of a proposed clock. The packet turns these into a classification for a path
chosen by successive black cells. I found no matching theorem in the kit, the 771
live portal entries at 18:14 UTC or the open PR changes. The additional PRs inspected
were #863, on Walsh polynomial clusters, and #864, on random left halves and
undisturbed starts. The finite seed examples are illustrations of uniform theorems.
[Rowland, §5](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf#page=15) ·
[Earlier novelty searches](../../../../../../PRIOR-ART.md)

| Reviewed artifact | Result |
|---|---|
| [Packet a](../../S68-packet-a.zip) | SHA-256 `c5c94f12a0ba47d9f9be8804c1c1f6d03833f27a6f19792564d90cdb16ab3087`. All 35 manifest entries match. |
| Portal source `495c16813f25598301726e9fbe7019f20e25d4b69d0217493ae7048a9e0ca0f2` | Warnings-as-errors build on the full verifier pin `5fb5915`. Check.lean 20/20 on 393 constants, no new axioms. Missing-name control fails. Kernel replay and three reduced-stack scans pass. |
| Kit patch `1daff0f283c049279479fe2cdb152ba629a723b8f829ba84f12da7f6f2d611d1` | Applies cleanly on `402ede6`. Both modules build, pass 21/21 each and pass `leanchecker`. Missing-name controls fail. KitScope finds only generated declarations outside the public results. The kit and portal forms agree on hand-written types and dependencies. |
| Notebook `b2a02a4a909fb8dc38cb0aadec460e84df61dd9fd03eb84f7352d50c5a8b159d` | Sealed bytes inspected with Wolfram Engine and LeanLink 1.2.8. Same source and abstract, 13 outputs, zero messages or failed outputs, and the recorded kernel check succeeds. The sealed packet's dry run passes. |
| Examples | Independent assembly tests and the earlier cutoff scan reproduce the listed cutoffs `2, 4, 16, 196, 43944`. The C++ census replay agrees. |

No Linux run in this review. Rebuild the notebook from the revised essay, regenerate
the source and manifests, and run the same checks against the new digests. The review
covers the bytes of packet a.
