# Scope and prior work for the carrying read

19 December 2026 · Problem 1 · [Proposal](README.md)

## The uniform statement

Fix a periodic column, any starting time T and any positive period p.
For an interval ending at a white discrepancy one turn apart, its length
is bounded by its own white count. This is a local statement, so two
discrepancies on separate turns bound two complementary arcs of one
clock. Convexity then gives a condition for a unique active phase on the
**original** clock for every white count. A split into two shorter
periods proves minimality, even when the shorter period starts later.
The prior finite cases, the finite checks here and their timing are
ingredients of this general result.

## Search and chain test

The kit was at [336d661](https://github.com/WolframInstitute/Rule30PrizeKit/tree/336d661/lean)
at the check. The portal snapshot at 15:03:40 UTC held 680 entries,
95 outside the kit. The screen covered titles, abstracts, targets and
headline names. Eleven open PRs were checked, with 26 discussion and
review entries and 67 changed-file diffs counting repeated paths. The
open list was #755, #754, #751, #750, #749, #748, #747, #739, #632,
#504 and #502. The proposal-stage search found no matching general
theorem. The carrying read and the final check should repeat the search.

Local searches used the individual headline names, sparse white, white
ticks, sparse period, fixed phase, single phase, active phase, changing
phase, two arcs, least period, masked Jen, first difference, diagonal
reversal, the kit module names and the related work in
[P152–P153](../../../../PRIOR-ART.md). The following are the substantive
overlaps.

* **White-count chain.** [Antipov](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-5a1e53)
  gives the seed-centre recurrence, including 97 for three whites.
  The [pulse relay](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-a963b5)
  transfers agreement. [FivePairRelay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FivePairRelay.lean)
  already has a backwards **segment** induction and a period bound at
  every finite-left site, with 23, 48 and 139 for two, three and four
  whites. [WallPotential](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean)
  already proves the moving-wall inequality, including the constants
  13 and 9. We use its actual agreement time in the induction. The
  large-k multiplier in the ceiling drops from 27/10 to 21/8.
  The first changes in the interval bounds are 139 → 82 and 380 → 223.
  The separate 48 → 47 improvement uses two turns of the complete word.
* **Uniformity decision.** Another certificate for three or four whites
  alone would extend a numerical chain. The proposal is the local bound
  for every k, and the implications for every k and every lag, with no
  further per-k tests. The two-arc argument uses any available segment
  bound via `NoSplit`. The two finite improvements belong with that
  argument. Do not submit them as individual results.
* **Other kinds of sparseness.** [S42](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-a16d2a)
  counts black dates. [Sparse isolated pulses](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261122-f1c87a)
  bound particular gap patterns. [Dyer's two-run classification](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-cacfbd)
  concerns one run of each colour. None supplies this split for arbitrary
  placements of the whites.
* **What was already known about phases.** [FiniteMaskedJen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean)
  supplies the discrepancy and its window. [WhitePhaseComplexity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30WhitePhaseComplexity.lean)
  already gives a complex white phase. [ExitPhase](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-3a8529)
  can refine the stride to p times q to freeze the next western bit.
  [Period three](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261108-261a30)
  and [period four](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261105-c13fb2)
  have special skeletons. [Driven-left observation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-5b95a1)
  already exploits a single free phase when supplied. Here the sparse
  inequality forces all other western phases to be fixed from T+p on
  the given stride. For p > 1 the very next phase is therefore frozen.
  [S47](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-89a0f5)
  chooses a common arrival phase for splits at all depths. It does not
  exclude changes at the other phases.
* **Open work.** [#747](https://github.com/WolframInstitute/Rule30PrizeKit/pull/747)
  addresses the wall rate. Recheck this one at review. Its proposed
  moving estimate 7r ≥ 45j+29 would change the later step to
  b + floor((45(floor(b/4)+1)+35)/7). If available with the required
  hypotheses, this would give 222 and 587 at five and six whites.
  This conditional calculation is outside the proposed Lean claims.
  [#751](https://github.com/WolframInstitute/Rule30PrizeKit/pull/751)
  adjusts white padding, and #502 and #504 concern white windows.
  The other open heads yielded no matching phase or white-count theorem.
* **Literature.** [Jen's adjacent-column obstruction, as summarized by MathWorld](https://mathworld.wolfram.com/Rule30PrizeProblems.html)
  is the background for the masked theorem. [Kopra](https://arxiv.org/abs/2202.13809)
  treats rapid left expansivity and Jen's type of obstruction for a
  larger class of automata. [Rowland](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)
  treats local nested structure and the right half. These searches give
  no claim of absolute priority.

## The separate diagonal candidate

The inverse XOR and propagation of a top-edge difference already occur
in the driven-left work above. [S47's kit module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean)
also supplies first-difference visibility. A separate proposal should
centre on what **one simultaneous change** lets an observer recover.

* [Delayed](../../tensor/Delayed.lean) and [Aligned](../../tensor/Aligned.lean)
  align the eastern bit with western depths read one tick earlier per
  step. At the first difference all accessible coordinates reverse.
  Every self-dual Boolean function distinguishes the same pair at once.
  With the initial western history, one common report per eligible
  white date identifies the starting age in a finite window. Under an
  eventual centre period each fixed masked report is aperiodic.
* [Packing](../Packing.lean) reduces K+1 candidate cycle offsets to K
  for a cap of K histories. [Small.prescribed](../Small.lean) uses
  any one-free-phase clock to give a chosen-lag reversal through depth
  2p. Neither needs a bound on the number of whites. The independent
  starting point is [the original diagonal study](../../tensor/diagonal.md).
* [DiagonalBridge](DiagonalBridge.lean) uses the sparse conclusion as
  that hypothesis for the single-seed centre. Its theorem is outside
  the ten S48 headlines. Keep the observation theorem as a separate
  candidate for a full prior-art and uniformity read. No submission
  number is reserved by this note.
