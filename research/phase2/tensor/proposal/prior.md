# What was already known

19 December 2026 · [S49 proposal](README.md) · W2

The strongest reason to send this is the converse for arbitrary western histories, together with
an explicit rule for discarding readings when the eastern side also evolves. A top-edge flip
by itself would duplicate a result already in the kit.

## Search record

Kit [946f547](https://github.com/WolframInstitute/Rule30PrizeKit/tree/946f547/lean/Ruliology/CellularAutomata).
The 17:17 UTC portal snapshot had 684 entries, 99 outside main. The screen covered titles,
abstracts, targets and headlines. The open PR screen covered #763, #762, #761, #760, #755,
#754, #751, #750, #749, #748, #747, #739, #632, #504 and #502, 29 discussion comments,
no formal or inline reviews, and 81 file records counting repeated paths. The two missing
patch bodies were read separately. The verifier kit was `5fb5915`.

Searched the local indexes, both prior-art files, the ledger and its archives, including each
[headline](headlines.txt) separately. Search terms included diagonal reversal, self-dual,
western diagonal, simultaneous reversals, top flip, complementary partner, driven left,
white phase, masked observer, mirrored windows, history cap, one free phase, difference set,
00100 and 11011. Generic words such as collision, selected and prescribed also find unrelated
modules. See P152–153 for the original searches. Main overlaps follow.

## The line between earlier and proposed statements

* **Inverse and diagonal.** `Rule30Jen.cell_left` inverts a tick.
  [Quint](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-5b95a1)
  already has `Rule30DrivenLeft.L_neg_flip_of_col_neg1_top_flip` for every depth under a
  common driver. It supplies precisely the western flip when the initial readings agree.
  The visibility argument in [S47](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-89a0f5)
  is another route to the first difference. `Rule30DrivenLeftInverse` reconstructs pasts
  under a specified wall. The S49 converse changes a launch bit and a **free eastern input**
  so that both histories share the next centre as well. This gives an exact condition
  on a Boolean function of the whole record at every depth.
* **White dates and ages.** `Rule30FiniteMaskedJen.window_jen_col`,
  [Molina's repeat bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-ffb4cc)
  and `Rule30RepeatRecurrence.seed_repeat` control observation length via the seed edge.
  [Nersissian's mirrored windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-53ddd5)
  force both immediate neighbours to differ, with a stronger dyadic timing constraint there.
  [Quantitative masked Jen](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261209-2b0d63)
  locates ordinary OR defects at each multiple. S49 requires a simultaneous reversal along a
  staggered diagonal. It permits a different common function and depth at each eligible date
  in the decoding theorem. The aperiodicity statement fixes the function.
* **Other reports.** `Rule30MirrorPairs` and `Rule30MirrorRecovery` (also #748) read
  same-time symmetric XORs. Their hypotheses, exceptional phases and recovery targets differ.
  `Rule30SevenCellChannel` counts possible masked words. `Rule30East11Recurrence` tests
  strict-east strip returns with an invariant set. [#760](https://github.com/WolframInstitute/Rule30PrizeKit/pull/760)
  recovers an eastern strip with 010 resets. [#632](https://github.com/WolframInstitute/Rule30PrizeKit/pull/632)
  separates driven states using finite starts. None of these is the diagonal report criterion
  or the omission predicate from three previously known pairs.
* **Phase and lag.** `Rule30WesternReferences.one_arrival_phase` fixes an arrival phase
  across depths. `Rule30WhitePhaseComplexity.simultaneous` supplies a white phase, mirrored
  differences and linear-complexity bounds. [ExitPhase](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-3a8529)
  allows a refined clock. `Rule30MaskedPacking.cycle_packing` and
  [#739](https://github.com/WolframInstitute/Rule30PrizeKit/pull/739) count distinct packets.
  S49 uses a cap of K possible histories to force one recurrent difference from **any K**
  chosen offsets. The packet-count results address a different quantity. With one free phase the user can
  prescribe the lag, at depth twice the period. The [application](SparseApplication.lean)
  only uses S48 to supply that hypothesis.
* **Literature.** [Jen's theorem and the prize question](https://mathworld.wolfram.com/Rule30PrizeProblems.html)
  separate adjacent-pair aperiodicity from the centre problem.
  [Kopra](https://arxiv.org/abs/2202.13809) places Rule 30 in the setting of rapidly left
  expansive automata. The closest exact finite match in searches on moving observations,
  self-duality, diagonal words and reconstruction is
  [Orchard Math Daily](https://math.orchardai.ai/uploads/?id=1884371058283150).
  Their moving observer already misses `00100` and `11011` on full rows. Translation and
  time reversal of the **word order** give the same palindromes here. `barredFive` verifies
  the exclusion using left equations, and `strictFive` uses it as an example. Neither is a
  headline. No claim of priority for the word exclusion or the first flip.

## Chain test

There is already an all-depth propagation theorem, so a new depth or an example of that
theorem alone fails the test. The proposal classifies **all** fixed Boolean reports at
**every** positive depth for arbitrary driven histories. The full-rule test removes a
report on each qualifying white date of an arbitrarily long history. Its consequence for
periodicity holds for every fixed self-dual function. The collision argument is uniform
in width, period, offset set and history bound. No per-value certificates extend a finite
sequence of claims. I found no matching classification, omission theorem or recurrent
difference-set statement in the sources above. Repeat this check independently at review.
