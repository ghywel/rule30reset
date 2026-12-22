## Detect breaks in quiet stretches on finite 0111 intervals

Sample site 1 at the white centre dates T+4k. Compare a sample with the one 28 places later and call a disagreement a slip. When testing a 28-sample window, allow all white or any rotation of the five-hit pattern 1001001000000000101000000000. The question is from Russell Foltz-Smith’s [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall), and the pattern and the lag are from David L. Condrey’s [study of the 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md).

* `ambiguous` and `identify` give the exact recognition length. Rotations 5 and 17 agree on thirteen samples. Fourteen distinguish every pair, including white.
* `off14` gives fourteen consecutive failed starts around any slip at index k ≥ 13. For k ≥ 14, `off15_or_splice` gives fifteen failures or exactly fourteen between matches. In the latter case `splice` gives both possible records. The local phases are (18,17) or (2,5). Among the fifteen available comparisons, precisely offsets 0, 1, 4, 10, 13 and 14 from the first matching start slip.
* `finite_lag` applies `Rule30EdgeLocation.white_witness` to a settled western front. If a positive lag p has u+p ≥ 176968 and the single-seed centres match at that lag for u ≤ t ≤ 2u+p−87835, both neighbours differ at that lag on a white date in [u, 2u+p−87836]. `sampled_lag` gives the eastern discrepancy at any positive sample lag under a finite 0111 hypothesis.
* `finite_off` places fourteen failed starts in [a, 2a−87564] for a ≥ max(T,176804) when the centre is white exactly on the dates T+4k from a through 2a−87456. `finite_alternative` places the fifteen failures or the two flanking matches and intervening failures in [a, 2a−87552] for a ≥ max(T,176800) under that same centre condition from a through 2a−87444. Starts are four ticks apart.

## Relation to the catalogue

Molina’s `Rule30LagDiscrepancy.Window.singleton_window` already gives a lag discrepancy before 2u+p. The sharpened interval uses Cappallo’s moving-edge theorem with the settling bounds in `Rule30SeedLeftSide` and `Rule30FourFronts`. The contribution here is to turn a discrepancy into a whole run of failed windows and identify the shortest possible interruption. The exact run alternative works for arbitrary bit streams. No infinite repeating tail or eastern graph calculation is assumed.

The [portal essay](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9) also gives driven examples, including an excursion with exactly four slips, and a classification with explicit finite-test hypotheses. These additional results stay in the essay. Whether the centre ever settles into 0111 remains open.

## Checks

Lean 4.35.0 at `9673e6d`, warnings as errors for the module. The catalogue build passed with cached dependencies and both changed targets rebuilt (937 jobs). The partial checker accepted nine claims on 133 constants. The negative control was rejected. Kernel replay passed, with no new axioms. Only two generated equations fall outside the dependencies of those claims. Their nine statements match the corresponding claims checked at portal pin `5fb5915`.

[Rule 30 Prize entry R30-20261222-ce63a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
