## Detect breaks in periodic patterns on finite 0111 intervals

Revised as asked: the module states the window argument for any family of periodic templates, and the 28-sample instance stays in the essay.

* `Templates F P n` is a family of sequences of period P in which two members that agree on n consecutive samples are equal, with n ≤ P. A start s matches when the P samples from s follow a member (`Follows`, `Matches`). `bridge`: two matches whose windows share at least n samples follow one member.
* `failed_starts`: a disagreement at lag P at an index k with k+n+1 ≥ P gives P−n consecutive failed starts, all from k−(P−n−1) through k+P−n. `failed_starts_or_pair`: for n ≥ 1 and k+n ≥ P, either P−n+1 consecutive starts fail, or there are matches at some j and at j+P−n+1 that follow two different members agreeing on their n−1 shared samples.
* `front` and `finite_lag` are unchanged. `sampled_lag` now takes a centre that is white exactly on the dates T+q·k for any q ≥ 1, through `finite_lag` at lag q·p; `samples q T k` is site 1 at T+q·k.
* `finite_off` and `finite_alternative` hold for every such family on a finite 0111 stretch (q = 4), from `sampled_lag` at lag P. With n ≥ 1, a ≥ T and a+8P ≥ 176968+4n, if the centre is white exactly on the dates T+4k from a through 2a+16P−8n−87835, one of the two alternatives occurs with all starts at ticks in [a, 2a+16P−12n−87832]. With n < P, a+8P ≥ 176972+4n and the centre condition through 2a+16P−8n−87843, the P−n failed starts lie at ticks in [a, 2a+16P−12n−87844].

The submission's case is P = 28, n = 14: white and the 28 rotations of 1001001000000000101000000000, from Russell Foltz-Smith’s [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall) and David L. Condrey’s [study of the 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md). There the general deadlines are the posted ones, [a, 2a−87564] and [a, 2a−87552], and the centre condition is needed only through 2a−87507 and 2a−87499.

## Relation to the catalogue

Molina’s `Rule30LagDiscrepancy.Window.singleton_window` already gives a lag discrepancy before 2u+p. The sharpened interval uses Cappallo’s moving-edge theorem with the settling bounds in `Rule30SeedLeftSide` and `Rule30FourFronts`. The contribution here is to turn a discrepancy into a whole run of failed windows for any family with a recognition length, and to identify the shortest possible interruption. The window argument works for arbitrary bit streams. No infinite repeating tail or eastern graph calculation is assumed.

The [portal essay](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9) keeps the instance (`motif`, `phase`, `ambiguous`, `identify`, `Splice`, `splice`): thirteen samples can be ambiguous, and the two possible splices have six prescribed slips. It also gives driven examples and a classification with explicit finite-test hypotheses. Whether the centre ever settles into 0111 remains open.

## Checks

Lean 4.35.0 at `9673e6d`, warnings as errors for the module. The catalogue build passed (937 jobs). The partial checker accepted six claims on 110 constants. The negative control was rejected. Kernel replay passed, with no new axioms. Only generated recursors and equations fall outside the dependencies of those claims. A check file outside the kit shows that the 29 calendars form `Templates _ 28 14` and derives the posted `off14`, `off15_or_splice`, `finite_off` and `finite_alternative` from the general statements, with standard axioms.

[Rule 30 Prize entry R30-20261222-ce63a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
