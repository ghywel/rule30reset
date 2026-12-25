Adds `Rule30LagTwoStrips`, with its import and catalogue row. In `Rule30WesternCut`, the proof of `exists_doubling` is split into three lemmas, `first_wheels`, `exists_unsettled` and `doubling_before`, and these give a new theorem, `exists_clock`: every row with a leftmost black cell has a doubling at every positive clock, even or odd. For the single seed this was proved by David Condrey (R30-20261206-0307c3). The statements already in the module are unchanged.

Write black as +1 and white as −1. `Rule30AntitheticGreenAndTauberian.spin_ray` follows one cell back along its left inputs. The new module follows two cells, (t, c) and (t+d+1, c+1−d), whose rays move two diagonals apart; d = 1 is lag two in time. Their rays are cut at a doubling of `Rule30WesternCut`.

**`Rule30LagTwoStrips`**
- `pair_step`, `pair_ray`: the product of the two cells is the landing product plus twice a signed count of the steps where exactly one OR gate fires.
- `boundary_reading`: at a doubling, the landing product is −1 on one parity of t, and −1 + 2b on the other, where b says whether wheel j+1 differs from itself d ticks later.
- `shift_count`: over p ticks of a p-antiperiodic wheel these differences number d modulo 2.
- `block_sum`: in every column, over every late 2p ticks, the product minus twice the count after the cut sums to 2b − 2p, the same b each time, with b ≡ d mod 2.
- `strip_parity`: the strip between cuts at clocks p and q sums to parity (w − v)·d over every late window of 2n ticks, n = pv = qw.
- `strip_drift`: if p divides q, it sums to the same integer over every late 2q ticks, odd when d is odd and q/p is even.
- `strips_exist`: every row with a leftmost black cell has such cuts at every clock and every even multiple, in every column.

The observed product cancels from a strip. Nothing here bounds the lag-two correlation of a column.

The module needs no data and builds in about 3 s on an M5. `lake build` succeeds (984 jobs). `Check.lean` passes on `Rule30LagTwoStrips` (8 of 8) and `Rule30WesternCut` (15 of 15), with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
