Adds `Rule30LagTwoStrips`, with its import and catalogue row, and extends `Rule30WesternCut`, our module, with periodic weights and doublings at every clock. `Rule30AntitheticGreenAndTauberian` gains `altSignP2_odd` beside `altSignP2_even`. No existing statement changes. `anti_window` is now the case B = 1 of `anti_window_le`, and `exists_doubling` shares its steps with `exists_clock`.

Write black as +1 and white as −1. `Rule30WesternCut` cuts the backward ray of a cell at a western wheel J. At a doubling (wheel J white, wheel J+1 complemented every p ticks) the three cuts leave at most p + 1 of a column's balance.

**`Rule30WesternCut`, new**
- `weighted_window`: the same for every weight of size at most B whose period M is not divisible by 4, with bound 2M(p+1)B. The weight (−1)^t gives the alternating balance, and the indicator of a residue class modulo an odd number gives that class.
- `weighted_balance_iff`: so each such weighted balance is o(n) exactly when the weighted count after the cut is.
- `rest_frozen`: modulo 4 it fails. A wheel of one colour fixes the rest on two classes of ticks, where a cell's colour is read from the count after the cut alone.
- `exists_clock`: every row with a leftmost black cell has a doubling at every positive clock, even or odd. For the single seed this is David Condrey's (R30-20261206-0307c3).
- Supporting: `anti_window_le`, `rest_landing`, `landing_window`, `period_two_mod_four`, `first_wheels`, `exists_unsettled`, `doubling_before`.

**`Rule30LagTwoStrips`**: two cells, (t, c) and (t+d+1, c+1−d), whose rays move two diagonals apart; d = 1 is lag two in time.
- `pair_step`, `pair_ray`: the product of the two cells is the landing product plus twice a signed count of the steps where exactly one OR gate fires.
- `boundary_reading`: at a doubling, the landing product is −1 on one parity of t, and −1 + 2b on the other, where b says whether wheel J+1 differs from itself d ticks later.
- `shift_count`: over p ticks of a p-antiperiodic wheel these differences number d modulo 2.
- `block_sum`: in every column, over every late 2p ticks, the product minus twice the count after the cut sums to 2b − 2p, the same b each time, with b ≡ d mod 2.
- `strip_parity`, `strip_drift`: the strip between cuts at clocks p and q has a fixed parity over every common multiple. If p divides q it sums to the same integer over every late 2q ticks, odd when d is odd and q/p is even.
- `strips_exist`: every row with a leftmost black cell has such cuts at every clock and every even multiple, in every column.

These say exactly what the western wheels contribute. Nothing here bounds the count after the cut or a correlation of a column.

No data modules. `Rule30WesternCut` builds in about 3 s on an M5 and the new module in about 1 s. `lake build` succeeds (984 jobs). `Check.lean` passes on `Rule30WesternCut` (18 of 18), `Rule30LagTwoStrips` (8 of 8) and `Rule30AntitheticGreenAndTauberian` (7 of 7), with the standard axioms only, and `leanchecker` replays all three.

[Rule 30 Prize entry R30-20261225-13abcf](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261225-13abcf). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
