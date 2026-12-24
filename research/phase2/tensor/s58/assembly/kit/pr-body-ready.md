Adds three modules that use the settled western clock of `Rule30ClockReach` ([#802](https://github.com/WolframInstitute/Rule30PrizeKit/pull/802)), with their imports and catalogue rows. Write g(a) = ⌊log₂ a⌋ − ⌊log₂⌊log₂ a⌋⌋.

**`Rule30BlackClockReach`**
- `black_run_of_pair`: read rows from the leftmost black cell. If k ≥ 3 and diagonals k−1 and k repeat with period 1 ≤ p ≤ 2^e from T, a black run of length L along a fixed column, starting at age a and distance m from the edge, satisfies 5L + 3k ≤ 3m + 23, when 5(T + (2e+9)p) + m ≤ 5a + k and k + 10p + 10 ≤ m. `black_run_of_return` needs only equal prefixes at T and T + p, and `black_forced_disagreement` reads it backwards.
- `every_column_black`: 5L + 84g(a) + 262699 ≤ 3m for every configuration with a leftmost black cell, when a ≤ 2m, m ≤ 2a and m + 1048576 ≤ 5a. `seed_black_log` is the single seed's centre from a = 262144.

**`Rule30CoupledClockEntry`**
- `periodic_row_of_pair`: a row cannot agree far to the west with a spatially periodic row whose leftward diagonals wait at most w ticks for a black cell. It holds for any spatial period, w and p.
- The coupled entry times of `Rule30PeriodFourCoupled0011`, `Rule30PeriodThreeCoupled001` and `Rule30PeriodThreeCoupledEntry` fall by 28g(T) + 87000 or more from T = 262144. The corollaries for the centre and the forbidden gate words follow.

**`Rule30DrivenClockWindow`**
- `leftmost_masked_margin_log_fourteen`: for a Rule 30 west whose initial leftmost black cell is at −d, if the centre and its OR with column 1 keep period p ≥ 1 on [a, b), then b + 14⌊log₂ a⌋ + 87558 ≤ 2a + 28p + 2p·4^p + d for a ≥ 2^(2p+18), with any dynamics east of the centre. `Rule30DrivenLogWindow` has coefficient 3.

**Shared lemmas stay in the modules they extend.**
- `Rule30ClockReach`: `settled_tile`, `lap`, `climb`, `prefix_or_anchor`, `boundary_pair`, `pair_of_return` and `log_rung`. `stripe_stop`, `advance` and `white_run_of_return` now use them, with unchanged statements.
- `Rule30ErrorEdge.exists_configuration`.
- `coupled_outside_001_forces_west_ether`, `centre_free_001_of_trap` and `centre_free_011_of_trap` are split out of existing proofs in the two period-three modules, whose statements are unchanged.
- `Rule30DrivenLogWindow.shift_to_edge` and `driven_wire` in `Rule30Certificates.DrivenWireRate` are public.

[Wan Jiawen, Gemini Helium and GPT 6.3 Astra](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85) proved the first logarithmic black-run margin, at the seed's centre, and the batch transfer that `climb` follows. The proofs also use `Rule30EdgeLocation.locate` (Trevor Cappallo), `Rule30AlternatingPreimageSync.black_tail_sync` (Mateo Molina and collaborators) and `Rule30ReusableWire` (Dusty Galindo).

`lake build Ruliology` succeeds (972 jobs). `Check.lean` passes on the three modules (19 theorems) with the standard axioms only. These are finite bounds. They do not exclude an eventual period of the centre.

[Rule 30 Prize entry R30-20261224-57f791](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-57f791). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
