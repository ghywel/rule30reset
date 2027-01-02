Adds `Rule30LaneSearch`, `Rule30BlackDiagonal` and `Rule30ShortPairs`, with their imports and catalogue rows: when two neighbouring columns of Rule 30 repeat together after fewer than 36 ticks, beside a diagonal that stays black.

**`Rule30BlackDiagonal`, for the cells west of a wall that may do anything**

Let a diagonal that moves west one cell a tick be black from some tick on.
- `never_constant`: no column from the second on is ever constant from some tick on.
- `no_pair_of_two`: if the next diagonal outside has period one or two, two neighbouring columns never repeat together, whatever the period.
- `pair_below_36`: if they repeat together after `p < 36` ticks, then `p` is 14 or 28, and they and all columns farther west, except the wall and its first neighbour, read one word of 28 letters that moves six letters a tick.
- `beside_wall`: if the wall has one colour from some tick on, no other column has, and two neighbouring columns repeat together after 36 ticks at the earliest.
- `wall_36`: walls of both colours attain 36.

**`Rule30ShortPairs`, for the whole line**

- `short_iff`: the history is this pattern from the first tick on, or it is the pattern up to a first wrong cell in every row, and that cell moves six cells a tick, or three and nine cells in turn. The converse holds as well.
- `motions_exist`: all three motions occur.
- `onset`: in these histories two neighbouring columns repeat from a tick on, with some period, exactly when the row at that tick is right up to them.
- `periodic_right`: if the first row is periodic from some cell on to the east, no cell is wrong.

`Rule30LaneSearch` has the search behind it. The black diagonal and the next one out determine all farther ones, and after `p` of them the black one has to come back.

**Next to what the kit has**

- `Rule30WhiteDiagonalSearch` studies a single repeating column beside a diagonal that stays white. The columns of our pattern read its words of period 14, and `wall_36` uses its `tile36`.
- `Rule30Jen` and `Rule30DrivenLeft` have a white outside, where no two columns repeat. Here anything may stand outside the black diagonal.
- `Rule30ConstantWallComplexity` has the column beside a constant wall, for rows with a white outside.

**Reused from the kit**

- `Rule30CenterLayer.back` and `evol_after`, `Rule30BinaryLimits.limit_prefix` and `Rule30EtherEdgeZero.agree_cone` for `motions_exist`.
- `Rule30FastImage.bm`, `shl_mem`, `shr_mem` and `Rule30RunEnvelopes.checkMask` for sets of words stored as one number.
- `Rule30WhiteDiagonalSearch.tile36` and `tile36_rule`, `Rule30AutomaticBridge.eq_of_mod_eq`, `Rule30Jen.periodic_mul`, `Rule30CenterLayer.exists_bits`, `Rule30Prize.eventually_const_of_mono`.

The search packs words into large numbers and runs by `decide +kernel`, one value of `p` at a time, in about 1 GB of memory. The three modules build in 6, 1 and 6 s on an M5. `lake build` succeeds on `e93d9af` (1334 jobs). `Check.lean` passes on 13 theorems, the 11 in the two catalogue rows with `lane_congr` and `lane_of_two`, with the standard axioms only, and `leanchecker` replays the three modules.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
