Adds `Rule30StrikeRuns`, with its import and catalogue row: how the black runs of a connected cluster (`Rule30Strikes`) are born and merge.

Going down one row, each black run goes on in exactly one run, the one that contains the cell under its left end.

**For any initial row**
- `newborn_iff`: a run is born exactly under the middle cell of a word `11000`.
- `joined_iff`: the runs that merge into one run start exactly three cells apart, and any two neighbours among them form the word `01001`. So a run in which `k` runs merge has at least `3k - 2` cells.
- `run_law`: the number of runs of each cluster changes from row to row by its births minus its mergers. A run is counted with a weight that takes one value on each cluster, so the same law covers a single cluster (`member_onClusters`) and whole rows.

**For a row with a leftmost black cell**
- `Strip`, `exists_strip`: for each `P > 0`, the part of the picture that repeats every `P` rows, moved `P` cells west, up to a white diagonal. `Strip.follows_iff`: from some row on its clusters are those with period `P`.
- `Strip.balance`: in each of these clusters a period has as many births as mergers.
- `Strip.no_births_iff`: from some row on it has no births exactly when it has a single run in each row from then on.
- `Strip.one_settled`: any one of these rows counts the clusters, by the run starts west of the white diagonal whose strike is back at the start after one period.

**Reused from the kit**
- `Rule30Strikes` and `Rule30StrikePeriods` for the clusters, `return_wall`, `follows_iff_return` and `linked_follows`.
- `Rule30PeriodTwoLadder.sumBelow` for finite sums.
- `Rule30RowRunParity` is a neighbour: it has the parity of the number of black cells against that of the runs of the row before.

There are no finite tables. The module builds in about 1 s on an M5. `lake build` succeeds (1070 jobs). `Check.lean` passes on all 9 public theorems, with the standard axioms only, and `leanchecker` replays the module.

This does not decide a prize problem.

[Rule 30 Prize entry R30-20261228-53977c](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-53977c). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
