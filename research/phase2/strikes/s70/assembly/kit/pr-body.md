Adds `Rule30StrikeEdge`, with its import and catalogue row: the connected clusters of black cells (`Rule30Strikes`) that meet the right edge of the single seed.

Every cell `(a, a)` of the edge is black. Call `a` a split if this cell and `(a + 1, a + 1)` lie in different clusters.

- `splits_le`: among any 262,144 consecutive edge cells at most 41,714 are splits, fewer than 16 in 100.
- `edge_between`, `edge_order`: the edge cells of one cluster are consecutive, and the clusters that meet the edge keep their order in every row.
- `arrival_succ`, `arrival_add`: the colours of right diagonal `d + 1` decide step `d + 1` of every strike from the edge, so the first `d` steps repeat with each period `P` of the first `d` right diagonals.
- `count_apart`, `occupied_succ`: among any `P` consecutive edge cells, those whose strike is still apart from the next one after `d` steps are as many as the rows modulo `P` that the strikes occupy, and these rows follow a rule of their own.
- `cut_split`, `split_mod_eight`, `cut_mod_eight`: the number `E(P)` of edge strikes with period `P` (`Rule30StrikePeriods.edge_cut`) ends at a split and is `0`, `2` or `4` modulo 8.

**The certificate.** One period of a right diagonal, 262,144 rows, is one number, and so is the set of occupied rows. The kernel runs 47 steps with a few shifts and bitwise operations each, by plain `decide +kernel`. The proof shows for each step that the bits are the colours and the occupied rows. There is no stored table except the bit counts of the numbers below 256.

**Changes to existing modules**
- `Rule30Strikes`: `clusters_ordered`, two clusters do not cross. `cluster_convex` keeps its statement and is now a case of it.
- `Rule30StrikePeriods`: `seed_left` and `edge_black` become public, so that there is one copy.

**Reused from the kit**
- `Rule30Diagonals.R`, `R_one_succ` and `R_step` for the right diagonals.
- `Rule30ZeroWallDiagonals.countBelow` for counting.

The module builds in about 2 s with 1 GB on an M5. `lake build` succeeds (1052 jobs). `Check.lean` passes on all 14 public theorems, with the standard axioms only, and `leanchecker` replays the three modules.

Whether the share of splits tends to zero is open. This does not decide a prize problem.

[Rule 30 Prize entry R30-20261228-a15342](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-a15342). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
