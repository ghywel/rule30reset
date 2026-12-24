Adds `Rule30ClockReach`, its import and its catalogue row.

- `white_run_of_pair`: read rows from the leftmost black cell. If diagonals k−1 and k repeat with period p ≥ 1 from T, a white run of length L along a fixed column at distance m from the edge, starting at age a ≥ T + 4p² + 3p + 1 with k ≥ 3 and m ≥ k + 4p + 3, satisfies L + k ≤ m + 2. `white_run_of_return`: equal prefixes through k at T and T + p suffice. `forbidden_row` is the horizontal obstruction behind both, and `forced_disagreement` reads it backwards.
- `advance` and `boundary`: for every configuration with a leftmost black cell, the prefix through 87866 + 23n + 5·max(n − 8, 0) repeats with period 2^(4+n) from 176679 + 56·2^(4+n).
- `run_at`, `every_column` and `seed_log`: L + 14⌊log₂ a⌋ + 87656 ≤ m in every column when a ≥ 262144 and a ≤ 2m, and L + 14⌊log₂ a⌋ + 87656 ≤ a at the single seed's centre.

This extends [Yevgeniy Antipov’s clock bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388) and addresses the every-column question of [Jacob Dyer and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d). A dated pair now suffices regardless of its colours. We use black cells at two dates in either order to transfer its clock, so the extra wait is independent of k. The proof derives the row shape from `Rule30CenterRuns.preRow_step` without carrying the every-column port shared by #502 and #504.

The white predecessor dichotomy, recurrent copy and gap of 28 already occur in #504 (`pred_white`, `recurrent_copy`, `gap_ge28`). See also the physical white interval lemma in `Rule30VacuumGapAncestry`. The gap checks at widths 24 and 26 (`pairedGapExclude`) are Antipov’s. Here they are proved through a staged evaluation, with the same statements, because LeanLink's in-process KernelCheck rejected the direct `decide +kernel` proofs for deep recursion. If #504 lands first, we can reuse its public lemmas and drop the corresponding local proofs.

`lake build Ruliology` succeeds; the module uses the standard axioms only.

[Rule 30 Prize entry R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
