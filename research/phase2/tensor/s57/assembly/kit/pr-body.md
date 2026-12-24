Adds `Rule30ClockReach`, its import and its catalogue row.

- `white_run_of_pair`: read rows from the leftmost black cell. If diagonals k−1 and k repeat with period p from T, a white run of length L along a fixed column at distance m from the edge, starting at age a ≥ T + 4p² + 3p + 1 with k ≥ 3 and m ≥ k + 4p + 3, satisfies L + k ≤ m + 2. `white_run_of_return`: equal prefixes through k at T and T + p suffice. `forbidden_row` is the horizontal obstruction behind both, and `forced_disagreement` reads it backwards.
- `advance` and `boundary`: for every configuration with a leftmost black cell, the prefix through 87866 + 23n + 5·max(n − 8, 0) repeats with period 2^(4+n) from 176679 + 56·2^(4+n).
- `run_at`, `every_column` and `seed_log`: L + 14⌊log₂ a⌋ + 87656 ≤ m in every column when a ≥ 262144 and a ≤ 2m, and L + 14⌊log₂ a⌋ + 87656 ≤ a at the single seed's centre.

The gap checks at widths 24 and 26 (`pairedGapExclude`) are the ones in #504. Here they are proved through a staged evaluation, with the same statements, because LeanLink's in-process KernelCheck rejected the direct `decide +kernel` proofs for deep recursion. If #504 lands first, the module can use its lemmas instead.

`lake build Ruliology` succeeds; the module uses the standard axioms only.

Rule 30 Prize submission: {PORTAL_ID}.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
