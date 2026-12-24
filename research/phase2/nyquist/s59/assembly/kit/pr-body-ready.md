Adds `Rule30WesternCut`, with its import and catalogue row. Some statements it needs are made general in the modules that had them: the ray identity of `Rule30AntitheticGreenAndTauberian`, and in `Rule30LeftAntiPeriod` the law after a white diagonal and the descent of periods to earlier diagonals.

Write black as +1 and white as −1. `Rule30AntitheticGreenAndTauberian` turns the balance of the single seed's centre column into a signed count of `100` and `000` on backward rays. The rays start in any column of any row. At sufficiently late ticks they reach moving diagonal J or J+1. The *rest* is what the count on the diagonals after J leaves of the column.

**`Rule30WesternCut`**
- `prefix_drift`: if diagonals J and J+1 have period P from tick S, P even, every 2P later ticks add ±(A_J − A_{J+1}) to the summed rest, where A is a diagonal's alternating sum over one period. No left edge is needed.
- `rest_bounded_iff`: the sum is bounded exactly when A_J = A_{J+1}. `rest_period`: the rest itself repeats every 2P ticks.
- `doubling_window`: if diagonal J settles to white and the bit on diagonal J+1 is complemented p ticks later at each settled tick, p positive and even, the cuts at J, J+1 and J+2 leave at most p+1 over every later window of every column. `doubling_total` gives an explicit bound from tick 0. `strip_window`: between two doublings with clocks p and q the count is at most (p+q+2)/2 over every later window.
- `exists_doubling`, `doubling_early`: every row with a leftmost black cell has such J beyond any depth. A doubling of diagonal J at any clock p ≥ 1 holds from tick J·p at the latest, on every row with white to the left of the reference site.
- `balance_along`, `balance_slow`: for arbitrary rows with doubling dates, clocks and indices jointly o(n), half density in a fixed column is equivalent to o(n) charge beyond the cuts. With white to the left of the reference site, J(n)·p(n) = o(n) suffices, for any positive even clocks p(n).
- `period_beyond`, `periodic_iff_beyond`: for a settled pair with common even period P, the column and the tick-by-tick count agree on lags divisible by 2P. For a row with a leftmost black cell, existence of an eventual period is equivalent for the two sequences at every fixed cut J.
- `problem2_iff_beyond`, `problem1_iff_beyond`: the centre column of the single seed, with `Problem2` and `Problem1` on the left.

**`Rule30AntitheticGreenAndTauberian`**
- `nullDefect`, `rayDefect`, `spin_step` and `spin_ray` are the identity and its iteration along a ray for every row. The two single-seed lemmas now follow from them.
- The definitions and all public statements that were there are unchanged. `altSignP2_natAbs` is now public.
- The module now imports `Rule30Realization`.

**`Rule30LeftAntiPeriod`**
- `post_white_complement`: if `a` is white from tick s and `b` is complemented every p ticks, the next sequence is black from tick s+p+1 and the one after it is `b` complemented, one tick later. It is stated for any four sequences with the diagonal recurrence, so it covers every row.
- `D_black_shield_and_complement_of_antiperiodic_after_white` keeps its statement and now follows from it.
- `per_down`, `per_down_all`: if two neighbouring diagonals have period Q from tick s, so does every earlier one. They are stated for any solution of the diagonal recurrence. `D_per_down` and `D_per_down_all` keep their statements and now follow from them.

**`Rule30ClockReach`**: `periodStep` is now public, because `doubling_early` uses it. Nothing else changes there.

The proofs also use `Rule30LeftAntiPeriod.white_period_or_antiperiodic` (G. P. J. W. Quint and Gemini), `Rule30P2Bridge.signedSum_eq`, `Rule30RootedWhiteReturns.escapes_clock` and `Rule30AgedLeftDiagonals.uniform_period`.

`lake build Ruliology` succeeds (970 jobs). `Check.lean` passes on the 14 theorems and on the extended modules, with the standard axioms only. These are equivalences. They do not bound the count after the cut or exclude its periods, and Problems 1 and 2 stay open.

The date J·p and the condition J(n)·p(n) = o(n) follow a suggestion in the review below. The posted entry has 2^(J+1) and 2^J(n) in their place, so `doubling_early`, `balance_slow` and `problem2_iff_beyond` differ from it.

[Rule 30 Prize entry R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
