Adds `Rule30WesternCut`, with its import and catalogue row, and states the ray identity of `Rule30AntitheticGreenAndTauberian` for every row.

Write black as +1 and white as −1. That module turns the balance of the single seed's centre column into a signed count of `100` and `000` on backward rays. Here the rays start in any column of any row and stop at a moving diagonal J or J+1. The *rest* is what the count on the diagonals after J leaves of the column's balance.

**`Rule30WesternCut`**
- `prefix_drift`: if diagonals J and J+1 have period P from tick S, P even, every 2P later ticks add ±(A_J − A_{J+1}) to the rest, where A is a diagonal's alternating sum over one period. No left edge is needed.
- `rest_bounded_iff`: the rest is bounded exactly when A_J = A_{J+1}.
- `doubling_window`: if diagonal J settles to white and diagonal J+1 then changes colour every p ticks, p even, the cuts at J, J+1 and J+2 leave at most p+1 over every later window of every column. `doubling_total` gives an explicit bound from tick 0.
- `exists_doubling`, `doubling_early`: every row with a leftmost black cell has such J beyond any depth. They hold from tick 2^(J+1) at the latest, with p ≤ 2^J.
- `balance_along`, `balance_slow`: along any choice of them with 2^J(n) = o(n), constant or growing, a column has density one half exactly when its count after the cut is o(n).
- `problem2_iff_beyond`: the centre column of the single seed, with `Problem2` on the left.

**`Rule30AntitheticGreenAndTauberian`**
- `nullDefect`, `rayDefect`, `spin_step` and `spin_ray` are the identity and its iteration along a ray for every row. The two single-seed lemmas now follow from them.
- The definitions and all public statements that were there are unchanged. `altSignP2_natAbs` is now public.
- The module now imports `Rule30Realization`.

The proofs use `Rule30LeftAntiPeriod.white_period_or_antiperiodic` (G. P. J. W. Quint and Gemini), `Rule30RootedWhiteReturns.escapes_clock` and `Rule30AgedLeftDiagonals.uniform_period`.

`lake build Ruliology` succeeds (969 jobs). `Check.lean` passes on the nine theorems with the standard axioms only. These are equivalences. They do not bound the count after the cut, and Problem 2 stays open.

[Rule 30 Prize entry {ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{ID}). Gareth Herbert with Claude (Anthropic), GPT (OpenAI) and Gemini (Google).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
