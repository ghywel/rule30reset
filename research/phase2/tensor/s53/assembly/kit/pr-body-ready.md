Fix a Rule 30 row through site r and uncover one more cell. Can that cell alone rule out every eastern continuation in which even one column eventually stays one colour?

`Rule30Settling` classifies all continuations of every western half-line. It also gives the exact date, all attainable positions and the inverse count for a leftmost black cell.

### Results

* `completions` and `two_easts_iff` give three possibilities. Either all continuations succeed with one checkerboard phase and a common deadline per site, exactly one succeeds, or none does. Two distinct successes suffice for the first case, even at different sites, dates and colours.
* `initial_iff` and `unique_iff` identify the unique case. The fixed half repeats all the way to r and the corresponding periodic row becomes all white. Given the repetition, a ring of length p needs at most 2^p−1 ticks to decide extinction.
* `cut_profiles`, `cutoff_iff` and `moving_cut_iff` show that as r moves east the answer can change only from one to none. This occurs exactly when the actual row ever has a leftmost black cell.
* `edge_dates` and `edge_iff` identify all dates with such a cell. They are precisely the dates when the lost continuation x is all white. The edited row y can have black cells arbitrarily far west before then. At most one column of y is eventually periodic (`edit_jen`).
* If d is the first edit and x has spatial period p, `hidden_change` and `edge_window` give the bounds d−t and d+2pt at tick t. The alternative upper bound in `edge_by_age` uses only t. Given extinction by t, `locations_iff` uses the 2t+1 original bits ending at d to compute the exact set of positions over every continuation of the edit.
* Conversely, `first_edge_count` counts the distinct initial western half-lines through e+t giving a **first** edge at e on tick t ≥ 1. There are exactly 3·4^(t−1). Everything farther east is free.

### Relation to the catalogue

`Rule30AlternatingPreimageSync` and `Rule30MultiStrainHealing` give synchronization and invasion. `Rule30VacuumGapAncestry`, `Rule30PeriodicRightPreimage` and `Rule30PeriodicPreimageDepth` give the ancestry and clock for extinction. `Rule30FiniteConfigs` supplies the transfer of Jen's theorem once the edge exists. The count is stated with `Rule30TraceEdge.HasLeftEdge` and uses `hasLeftEdge_evol` and `hasLeftEdge_unique`.

The 2p estimate follows from bair82's `period_predecessor_finite` (using Lowry's `period_predecessor_window`) and `black_predecessor_period_three`. Cappallo's `Rule30CheckerboardLock` treats the sharp checkerboard case.

For positions, test cones from west to east, stopping each branch at the first black output. For the inverse count, move the endpoint one site west per tick. Molina's `scan` gives exactly four parents of each half-line. The edge pattern is fixed, so exactly three immediate parents give a new edge. Each earlier step has four choices. This counts whole half-lines with a first date, distinct from the finite cone counts in `Rule30EntropicBorders`.

Nonconstant eventual periods of the single seed's centre remain open.

### Checks

On kit `89a5cce`, Lean 4.35.0 builds the module with warnings as errors. The full catalogue builds with it (936 jobs, cached dependencies). The partial checker passes 15/15 on 295 constants with no new axioms. The missing-name control fails and `leanchecker` passes. All 24 declarations outside the dependencies of the fifteen claims are compiler-generated. The compatible portal version passes the same fifteen claims on 611 constants at `5fb5915`. The catalogue count is left for the merge batch.

[Rule 30 Prize entry R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
