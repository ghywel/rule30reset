This adds `Rule30ForcingWords`. Fix a radius j and a target on sites −j through j. A single word at the center forces that target in every history that reads the word, regardless of the starting time. For each initial row separately, the center contains every finite word exactly when its rows visit every centered block.

### What it proves

- For `force`, put K = 7⌈j/2⌉+2. There is a choice of 2j+1 bits v such that K black readings followed by v, starting at tick a, give the target patch at tick a+K+j.
- By `agree_iff`, two histories reading the black prefix agree on the next 2j+1 bits exactly when they agree on the patch. These finite strings and patches correspond one to one.
- The equivalence `dense_iff` holds for every initial row x, as `Universal x ↔ DenseRows x`.
- By `force_column`, a word of length 7⌈J/2⌉+2J+3 with J = n + `p.natAbs` forces any n readings at site p. If the center contains every word, every word occurs arbitrarily late at every fixed site, and every centered block in arbitrarily late rows (`late_word`, `late_patch`).

### How

Count ticks from the start of the black prefix. Its western stripe follows from `Rule30CenterRuns.black_triangle_evol`. Translating the center to site −1 lets `boundary` call `Rule30WesternReferences.Stripe.diagonal`. For K ≥ 7m+2 and 0 ≤ n < 2m, this fixes site n+1 at tick K+n and makes its OR with the cell to its east one. The portal proof carries the eight-tick shield and its iteration because the verifier’s kit predates that module.

For j ≤ 2m write c(t) for the center at tick K+t. At tick K+t, site i carries c(t−i) XOR a Boolean function of earlier readings when 0 ≤ i ≤ t and t+i ≤ 2j (`east`). Site −d carries c(t+d) in the same sense when t ≥ 1, d ≥ 1 and t+d ≤ 2j (`west`). Thus at tick K+j, reading the patch right to left reveals one new bit per cell (`cell_iff`). This lets `force` choose the bits in order.

### Relation to the catalogue

- `Rule30Realization` realizes any center trace by choosing the row. Here one word acts on all rows that produce it.
- `Rule30Equivalents.Genericity` shows that disjunctive traces are generic and that the trace carries the single seed's limit set onto its center's. With `late_patch`, the seed's rows visit every block arbitrarily late exactly when its center contains every word.
- With `Rule30FiniteBlackRuns.black_shield`, which fixes the east outright, an earlier construction used 11j+1 ticks. The length here is smaller for j ≥ 2.
- `Rule30ConeCube` decodes fresh digits triangularly from the single-seed cone, and `Rule30InverseTreeSync` finds horizontal words that synchronize earlier rows.
- `Patch` is `Rule30EasternRuns.Patch`. The light cone and translations are `Rule30LightCone.evol_window`, `Rule30ZeroBoundaryBarriers.evol_restart` and `evol_shift_all`.

By an exhaustive search, the black prefix is the least for words of this shape at radii 3 and 4, and one tick longer than needed at radii 1 and 2. That search is a computation outside Lean. No claim is made that the single seed's center contains every word, and no period is excluded.

### Checks

On `5193a04` with core Lean 4.35.0 the module builds with warnings as errors, and the whole catalogue builds with it (`lake build Ruliology`, 900 jobs). Compiled alone it takes about 0.6 s and 0.44 GB on an M5 laptop. The stock partial check passes on 10 headlines (109 constants) with no new axioms. The kit proof uses `propext`, `Quot.sound` and, through `Stripe.diagonal`, `Classical.choice`. The portal proof uses only the first two. A planted absent headline fails, and the standalone `leanchecker` passes. A dependency check from `force`, `agree_iff`, `dense_iff`, `force_column`, `late_word` and `late_patch` finds one generated equation lemma outside them. The module files go from 896 to 897, `Rule30PrizeKit.lean` gives the new count, and the row ends the table *Added in the kit*.

[Rule 30 Prize entry R30-20261221-9ddd2b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-9ddd2b). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
