This adds `Rule30DiagonalReversal` and `Rule30ReversalLags`, which imports it. If the centre of the single seed eventually repeats, any fixed one-bit diagonal report that is lossless on full histories must fail to repeat eventually, even when the decoder can look further back as time passes. The lookback at tick t may vary up to floor(log₂ t) plus any fixed constant eventually. We may replace the report by **arbitrary bits** on black dates and on white dates already settled by the recovered patch. The time axis stays intact.

### What is being measured?

Let C be the centre, W the western neighbour and E the eastern neighbour. At white date v the depth-D record reads E(v), W(v), then site −d at v−d+1 for 2 ≤ d ≤ D. A first disagreement at W, with common centre through the successor, complements the whole available record.

- `decodeTriangle` recovers the cells at time i and site −d with i+d < L from L centre ticks plus one common self-dual report at each nonterminal white offset i. Depth can vary from 1 to i+1.
- At fixed depth D ≥ 1, supply the first D−1 nonterminal W readings, truncated if necessary. With a free east input a fixed function is lossless exactly when it respects complement on realizable white records (`whitePartner`, `decodes_iff_whiteDual`). With full dynamics the exact test compares histories over D+1 dates (`Full.lossless_iff_test`).
- For the single seed and 1 ≤ D ≤ L, these data with self-dual reports distinguish starts **below L** (`alignedWitness`, `alignedAge`). The starting-age restriction is essential.

### Which readings are redundant?

At a white date v ≥ M compare all full histories starting from any row M ticks earlier. The recovered patch consists of sites −d on dates v−s for 0 ≤ d ≤ s ≤ M and the next centre. Omit a reading when this patch uniquely specifies W(v). This rule is maximal for these data and allows exact reconstruction (`decodeDetermined`).

`determined_iff_eastFixed` reduces the test to C on [v−M,v] and E on earlier white dates of that interval. An alternative eastern history can be spliced to the original western half. A launch flip at −(M+1) cancels the changed eastern bit at the next centre. `EastSearch.flag_iff_determined` verifies an executable scan of eastern launch words of length M+1. The exact rules at memories one, two and three stay with the submission.

Among 1,118 white dates on the seed from 24 through 2199, the search omitted 298 readings at memory one and 740 at memory twenty. These are finite computations.

### Why the surviving signal matters

- `growingSeparation` bounds **both** dates of a forced disagreement. `logarithmicAperiodic` applies the bound to labels that separate histories on sufficiently large matching patches. For every full-history lossless report of fixed positive depth, `Full.freeLabelsAperiodic` allows arbitrary replacements on the dates above. `EastSearch.logarithmicFlag` uses the executable omission rule.
- `Rule30ReversalLags` chooses the lag. Suppose the single-seed centre has period p from T. `simultaneousLag` bounds a reversal lag by counting the white positions in a matching prefix. For w ≥ p, take one starting phase on which the length-w W words over **all** cycle translates take at most K values. From any K distinct nonnegative cycle offsets, one fixed pair gives arbitrarily late depth w+1 reversals at the difference times p (`everyDifferenceSet`). Counting m whites in that width gives a positive multiplier below 2 to the power m (`shorterMasked`). If W is eventually fixed on every phase but one, `prescribed` reaches depth 2p at each prescribed positive multiple of p.

No centre period is excluded. The growing-memory argument leaves unrestricted lookback open.

### Checks and credits

`Rule30DiagonalReversal` (1,280 lines) imports `Rule30LateObservation` and uses its `History` for full histories; `Rule30ReversalLags` (357 lines) imports it. Core Lean 4.35.0 on `{BASE}`: both build with warnings as errors, and the whole catalogue builds with them (`lake build Ruliology`, {JOBS} jobs). Compiled alone they take about 1.3 s and 0.8 s on an M5 laptop. The stock partial check passes on 10 headlines (389 constants) and 4 headlines (117 constants) with standard axioms only; a planted absent headline fails in each, and the standalone `leanchecker` passes. A dependency check from the 13 main theorems named in the review finds nothing else apart from generated names and `alignedAge`. The module files go from {FROM} to {TO}, `Rule30PrizeKit.lean` gives the new count, and the two rows end the table *Added in the kit*.

[Rule 30 Prize entry R30-20261219-db3601](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-db3601). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

This builds on Jen's moving edge, Quint's top-edge flip and finite masked windows, Nersissian's mirrored comparisons, and earlier western word results. Molina and collaborators' `Rule30OneColumnCapacity` gives the eastern forcing identity behind the memory-one example. Orchard Math Daily reported the missing moving words 00100 and 11011. Related kit results include `Rule30WesternTrace` on alternating centres, Kurtuluş's `Rule30DrivenRightCode` under all drivers and jangsa's `Rule30MaskedPacking` on packet diversity.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
