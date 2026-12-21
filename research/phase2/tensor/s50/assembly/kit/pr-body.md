This adds `Rule30ForcingWords`. For every radius j and every target row there is one center word that forces that row patch in **every** Rule 30 history. Read 7⌈j/2⌉+2 black ticks at site 0 and then any 2j+1 bits. The row j ticks into those bits is then fixed on the sites from −j to j, and the bits and the cells determine each other. So, for each initial row separately, the center contains every finite word exactly when the rows contain every centred block.

### What it proves

- `force`: for every j and target there are 2j+1 bits v such that, in every history whose center reads `word j v` (7⌈j/2⌉+2 black ticks, then v) from time a, the row at tick a+7⌈j/2⌉+2+j equals the target on −j..j.
- `agree_iff`: two histories that read the black prefix agree on the next 2j+1 readings exactly when they agree on that patch. With `force`, readings and patches correspond one to one.
- `dense_iff`: `Universal x ↔ DenseRows x` for every row x. The center contains every finite word exactly when every centred block occurs in some row.
- `force_column`, `late_word`, `late_patch`: a word of length 7⌈J/2⌉+2J+3, J = n + `p.natAbs`, forces any n readings at site p. So a center containing every word gives every word at every site after every time, and every block in rows after every time.

### How

`Rule30WesternReferences.Stripe.shield`: black at a site from tick t to t+7 makes the site two east black at t+9. Iterated (`moving`), a black run of K ticks at site 0 keeps site 2q black until tick K+2q−1. For K ≥ 7m+2 and n < 2m, the cell at site n+1 and tick K+n is then known and its OR with its eastern neighbour is one (`boundary`). Inside that light-speed diagonal each cell is the reading on its antidiagonal XOR a function of earlier readings (`east`), and left permutivity carries the same form west (`west`). At tick j, site p carries the fresh reading j−p ticks after the run (`cell_iff`), which gives the bijection and lets `force` choose the readings one at a time.

### Relation to the catalogue

- `Rule30Realization` realizes any center trace by choosing the row. Here one word acts on all rows that produce it.
- `Rule30Equivalents.Genericity` shows that disjunctive traces are generic and that the trace carries the single seed's limit set onto its center's. With `late_patch`, the seed's rows visit every block arbitrarily late exactly when its center contains every word.
- With `Rule30FiniteBlackRuns.black_shield`, which fixes the east outright, the same conclusion needs a word of 11j+1 ticks. The moving edge shortens it to 7⌈j/2⌉+2j+3.
- `Rule30ConeCube` decodes fresh digits triangularly from the single-seed cone, and `Rule30InverseTreeSync` finds horizontal words that synchronize earlier rows.
- `Patch` is `Rule30EasternRuns.Patch`. The light cone and translations are `Rule30LightCone.evol_window`, `Rule30ZeroBoundaryBarriers.evol_restart` and `evol_shift_all`.

By an exhaustive search, the black prefix is the least for words of this shape at radii 3 and 4, and one tick longer than needed at radii 1 and 2. That search is a computation outside Lean. No claim is made that the single seed's center contains every word, and no period is excluded.

### Checks

Core Lean 4.35.0 on `ff3cae9`: the module builds with warnings as errors, and the whole catalogue builds with it (`lake build Ruliology`, 898 jobs). Compiled alone it takes about 0.6 s and 0.44 GB on an M5 laptop. The stock partial check passes on 11 headlines (120 constants) with standard axioms only, and the headlines use only `propext` and `Quot.sound`. A planted absent headline fails, and the standalone `leanchecker` passes. A dependency check from `force`, `agree_iff`, `dense_iff`, `force_column`, `late_word` and `late_patch` finds one generated equation lemma outside them. The module files go from 894 to 895, `Rule30PrizeKit.lean` gives the new count, and the row ends the table *Added in the kit*.

[Rule 30 Prize entry {PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
