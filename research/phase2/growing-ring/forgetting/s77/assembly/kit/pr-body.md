Adds `Rule30RingLoss`, with its import and catalogue row, and an exact count in `Rule30PredecessorCounts`: how many states Rule 30 loses on a ring of `N` cells, in the first tick and in every later one.

Let `lost t N` be the number of rings of `N` cells that no ring of `N` cells turns into in `t` ticks.

**The first tick**

- `numWithPreds_zero_eq_powerSum`, in `Rule30PredecessorCounts`: for every `N ≥ 1` exactly `(powerSum N + 1) / 2` rings have no predecessor, one less if `3 ∣ N`. Here `powerSum N` is the sum of the `N`-th powers of the roots of `x³ = x² + 2`. The module had the relation `c₀ = c₂ + 2 · [3 ∣ N]`, so now all four counts are known.
- `lost_one` says the same for `lost 1 N`.

**Every later tick**

- `every_tick`: no later tick loses more, and for every `T` each of the ticks `1, …, T + 1` loses at least the share `1 - (1 - 2^-L)^⌊N/L⌋` of this number, with `L = 2 T + 9`. So for a fixed tick the share tends to `1`.
- `total_loss`: the same for `t` ticks together. They lose `t · lost 1 N` rings up to such a share, with `L = 2 t + 7`.

**Proof**

- A ring that is lost in a later tick came only from rings without a predecessor.
- If such a ring contains `0^(2 T - 2) 11100000`, each of its next `T` successors contains a run of one or four black cells between two white ones. So each has exactly one predecessor, and the ring costs one state in each of the ticks `1, …, T + 1`.
- Every slot of `L` cells in a ring without a predecessor can be overwritten so that it holds this word and the ring still has no predecessor. This is a check over pairs of the 41 transfer maps.

The bound is far from sharp for small `N`. The module is about rings only, and it decides nothing about the center column.

**Next to what the kit has**

- `Rule30MooreMyhillRings` and `Rule30EntropicBorders` have a ring without a predecessor for every `N`.
- `Rule30IntegerFormImage` (`n1Band_rec`) and `Rule30RightSuperluminalCountsAndBounds` (`phiExcess_rec4`) have the same cubic, for finite rows beside a white wall and for the words of an automaton. #799 counts finite rows beside a white wall by their finite predecessors.
- `AllGapContraction` in `equivalents` bounds the words on the line that avoid these runs now and `g` ticks later. It does not count rings. With its bound the error here would fall faster. This proof needs core Lean only.

**Reused from the kit**

- `Rule30Predecessors`: `fn`, `fn_append`, `predCount_eq`, `predCount_rotate`, `hasPreds`, `mem_allFn`.
- `Rule30PredecessorCounts`: `regs`, `nodup_regs`, `numWithPreds_zero`, `numWithPreds_three`.
- `Rule30SpatialPeriodLifting`: the 41 maps `oneCodes` and `zeroCodes`, `word_class`, `eval_word`.

There is no certificate. Each of the two modules builds in about a second. `lake build` succeeds on `a2dbf4d` (1,345 jobs). `Check.lean` passes on the 3 theorems of `Rule30RingLoss` with the standard axioms only, and `leanchecker` replays both modules.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
