This adds one catalogue module, `Rule30SparsePhase`. Take a row with a leftmost black cell and a column with period `p` from `T`, with `k` white ticks per period. A white tick where the eastern neighbour breaks the period bounds the interval before it by its own white count. Cutting the cycle at two such ticks would need more room than the bounds allow. So above an explicit threshold in `k`, the given period is least and only one phase, a white one, can carry western changes, at every multiple of the period.

**Interval bounds** (`Span.segmentLimit`, `Span.periodLimit`, `Span.firstLimits`, `ThreeWhites.period47`). Any interval from `T` that ends at a white date `v` with `E(v+p) ≠ E(v)` has length at most `Span.limit` of its white count, `v` included. No initial edge is needed for this. `Span.limit` begins 0, 9, 23, 48, 82 and continues `b + ⌊(13(⌊b/4⌋+1)+10)/2⌋`, so 223 and 592. With masked Jen, `p ≤ Span.limit k` for every column of every row with a leftmost black cell.
- The step uses the moving wall of `Rule30WallPotential` for the black run before the first white.
- The value 82 for four whites, against 139 from `Rule30FivePairRelay.span`, comes from a width-15 strip check of the 21 remaining prefixes in nine groups.
- For a whole period with three whites, two turns of each of the 162 remaining words give `p ≤ 47`.

**One changing phase** (`threshold`, `bands`, `single`, `least`, `active`, `uniquePhase`).
- **Threshold.** `Span.limit` is convex, so `Span.limit i + Span.limit (k−i) ≤ 9 + Span.limit (k−1)` for `0 < i < k`. If `k = 1` or `p > 9 + Span.limit (k−1)`, no two changes one period apart lie on different phases after `T+p`, even on different turns (`NoSplit`).
- **Least period.** Every eventual period of the column, from any onset, is then at least `p`: a shorter one would split `p` into two whole periods.
- **The phase.** From `T+p` the western neighbour is constant on every phase but one, and that phase is white. For every positive multiple `h` of `p`, every white date from `T+p` on where the eastern neighbour changes at lag `h` lies on it. Arbitrarily late such dates occur there, where the western neighbour changes too, in the windows of `Rule30FiniteMaskedJen.periodic_window`.
- **Bands.** The explicit thresholds are `p ≥ 19`, 33, 58 and 92 for two to five whites. The bound for one white is vacuous as a split.

**The exit phase** (`Exit.exitAtSparse`). For the single seed's centre with `p > 1`, every return to that phase from `T+p` on is a refined white phase of `Rule30ExitPhase` at stride `p` itself, where `Rule30ExitPhase.phase_of_periodic` refines to a multiple of `p`. Its exit signal is not eventually periodic, so the phase lies in one of the two nontrivial cases of `ExitBoundCore`. On the other white phases the eastern neighbour repeats.

**Scope.** These are necessary conditions on an eventual period. No least period above one is excluded, and all three prize problems remain open.

**Layout.** The module carries the portal proof in four sections, in the portal's order.
- The portal source carries the parts of `Rule30PulseRelay`, `Rule30FivePairRelay`, `Rule30WallPotential` and `Rule30ExitPhase` that it uses, since they are newer than the verifier's revision. Here they are imported.
- `Rule30FivePairRelay` is also imported with `import all`, for its private strip and counting lemmas: `Covered`, `allRows`, `push`, `read`, `testSound`, `splitCount`, `countMove`, `countEnd`, `firstWhite` and `blackOfZero`. If you would rather make them public there, the module needs only that change.
- The interval bounds are in `Rule30SparsePhase.Span`, the three-white ceiling in `Rule30SparsePhase.ThreeWhites` and the exit phase in `Rule30SparsePhase.Exit`. So the portal's `Rule30Submission.Rule30SparseSpan.periodLimit` is `Rule30SparsePhase.Span.periodLimit` here.
- The white count is the kit's `Rule30FivePairRelay.count`, and rows evolve by `Rule30Realization.evol`. The [script that writes this module](https://github.com/ghywel/rule30reset/blob/main/research/phase2/periods/s48/assembly/kit/kit_form.py) is in the rule30reset record.
- #747 would improve the step to `b + ⌊(45(⌊b/4⌋+1)+35)/7⌋`, giving 222 and 587 at five and six whites. If it lands first, this module can take its constants.

**Checks.** Core Lean 4.35.0 at `946f547`.
- **Build.** The module builds, and the whole catalogue builds with it (`lake build Ruliology`, 881 jobs). Compiled alone it takes about 36 s and 3.4 GB on an M5 laptop, with no warning.
- **Stock partial check.** `Rule30SparsePhase` passes with its eleven headlines, standard axioms only, 416 constants. A planted absent headline fails. The standalone `leanchecker` passes.
- **Portal.** The portal source, with the carried parts, passes the stock check at the verifier's revision: 751 constants, 11 of 11 headlines, standard axioms only.
- **Catalogue.** The module files go from 877 to 878, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*.

**Portal entry.** [R30-20261219-9a37fe](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-9a37fe).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.**
  - Yevgeniy Antipov's backwards scan in `Rule30SparseWhitePeriods`.
  - jangsa's `Rule30FivePairRelay` and `Rule30WallPotential`.
  - `Rule30PulseRelay`, with Renaud Bosdure's moving wall from `Rule30BlackRuns`.
  - Troy Lowry's `Rule30FiniteStrips`.
  - AIOvernight's `Rule30FastImage`.
  - The kit's `Rule30FiniteMaskedJen`.
  - Tigran Nersissian's `Rule30ExitPhase`.
- **Closest earlier results.**
  - `Rule30FivePairRelay.span` and `Rule30SparseWhitePeriods` bound periods by white count.
  - `Rule30ExitPhase.phase_of_periodic` refines to a multiple of the period.
  - `Rule30QuantitativeMaskedJen` assumes one informative phase for `0111`.
  - `Rule30EtherThreeGate` finds the one free white phase of `001` from its skeleton.
  - `Rule30ClockEntry` characterises the last western error at lag `p`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
