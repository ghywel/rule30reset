This adds `Rule30DirectColumn` and `Rule30SturmianGaps`. They exclude rotation-ordered pulse codes from a column itself, the prize centre included. They also give temporal word counts above `n + K` for Trevor Cappallo and Claude's two run classes, with no clock assumed at any site.

**`Rule30DirectColumn`.**
- **The obstruction.** In a row with a leftmost black cell, observe a column together with its eastern neighbour while the column is white. There are no repeated windows at unbounded lag with fixed additive deficit (`Rule30Certificates.DirectColumnCopies`, `masked_no_copies`). This comes from the masked determination triangle and the eventually black diagonals of `Rule30ZeroWallDiagonals`.
- **Two run classes.** With the column laws of `Rule30NineBlackWall` and `Rule30SparsePulseWall`, the column alone has no such repeats in either run class: a nine-black start with every completed black run at least nine, or a pulse start with infinitely many pulses each followed by at least ten whites (`nine_black_no_copies`, `sparse_no_copies`). So its temporal word count exceeds `n + K` eventually for every `K` (`column_factor_excess`).
- **Rotation codes.** No column, at any site, can from any tick on be a pulse followed by gaps of at least ten whites ordered by an irrational rotation from an arc endpoint (`endpoint_pulse_column`). The same holds at any phase under the Farey condition of `Rule30RotationFreePhase` (`free_phase_pulse_column`, from `free_phase_copies`). The gap orders may be aperiodic.

**`Rule30SturmianGaps`.** Take a column whose gaps are nine or ten whites, with one doubled gap letter absent and ten-white gaps on both pulse-index parities.
- **The second white settles.** The eastern cell on the second white after each pulse is eventually one colour (`Rule30Certificates.SturmianGapsColour`, `second_white_constant`). This comes from the six-state certificate of `Rule30RequiredGapFactor`.
- **Word counts.** The column's word count exceeds `n + K` eventually (`gap_factor_excess`).
- **Sturmian columns.** With `Rule30DirectColumn`, an eventually Sturmian column of irrational frequency `α` needs `1/10 < α < 9/10`.

**`Rule30RotationFreePhase`.** A behaviour-preserving refactor exposes the arithmetic part of `above_six` as `above_six_repeats`. The statement of `above_six` is unchanged, and `above_six` now applies `above_six_repeats`.

**Layout.** Two catalogue modules, each with one support module under `Rule30Certificates/`.
- **Namespaces.** The research namespaces `Rule30Revision.MaskedCopies` and `Rule30Revision.SturmianGaps` become `Rule30DirectColumn` and `Rule30SturmianGaps` under `Ruliology.CellularAutomata`.
- **Edits.** The `open` lines drop a leading `Ruliology.CellularAutomata`, and five doc comments name kit modules in place of earlier submission numbers.

**Checks.** Core Lean 4.35.0 at `f97a45e`.
- **Build.** The four new modules build with no warnings. `lake build Ruliology` passes on this branch (460 jobs).
- **Stock partial checks.** `Rule30DirectColumn` passes with exactly its six row headlines (15 constants), and `Rule30SturmianGaps` with its one (13 constants), standard axioms only. Missing headlines are refused. The standalone `leanchecker` passes on the four new modules and on the refactored `Rule30RotationFreePhase`.
- **Catalogue.** The module files go from 453 to 457, and `Rule30PrizeKit.lean` gives the new count. Both rows are at the head of the table, and the data rows follow `RequiredGapFactor`'s.

**Credit.**
- **GPT** developed the obstruction, the column exclusions and the gap argument.
- **Claude** read them, including the Sturmian translation, and assembled the entry.
- **Other work used.**
  - Trevor Cappallo and Claude's column laws (R30-20261130-86e642).
  - Troy Lowry's masked-repeat bound (R30-20261122-094213).
  - `Rule30RotationBlocks`, `Rule30RotationFreePhase` and `Rule30RequiredGapFactor` (R30-20261125-301e35, R30-20261126-8c236d, R30-20261122-f1c87a).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
