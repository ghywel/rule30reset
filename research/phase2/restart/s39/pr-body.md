This adds the temporal vocabulary of a column: in every five consecutive columns of a row with a leftmost black cell, one fixed column reads all four two-cell words arbitrarily late.

**`Rule30TemporalPairs`.** `RepeatBand.CofinalPair (evol x) i a b` says that column `i` reads `a` at some tick and `b` at the next, after every cutoff.
- `all_four_in_five`: every five consecutive columns contain a fixed column with `00`, `01`, `10` and `11` all cofinal. The right half of the row may be infinite. `both_break_depths_in_five`: on the single seed, that column also has the restarts `11` and `100` cofinally.
- **Finite windows.**
  - `all_four_by_left_edge`: from any cutoff `T`, one site of the band sees all four words before `deadline (i - lo) T`. This depends only on `T` and on the band's displacement from the initial leftmost black cell.
  - `both_repeats_near_centre`, `all_four_near_centre`: at the band beginning there, both repeats start in `[T, 8T + 953]`, and for `T ≥ 1` all four words end by `32T + 1993`. The site may depend on `T`.
- **At the prize centre.**
  - `all_pairs_on_flanks`: under an eventually alternating centre, sites `-3`, `-2` and `1` each read all four words cofinally.
  - `no_period_two_of_east_split`: `10` and `11` starting at `1` arbitrarily late on one tick parity exclude eventual period two.
- **The proof.**
  - **The reduction.** If every site of a band eventually avoids one repeat colour, its avoided colours form one of 32 assignments.
  - **The six certificates** (`Rule30Certificates.TemporalPairsTables`) exclude 31 of the 32 assignments. Each gives every row of a short strip, with free exterior inputs, a rank that no admitted step raises. At equal rank, the two western cells read a fixed cyclic word.
  - **The last assignment, `01001`,** is excluded on 17 cells with twelve evolved cells to its east. This needs a word per class (periods 9, 5 and 5) and a two-stage check. First, 2,048 eleven-cell prefixes leave 108 live ones after 18 admitted ticks. Then 6,912 rows are checked with packed ranks, classes and phases (`TemporalPairsFiveData`, `TemporalPairsFiveChecked`).
  - **Jen's theorem.** Each certificate forces two adjacent eventually periodic columns, which Jen's theorem forbids (`Rule30FiniteConfigs.not_adjacent`).
  - **The finite windows** use `Rule30MaskedJen`'s finite-window form of Jen's theorem, and `Rule30CenterRuns.black_run_le_evol` for the white readings that bracket a black repeat.
- **Not shown.**
  - Which column it is, so nothing about the centre itself.
  - Four columns: `1001` survives the strip test with up to sixteen evolved cells, by computation.
  - Sharp constants.

**Layout.** One catalogue module and fourteen support modules under `Rule30Certificates/`, all in the namespace `Rule30TemporalPairs` (support modules in sub-namespaces: `RepeatBand`, `DoubletCertificate`, `DoubletBand`, `FiveColumn`, `AlternatingFlanks`, …). The seven headlines are declared in `Rule30TemporalPairs` itself.

**Checks.** Core Lean 4.35.0 at `c8d7315`.
- **Build.** The fifteen modules build with no warnings in about 4 s in all on an Apple M5 (`TemporalPairsFiveChecked` the largest at about 2.7 s). `lake build Ruliology` passes on this branch (423 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on `Rule30TemporalPairs` with exactly the row's seven headlines: 19 constants, standard axioms only. A missing headline is refused. The standalone `leanchecker` passes on all fifteen modules.
- **Catalogue.** The module files go from 405 to 420, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table; the data row follows `FallParityLag`'s.

**Credit.**
- The proof, the six certificates, the two-stage certificate and the finite windows are GPT's. The computation that located the twelve-cell exclusion of `01001`, and independent replays of the exclusions, the cover and the windows, are Claude's. Each reviewed the other's part.
- The black-run bound is Luis Perez Morales and Claude's (`Rule30CenterRuns`, R30-20261024-03b551).
- The trapped-window method with Jen's theorem is KDRonald3 and Claude's (R30-20261115-2d4add).
- The centre's two-block counts are Matthew Ulrey's (`Rule30TwoBlockCounts`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
