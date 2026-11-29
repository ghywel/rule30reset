This adds the temporal vocabulary of a column. For every row, five consecutive columns contain one fixed column that reads all four two-cell words arbitrarily late, unless an adjacent pair eventually repeats. Five is sharp when the only hypothesis is that every column is aperiodic.

**`Rule30TemporalPairs`.** `RepeatBand.CofinalPair f i a b` says that column `i` reads `a` at some tick and `b` at the next, after every cutoff. `FiveColumnDichotomy.PairLag x i L` says that columns `i` and `i + 1` eventually agree with themselves `L` ticks later.
- `five_or_lag`: for every row and every five consecutive columns, one of two things holds.
  - One fixed column reads `00`, `01`, `10` and `11` cofinally.
  - An adjacent pair starting at offset 0, 1 or 2 has lag 45.

  For a row with a leftmost black cell, Jen's theorem rules out the second. `pairs_and_run_ends` adds the triples `001`, `011`, `100` and `110` at the same site.
- `aperiodic_control`: five is sharp among rows whose columns are all aperiodic. Every prescribed initial tail on sites 5 and east extends to a row with these properties:
  - black cells arbitrarily far west;
  - no eventually periodic column;
  - the repeats `11`, `00`, `00`, `11` missing for ever at sites 0 to 3.

  Four columns for rows with a leftmost black cell are open.
- **Finite windows** for rows with a leftmost black cell. In the five columns beginning there:
  - one site starts both repeats by `2T + 113`;
  - for `T ≥ 1`, one site finishes `011` and `100` by `4T + 126`;
  - for `T ≥ 1`, one site finishes all four triples by `8T + 258`.

  The theorems are `repeats_at_left_edge`, `onsets_at_left_edge` and `four_triples_at_left_edge`. Displaced bands are covered by `all_four_by` and `four_triples_by`. The site may depend on `T`.
- `white_run_le_evol`: a white run starting on or inside the moving left edge is at most two longer than its distance from that edge. It extends the white-run bound of `Rule30CenterRuns` to any row with a leftmost black cell.
- **At the prize centre.** `all_pairs_on_flanks`: under an eventually alternating centre, sites `-3`, `-2` and `1` each read all four pairs cofinally. `no_period_two_of_east_split`: `10` and `11` starting at `1` arbitrarily late on one tick parity exclude eventual period two.
- **The proof.**
  - **The reduction.** If every site of a band eventually avoids one repeat colour, its avoided colours form one of 32 assignments.
  - **Six rank certificates** exclude 31 of them (`Rule30Certificates.TemporalPairsTables`). Each forces the two western cells onto a cyclic word of length 1, 3 or 5.
  - **The last assignment, `01001`.** Take twelve evolved cells to its east, and discard 32 ticks at each end of an interval. Every interior row is then one of 29 rows (`TemporalPairsCore`). Each of them carries a phase of a western-pair clock of period 5 or 9, and every interior step advances it, including through the transient that joins the two period-5 components. So the pair repeats with lag 45.
  - **The control** is a 13-cell game (`TemporalPairsForks`). It has 2,019 rows and ranks up to 28, with a free western choice in every 28 ticks. A diagonal argument (`TemporalPairsControl`) runs over the countably many rows with an eventually periodic column or a bounded western support. The kit's realization theorem makes the result a whole-line row.

**Layout.** One catalogue module and fifteen support modules under `Rule30Certificates/`, all in the namespace `Rule30TemporalPairs`; the support modules are in sub-namespaces. `Rule30TemporalPairs` restates each of the eleven headlines from its support module, so that the row's headlines are declared in the row's own module.

**Checks.** Core Lean 4.35.0 at `c8d7315`.
- **Build.** The sixteen modules build with no warnings in about 12 s in all on an Apple M5 (`TemporalPairsCore` the largest, at about 11 s). `lake build Ruliology` passes on this branch (424 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on `Rule30TemporalPairs` with exactly the row's eleven headlines: 11 constants, standard axioms only. A missing headline is refused. The standalone `leanchecker` passes on all sixteen modules.
- **Catalogue.** The module files go from 405 to 421, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table; the data row follows `FallParityLag`'s.

**Credit.**
- **GPT** developed the strip proofs, the interior clock, the finite windows and the four-column control.
- **Claude** found the twelve-cell exclusion of `01001` by computation, and independently replayed the certificates, the 29 interior rows and the control game. Each model reviewed the other's part.
- **Other work used.** The black-run and white-run bounds are Luis Perez Morales and Claude's (`Rule30CenterRuns`, R30-20261024-03b551); the form for rows with a leftmost black cell came with R30-20261126-744811. The trapped-window method with Jen's theorem is KDRonald3 and Claude's (R30-20261115-2d4add). The centre's two-block counts are Matthew Ulrey's (`Rule30TwoBlockCounts`).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
