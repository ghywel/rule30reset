/-!
# Five columns suffice for all four temporal pairs in Rule 30

For a Rule 30 row `x` on the integer line, `evol x t i` is the colour of column `i` at tick `t`.
`CofinalPair f i a b` says that column `i` reads `a` at some tick and `b` at the next, after every cutoff, and
`PairLag x i L` that columns `i` and `i + 1` eventually agree with themselves `L` ticks later, on every tick from a
common start.

* `Rule30Submission.FiveColumnDichotomy.five_or_lag`: for every row and every five consecutive columns, one fixed column
  reads each of `00`, `01`, `10` and `11` after every cutoff, or an adjacent pair starting at offset 0, 1 or 2 has
  `PairLag` 45. For a row with a leftmost black cell Jen's theorem rules out the second, and
  `FiveColumnRunWindows.pairs_and_run_ends` gives the four pairs and the four triples `001`, `011`, `100`, `110`
  cofinally at one fixed site.
* `FourColumnBoundary.aperiodic_control`: five is sharp among rows whose columns are all aperiodic. Every prescribed
  initial tail on sites 5 and east extends to a row with black cells arbitrarily far west, no eventually periodic
  column, and the repeats `11`, `00`, `00`, `11` missing for ever at sites 0 to 3. Whether four columns suffice for
  rows with a leftmost black cell is open.
* `FiveColumnRunWindows.repeats_at_left_edge`, `onsets_at_left_edge`, `four_triples_at_left_edge`, and the displaced
  forms `all_four_by`, `four_triples_by`: finite windows for rows with a leftmost black cell. In the five columns
  beginning there, one site starts both repeats by `2T + 113`; for `T ≥ 1`, one site finishes `011` and `100` by
  `4T + 126`, and one finishes all four triples by `8T + 258`. The site may depend on `T`.
* `RunStarts.white_run_le_evol`: a white run starting on or inside the moving left edge of a row with a leftmost black
  cell is at most two longer than its distance from that edge.
* `AlternatingFlanks.all_pairs_on_flanks`, `no_period_two_of_east_split`: under an eventually alternating centre,
  sites −3, −2 and +1 each read all four pairs cofinally, and `10` and `11` starting at +1 arbitrarily late on one tick
  parity exclude eventual period two.

Six short strip certificates, with both exterior inputs free, cover 31 of the 32 assignments of avoided repeat colours
(`DoubletTables`). For the last, `01001` read west to east, twelve evolved cells to the east leave 29 interior rows of a
17-cell strip, each carrying a phase of one of two western-pair clocks, of periods 5 and 9 (`PairCore`). The control is
a 13-cell game with 2,019 rows, a free western choice in every 28 ticks, and a diagonal argument over the countably many
completions with an eventually periodic column or a bounded western support (`FourColumnForks`, `FourColumnBoundary`).
-/
