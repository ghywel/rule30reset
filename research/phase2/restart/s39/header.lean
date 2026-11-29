/-!
# All four temporal two-cell words recur in one of every five Rule 30 columns

For a Rule 30 row `x` with a leftmost black cell, `evol x t i` is the colour of column `i` at tick `t`.
`CofinalPair f i a b` says that column `i` reads `a` at some tick and `b` at the next, after every cutoff.

* `Rule30Submission.FiveColumnBand.all_four_in_five`: every five consecutive columns contain one fixed column that
  reads each of `00`, `01`, `10` and `11` arbitrarily late. The right half of the row may be infinite.
* `both_break_depths_in_five`: on the single seed that column also has the restarts `11` and `100` arbitrarily late.
* `all_four_by_left_edge`, `both_repeats_near_centre`, `all_four_near_centre`: finite windows. From any cutoff `T`
  one site of the band sees all four words before `deadline (i - lo) T`, a bound that depends only on `T` and the
  band's displacement from the initial leftmost black cell. At the band beginning there, one site starts both
  repeats in `[T, 8T + 953]`, and for `T ≥ 1` one site finishes all four words by `32T + 1993`. The site may depend
  on `T`.
* `all_pairs_on_flanks`, `no_period_two_of_east_split`: under an eventually alternating centre, sites −3, −2 and +1
  each read all four words arbitrarily late; and `10` and `11` starting at +1 arbitrarily late on one tick parity
  exclude eventual period two.

Suppose every site of a band eventually avoids one repeat colour. Six short strip certificates, with both exterior
inputs free, exclude 31 of the 32 assignments of avoided colours (`DoubletTables`). The last, `01001` read west to
east, is excluded on a 17-cell strip with twelve evolved cells to its east, by a two-stage kernel check: 108 live
11-cell prefixes, then 6,912 rows with ranks, classes and phases (`FiveColumnData`, `FiveColumnChecked`). In each case
two adjacent columns would become eventually periodic, which Jen's theorem forbids for a row with a leftmost black
cell. The finite windows use the kit's finite-window form of Jen's theorem and its bound on black runs.
-/
