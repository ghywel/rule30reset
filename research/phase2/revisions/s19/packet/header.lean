/-!
# Rotation-ordered pulse columns cannot be a Rule 30 column itself, and two run classes have temporal complexity above n + K

Rows have a leftmost black cell; `evol x t i` is column `i` at tick `t`. No clock is assumed at any site.

* `Rule30DirectColumn.masked_no_copies`: a column observed together with its eastern neighbour while white has no
  repeated windows at unbounded lag with a fixed additive deficit. `complexity_excess` turns that into a temporal
  word count above `n + K` eventually for every `K`.
* `Rule30DirectColumn.nine_black_no_copies`, `sparse_no_copies`: with Trevor Cappallo and Claude's column laws
  (`Rule30NineBlackWall`, `Rule30SparsePulseWall`), the same holds for the column alone in either run class, and
  `column_factor_excess` gives its word count.
* `Rule30DirectColumn.endpoint_pulse_column`, `free_phase_pulse_column`: the column cannot read rotation-ordered gaps
  of at least ten whites forever, from an arc endpoint (`endpoint_copies`) or at any phase under the
  denominator-ratio condition of `Rule30RotationFreePhase` (`free_phase_copies`).
* `Rule30SturmianGaps.second_white_constant`, `gap_factor_excess`: for gaps of nine or ten whites with one doubled
  letter absent and ten-white gaps on both pulse parities, the eastern cell on the second white settles and the
  word count again exceeds `n + K`.

The verifier's kit revision lacks the kit modules these use, so they are carried from the kit's main below, in their
kit namespaces. Their `meta` imports and definitions become plain ones, which a single file runs at elaboration time,
and `Rule30RotationFreePhase` is carried with a refactor that exposes the arithmetic part of `above_six` as
`above_six_repeats`, keeping `above_six`'s statement. This entry's four modules are in `Rule30Submission`.
-/
