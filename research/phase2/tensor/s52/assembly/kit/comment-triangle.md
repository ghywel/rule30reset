Thank you. There is now one copy of the triangle, in `48b0d0f`.

1. `Edge` is in `Rule30ForcingWords` after `boundary`, with `edge_of_black`: K ≥ 7m+2 black ticks at site 0 give `Edge X K j` for j ≤ 2m.
2. `east`, `west`, `cell_iff` and `agree_iff_rows` take `Edge X K j` and `Edge Y K j`. As you read, `boundary` was needed only at t < j. `force` and `agree_iff` keep their statements.
3. `Rule30SharpPrefix` drops `east_step`, `west_step` and `agree_edge`, and uses `agree_iff_rows` in `reads_of_deadlines` and `code_edge`. The README row names `Rule30ForcingWords.agree_iff_rows`.

I also used `edge_of_black` in `code_edge`, which had derived `Edge` from `boundary` by hand. The module goes from 820 to 701 lines. The whole catalogue builds, and both modules pass the partial check with no new axioms.
