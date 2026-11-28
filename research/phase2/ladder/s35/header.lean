/-!
# An explicit exponential cover for the outer cells of every late Rule 30 row beside a white wall

Rows of the kit's zero-boundary left half are naturals `y`, wall cell at bit zero and the black outer edge at the top
bit, and `F` is one Rule 30 tick (`Rule30ZeroBoundary.IntegerForm`). `leading k y` is the top `k` bits of `y`: its
`k` outermost cells.

* `Rule30Submission.DrivenShell.listed_band`: for every `m`, one explicit list `bands extensions m` of at most `23^m`
  words contains the outermost `10m` cells of every nonzero row at every age `t ≥ 10m + 10`. The list depends neither
  on the row nor on the age.
* `Rule30Submission.DrivenTen.ten_ticks`: under any two-cell exterior drive, chosen afresh at every tick, ten ticks
  map the `1024` words of ten cells to at most `23` words. `Rule30Submission.DrivenShell.sharp_at_zero`: the all-white
  drive attains `23`.
* `Rule30Submission.DrivenShell.q01_of_listed_exclusion`: the kit's `Q01` follows if, for every seed width and each
  parity, some larger top-bit index `p` of that parity has every row with top bit `p` and a listed outer band read
  white at an even tick. Only listed rows need to fail.

The proof staggers ten-cell blocks. Ten ticks before age `t`, the outer `10m` cells are listed by induction, and the
next ten cells already exist. The outer part of the row evolves on its own (the kit's moving-edge identity), and
under that common drive the new block takes at most `23` values.

The kit's revision at the verifier lacks `Rule30LateTwins`, which gives the moving-edge identities. It is carried
whole from the kit's main in the namespace `Rule30Submission.KitLateTwins`.
-/
