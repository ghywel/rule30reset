# Which triangles a white centre run permits

Let a white run at column $j$ start at tick $a$, have length $L$, and end in a black tick. Let $E$ be the number of consecutive white cells immediately east of $j$ at tick $a$, ending at the first eastern black. The statements below use ordinary full-line Rule 30. If the eastern row is white forever, the cone test below simply discards its $E$ cutoff, and no black-bounded centred gap occurs in that run.

Fix a positive radius $r$. At tick $a+k$, $0\le k<L$, compare two measurements.

| Measurement centred on $j$ | When it occurs | Number of starting ticks in this run |
|---|---|---|
| All $2r+1$ base cells are white, hence its $r+1$ contracting rows are white | $k+r<L$ and $k+r\le E$ | $\max(0,\min(L-1,E)-r+1)$ |
| Those same cells are white **and** both flanking cells are black, so $j$ is the midpoint of this maximal horizontal gap | $k+r=E$ and $E+1<L$ | Exactly one if $r\le E\le L-2$, otherwise zero |

In particular a run hosts at most one newly born, nontrivial black-bounded triangle with this midpoint. If $1\le E\le L-2$, its base is at the run onset, of radius $E$. The black-bounded intervals at later ticks are successively smaller slices of that same triangle. A count of whole triangles and a count of their subtriangles can therefore differ substantially.

Three facts prove the table.

1. A white interval $[A,B]$ on the next row imposes $z_{p-1}=z_p\lor z_{p+1}$ on its parent for every $A\le p\le B$. Thus all the parents from $A-1$ through $B-1$ equal $z_B\lor z_{B+1}$. If any of these is white, the entire enlarged interval $[A-1,B+1]$ is white. In particular, during a continuing white run any positive-radius centred base must extend one place each way when followed backwards.
2. A white base of radius $m$ is equivalent to $m$ white eastern neighbours together with $m+1$ consecutive white centre ticks. Shrinking the base proves necessity. Conversely the eastern interval and the centre clock determine the missing west by Rule 30's left permutivity.
3. The black or white bit at the centre one tick **after** a white cone reaches its tip is the XOR of its two original flanks. Until the tip the shrinking white interval transmits each flank's value one cell inward per tick. If the eastern flank is black, one extra centre white is therefore equivalent to the western flank also being black. A black-bounded radius-$r$ gap forces $r+2$ centre whites, counting the base tick.

The table is `run_profile` in [TriangleGeometry.lean](TriangleGeometry.lean). The existing `col_one` and `pre_triangle` already describe the advancing eastern black and forced western profile during a white run of the singleton. The interval-preimage law is also the elementary white-stripe step in K50.4's backward cascade. This note isolates the exact per-run calendars for the two interpretations of a centred triangle and works for arbitrary full-line histories. [Kit centre-run module](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean)

### Periodic clocks

An eventual alternating centre has no positive-radius centred cone after onset. A white singleton can still lie at the edge of a larger white base. For an eventual $001$ singleton centre the kit's `skeleton_001` supplies an additional fact: the eastern neighbour is eventually white at the first white of each cycle. Accordingly an all-white radius-one base occurs at every first white and only there. No larger centred base occurs. No positive-radius **black-bounded** base can be centred there, because it would force three consecutive centre whites. These claims form `calendar_001`. [Kit period-three skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30EtherThreeSkeleton.lean)

For general clocks it takes an additional argument to determine $E$. The realisation theorem permits every prescribed temporal trace, with any prescribed initial right half, on unrestricted full-line rows. In particular one may realize the very same periodic trace, starting at its white phase, with any chosen finite $E$ on that tick (`free_clearance`). For a permanent white clock and finite $E$, each positive-radius black-bounded gap occurs exactly once at $t=E-r$ when $r\le E$; it never occurs when $r>E$. This follows directly from the two stack theorems. On the stationary all-white and spatial checkerboard rows the centre is identically white in both, yet all positive-radius white cones occur in the former and none in the latter. These unrestricted controls show that even a whole clock does not specify one triangle calendar. They leave open whether a nonconstant periodic clock can coexist with a genuinely non-eventually-periodic positive-radius midpoint calendar. [Kit realisation theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/b4c813f/lean/Ruliology/CellularAutomata/Rule30Realization.lean)

### Verification

Lean 4.35.0 and the stock kit checker passed the nine headlines `band_iff`, `after_tip`, `bracket_iff`, `white_preimage`, `stack`, `bracket_stack`, `run_profile`, `free_clearance` and `calendar_001`, all in namespace `Rule30TriangleGeometry`. The checker replayed 118 owned declarations and reported zero new axioms. Compile the source to `TriangleGeometry.olean` with the kit core library on `LEAN_PATH`, then run the kit's `Check.lean` against module `TriangleGeometry` with `--claim partial` and the qualified headlines.
