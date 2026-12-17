This adds one catalogue module, `Rule30SignedDamage`, with one data module, `Rule30Certificates/MaskHistories`. Read Rule 30 rows from a right edge that moves one site east per tick, and mark the western cell of every black–white–black triple. Six whole `101` maps expose any single changed cell, and nine determine any row. Both counts are sharp. In the base −2 reading of `Rule30NegabinaryTripling` the nonzero signed difference of two rows differing at finitely many sites triples, corrected by the difference of their maps, and its sign follows the leftmost difference.

**The frame.** Bit `j` of a row is the cell at depth `j` from the right edge, with white to the east and any western extension, finite or not. `run a t` is the row after `t` ticks, and `mark a j` holds when depths `j`, `j−1`, `j−2` read black, white, black.

**Six maps for one change** (`six_maps_expose_a_flip`). If two rows differ in exactly one cell, their maps differ at one of ticks 0 to 5. The rows `100000` and `100001` keep equal maps through tick 4 (`five_maps_can_miss_a_flip`).

**Nine maps for a row** (`nine_maps_determine_a_row`, `nine_maps_read_each_depth`). Any two different rows have different maps at one of ticks 0 to 8, and depths below `j + 8` of those maps fix the cell at depth `j`. Two rows of 31 cells that first differ at depth 13 keep equal maps through tick 7 (`eight_maps_can_miss_a_difference`).
- The next cell at depth `j` is the old one XOR the OR of the two old cells east of it. So the nine-tick histories of those two cells and one starting bit fix the column's history and marks.
- `Rule30Certificates/MaskHistories` lists 1,466 pairs of nine-tick histories, from the two white histories beyond the edge, and `Nine.certificate` checks by `decide +kernel` that they are closed under both choices of the next cell and that after a first difference no branch keeps equal marks for seven more depths. `Nine.update` and `Nine.reachable` show that Rule 30's own histories run through the table.
- For a single change the later inputs are shared, and `Six.certificate` separates six ticks of marks within twelve depths.
- An untrusted generator proposed the table. The kernel checks every entry.

**The signed difference.** `read` weighs depth `j` by `(−2)^j`, as in `Rule30NegabinaryTripling`, whose base −2 block this module exports. For two distinct rows that agree at depths `j ≥ n`, the finite difference `D = read b n − read a n` satisfies `D′ = 3D − 2ΔB`, with `ΔB` the same difference of the maps (`DamagePyramid.damage_tick` with two white padding cells and `DamagePyramid.Discount.Tracks.tick` for finite differences with any common western tail). A nonzero difference of maps has a nonzero reading, so a single flip's `D` triples without correction at most five times from the start, every such pair has at most eight consecutive triplings, and both bounds are attained (`one_flip_triples_at_most_five_times`, `no_nine_triplings_in_a_row`, `triplings_attained`).

**The sign** (`DamagePyramid.sign_top`). `D` is never zero and has the sign of its deepest term `(−2)^K (b_K − a_K)`, where `K` is the depth of the leftmost difference.
- One tick multiplies that term by `4` or `−4` (an advance with the cell two sites west of the old front white or black, respectively), `2` (a hold) or `−1` (a one-site retreat) (`DamagePyramid.advance`, `DamagePyramid.hold`, `DamagePyramid.retreat_one`).
- A retreat of `r` sites reverses the sign exactly when the old black copy's new cell at the new front differs from `r mod 2` (`DamagePyramid.retreat_sign`). For every `r ≥ 2` one shared cell `r + 1` sites east of the front chooses either sign while the whole signed input difference stays fixed (`DamagePyramid.both_signs`).

**Size.** `|D| < 2^(K+1)`, and `2^K` is less than twice the larger of two consecutive `|D|` (`DamagePyramid.two_row_bound`).
- A 96-tick estimate (`DamagePyramid.Discount.discount96`) gives that the series of `ΔB_t / 3^t` converges exactly when its terms tend to zero, and exactly when `2^(K_t) / 3^t` does. Two thirds of its sum is then `D₀` (`DamagePyramid.Discount.convergence_iff`, `DamagePyramid.Discount.sum_recovers`). No assumption on the front's speed enters.
- On the single seed, the first 400 left diagonals repeat with period 8 from tick 501 and diagonal 399 is white from tick 501 onwards (`Ride.returns`, `Ride.white`, with `Rule30Diagonals`). The flip at depth 1200 of row 800 then advances every tick, with `2^(1199+2n) < |D_n| < 2^(1201+2n)` (`Ride.growth`).

**Scope.** This reader uses a growing width to reach the centre and gives no conclusion about the periodicity of the centre column. All three prize problems remain open.

**Layout.** The module carries the portal proof under `Ruliology.CellularAutomata.Rule30SignedDamage`.
- `Rule30Certificates/MaskHistories` holds the table and the two kernel checks, covering Nine's `pack` to `go` and `checkBranch` to `verified`, and Six's `tryBits` to `certificate`.
- `Rule30SignedDamage` holds the rest. Eight of the eighteen headlines are in the final section. The other ten appear with their proofs earlier in the module.
- The portal source carries a copy of the base −2 block, because `Rule30NegabinaryTripling` is newer than the verifier's revision. Here it is replaced by `export Rule30NegabinaryTripling.Signed (bit hole flux local_balance prev child mark read partial_sum finite_tick)`. The two blocks agree statement for statement.
- `Ride.toggle` is public here, because the module system exports the body of `Ride.perturbed`. Comments drop the names of the scripts that generated the table and found the witnesses. The [generator](https://github.com/ghywel/rule30reset/blob/main/research/phase2/representation/damage-review/graph.py) and the [script that writes this module](https://github.com/ghywel/rule30reset/blob/main/research/phase2/representation/s46/assembly/kit/kit_form.py) are in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `ff51288`.
- **Build.** Both modules build with Lean 4.35.0, and the whole catalogue builds with them (`lake build Ruliology`, 814 jobs). Each module compiled alone in under a minute and below 4 GB of resident memory on an M5 laptop. Neither emits a warning.
- **Stock partial check.** `Rule30SignedDamage` passes with its eighteen headlines, standard axioms only, 570 constants. A planted absent headline fails. The standalone `leanchecker` passes on both modules.
- **Portal.** The portal source, with the copied block, passes the stock check at the verifier's revision, 632 constants, 18 of 18 headlines, standard axioms only.
- **Catalogue.** The module files go from 809 to 811, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*, and the data module heads *Certificate data*.

**Portal entry.** [R30-20261217-5966c7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-5966c7).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.** The kit's `Rule30NegabinaryTripling`, `Rule30Jen` and `Rule30Diagonals`.
- **Closest earlier results.**
  - `Rule30ErrorEdge` and `Rule30RootedFront` (with portal entries R30-20261105-0c74ef, R30-20261112-bf2edf, R30-20261112-ba869b and R30-20261103-e660e4) give the XOR motion and healing of the leftmost difference. Here the base −2 reading adds the sign and which copy is black at the front.
  - `Rule30NegabinaryTripling`'s nine- and thirteen-site results concern spatial bands of marks at fixed sites and a decoder with a terminal state. Here nine counts whole maps over time, with a fixed right boundary.
  - Condrey's `Rule30SourceObservables` recovers a four-cell band at time one from eight ticks of three adjacent `10` sources with the fifth-cell update retained. Here whole rows are read from whole `101` maps.
  - `Rule30EdgeLocation` uses the same eight-tick return of the seed's left diagonals from tick 501.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
