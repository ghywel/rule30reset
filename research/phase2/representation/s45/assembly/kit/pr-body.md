This adds one catalogue module, `Rule30NegabinaryTripling`, with two data modules under `Rule30Certificates/`. Read in base −2 from its right edge, one step of single-seed Rule 30 is multiplication by three, corrected only at isolated white cells. The corrections recur in every nine consecutive sites, and in every thirteen consecutive columns one of their streams is not eventually periodic.

**The reading.** `Signed.X t` reads the row at tick `t` from its right edge, the cell at depth `j` with weight `(−2)^j`. `Signed.B t` is the same reading of the left ends of the row's horizontal `101` words.

**One tick** (`negabinary_tick`). `X (t+1) = 3 X t − 2 B t` at every tick.
- In the place-value identity `X' = (1+z+z²) X − (2+z) A − 2 B`, with `A` the adjacent black pairs, the coefficient of `A` vanishes at `z = −2`.
- The proof works at `−2` directly. `Signed.local_balance` gives each shared edge of the row a small term; the two copies of each edge cancel, and white padding removes the ends.

**Any jump** (`negabinary_jump`). `X (t+h) = 3^h X t − 2 Σ 3^(h−1−s) B (t+s)`, as `Signed.corrections`.

**The first miss** (`negabinary_first_miss`). For `h = (2q+1)·2^(r+3)` and every starting tick, `X (t+h) − 3^h X t` is `2^(r+5)` times an odd integer. So pure tripling first fails at digit `v₂(h) + 2`, the units digit being digit zero.
- The row's first `r+6` places return with period `2^(r+3)`, from `Rule30RightPeriods` (`Per 5 8` and its doubling).
- `3^h − 1` has exactly `r+5` factors of two, and the row is odd.

**Nine sites** (`hole_every_nine`). After any tick, some later row has a horizontal `101` centred in any nine consecutive sites.
- On an eleven-cell strip with arbitrary exterior cells, a step that avoids `101` on both rows lowers a ten-bit rank or keeps it and lets the first ten cells force their next values. `Rule30Certificates/NegabinaryNine` checks this by `decide +kernel` over all 8,192 inputs.
- Permanent avoidance would make two adjacent columns periodic, against `Rule30Jen`.

**Thirteen columns** (`aperiodic_101_in_thirteen`). Among any thirteen consecutive columns, the `101` indicator of at least one is not eventually periodic in time.
- **The decoder** (`Pulse.decoder`, in `Rule30Certificates/NegabinaryDecoder`). Six consecutive `101` records of the thirteen interior sites of a fifteen-cell window, with its next terminal state (the first fourteen cells and the OR of the last two), determine the terminal state one tick earlier.
- **Its finite step** (`Pulse.base`) is one bit-sliced evaluation. Each cell position of all 32,768 terminal rows is one bit of one integer, so one run of the circuit checks every row. The circuit is written once over an abstract set of operations; `Hom` lemmas show that bit `r` of the integer run is the Boolean run on row `r`, and further lemmas tie rows to Rule 30's cells.
- **The argument** (`Pulse.thirteen`). If all thirteen streams were eventually periodic, sampling terminal states at a common period repeats one, and the decoder carries the repeat back through the tail: two adjacent periodic columns, against `Rule30Jen`.

**Scope.** Neither band result singles out a column, the centre included. All three prize problems remain open.

**Layout.** The portal entry's single module, cut at its namespaces with no proof line changed.
- `Rule30Certificates/NegabinaryNine` holds namespace `Nine`, with the rank table and its check.
- `Rule30Certificates/NegabinaryDecoder` holds namespace `Pulse`, with the bit-sliced certificate.
- `Rule30NegabinaryTripling` holds `Signed` and declares the five row headlines.
- The namespaces sit under `Ruliology.CellularAutomata.Rule30NegabinaryTripling`. One comment drops the name of the script that generated the rank table. The [script](https://github.com/ghywel/rule30reset/tree/main/research/phase2/representation/s45/assembly/kit) that makes the kit form is in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `ea4a457`.
- **Build.** All three modules build. `NegabinaryDecoder` takes 21 s and peaks at 5.2 GB on an M5 laptop, above the catalogue's 4 GB guideline; with `Pulse.base` stubbed it takes 1 s and 0.4 GB, so the kernel's evaluation of that one theorem is the whole cost. If you would rather have it under 4 GB, we can split `allCases` into separately checked parts. `NegabinaryNine` takes under a second. Warnings: four exponent-threshold notices on the `2^32768` literals and four deprecated names (`if_pos`, `if_neg`), all in `NegabinaryDecoder`. `lake build Ruliology` passes on this branch.
- **Stock partial check.** `Rule30NegabinaryTripling` passes with its five row headlines, with standard axioms only. The standalone `leanchecker` passes on all three modules.
- **Portal.** The entry carries the same Lean in its `Rule30Submission` namespaces. It passed the portal's kernel replay at the verifier's revision, with standard axioms only.
- **Catalogue.** The module files go from 760 to 763, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*, and the two data modules head *Certificate data*.

**Portal entry.** [{PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.** The kit's `Rule30RightPeriods` and `Rule30Jen`.
- **Closest earlier results.**
  - Molina's `Rule30SignedClusterInverse` evaluates an integer identity for the sum of a row and its image. Here the base cancels the adjacent-pair term in the difference from tripling.
  - Molina's `Rule30FourBondAperiodicity` makes one of any four adjacent horizontal `11` bond streams aperiodic. The bands here use the isolated white of `101` instead.
  - KDRonald3 and Claude's recurrent three-cell windows (R30-20261115-2d4add) allow `101` in a set with three other words.
  - Cappallo's `Rule30EvasivenessCertificate` and Molina's `Rule30JointCapacity` already use parallel bit operations in kernel checks.
