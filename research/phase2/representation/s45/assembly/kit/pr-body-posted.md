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
- **Its finite step** (`Pulse.base`) uses four bit-sliced kernel checks. The two outer choices specify whether the last terminal bit changes and the easternmost parent bit of the first history. For each of the four combinations, the circuit still checks all 32,768 terminal rows at once. The circuit is written once over an abstract set of operations; `Hom` lemmas show that bit `r` of the integer run is the Boolean run on row `r`, and further lemmas tie rows to Rule 30's cells.
- **The argument** (`Pulse.thirteen`). If all thirteen streams were eventually periodic, sampling terminal states at a common period repeats one, and the decoder carries the repeat back through the tail: two adjacent periodic columns, against `Rule30Jen`.

**Scope.** Neither band result singles out a column, the centre included. All three prize problems remain open.

**Layout.** The three modules use the portal proof with a smaller peak memory requirement. In the decoder, four proofs of the cases for `a,c` and a two-element list lemma replace the single proof of `allCases`. The circuit, statement of `base` and five headlines are unchanged.
- `Rule30Certificates/NegabinaryNine` holds namespace `Nine`, with the rank table and its check.
- `Rule30Certificates/NegabinaryDecoder` holds namespace `Pulse`, with the bit-sliced certificate.
- `Rule30NegabinaryTripling` holds `Signed` and declares the five row headlines.
- The namespaces sit under `Ruliology.CellularAutomata.Rule30NegabinaryTripling`. One comment drops the name of the script that generated the rank table. The [original splitting script](https://github.com/ghywel/rule30reset/tree/main/research/phase2/representation/s45/assembly/kit) and the [four-part proof](https://github.com/ghywel/rule30reset/blob/main/research/phase2/representation/s45/release/split.py) are in the rule30reset record.

**Checks.** Core Lean 4.35.0 at `0ae9fd4`.
- **Build.** All three modules built with Lean 4.35.0, and the whole catalogue builds with them (`lake build Ruliology`, 784 jobs). The four-part decoder build took about 14 seconds and peaked at 3.43 GB of resident memory on an M5 laptop. The decoder emits four exponent-threshold notices and four deprecated-name warnings.
- **Stock partial check.** `Rule30NegabinaryTripling` passes with its five row headlines, with standard axioms only. The standalone `leanchecker` passes on all three modules.
- **Portal.** The portal proof uses one evaluation of `allCases` in the `Rule30Submission` namespace. Local kernel replay at the verifier’s revision passed with standard axioms only.
- **Catalogue.** The module files go from 778 to 781, and `Rule30PrizeKit.lean` gives the new count. The row ends the table *Added in the kit*, and the two data modules head *Certificate data*.

**Portal entry.** [R30-20261216-00a647](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261216-00a647).

**Credit.** Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).
- **Other work used.** The kit's `Rule30RightPeriods` and `Rule30Jen`.
- **Closest earlier results.**
  - Molina's `Rule30SignedClusterInverse` evaluates an integer identity for the sum of a row and its image. Here the base cancels the adjacent-pair term in the difference from tripling.
  - Molina's `Rule30FourBondAperiodicity` makes one of any four adjacent horizontal `11` bond streams aperiodic. The bands here use the isolated white of `101` instead.
  - KDRonald3 and Claude's recurrent three-cell windows (R30-20261115-2d4add) allow `101` in a set with three other words.
  - Cappallo's `Rule30EvasivenessCertificate` and Molina's `Rule30JointCapacity` already use parallel bit operations in kernel checks.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
