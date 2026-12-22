This adds `Rule30SharpPrefix`. Read K black ticks at site 0 and then 2j+1 free bits. It finds the least K for which the bits fix the row at tick K+j on the sites from −j to j in every history, and shows that this least K is sharp in three senses. It builds on `Rule30ForcingWords` (#780, merged as `71382805`), which gives a sufficient K, and shares its triangle.

### What it proves

- `sharp`, `sharp_east`: at and above `shortest j` the 2j+1 bits and the patch determine each other for all rows with the black prefix. Below it two such rows read the same bits and differ already on the sites from 0 to j.
- `forces_iff`: the same threshold when each target need only have some word that forces it. Neither uniqueness of the word nor injectivity is assumed.
- `worst_target`: one target at each radius defeats every shorter prefix, even when its word may change with K.
- `uniform`: one word per target works at every sufficient K. `code_edge` needs only the moving boundary (`Rule30ForcingWords.Edge`), with no black run before it.
- `paired_radii`, `cost_iff`: radii 2m−1 and 2m share the minimum. `cost 1 = 8` and `cost m = max (cost (m−1)) (H m − 2(m−1))` for m ≥ 2, where `H m` is the least black drive time fixing m white-black pairs east of the center in every history.
- `H_le_iff`, `wallCheck_iff`: `H` is computed by a finite search of the first 2m+n eastern cells for n up to 9m.
- `builds_iff`, `budget_iff`: a `Rule30PulseRelay.Builds` bound is the same as an upper bound on `H`. A nondecreasing budget b bounds every cost exactly when 8 ≤ b 1 and k ↦ b k + 2(k−1), with 9k for k ≤ 1, is a `Builds` bound. With `Rule30WallPotential.Refined.builds` this gives a prefix of at most ⌊(82m+87)/13⌋.

### How

At tick K+t the first free bit can have reached site t but not site t+1. The proof works with the two cells b and c at sites t+1 and t+2. At offset 0 the patch needs only b OR c. At odd offsets it needs b black, and at positive even offsets the pair 01.
- **Necessity** (`back`, `necessary`).
  - Compare any eastern half with the stationary `Rule30WhitePulse.stripe 1` under every common suffix.
  - Flip one free bit at a time. Its fastest ray changes the nearer input of the next gate and leaves the farther one alone.
  - This backs up the moving boundary one tick at a time.
- **Sufficiency** (`sufficient`, `Rule30ForcingWords.agree_iff_rows`). With the boundary fixed, each new bit enters the eastern triangle by XOR, and the western cells follow by left permutivity.
- **Timing.**
  - The eight-tick shield `Rule30WesternReferences.Stripe.shield` gives the first OR and the next b.
  - Seven ticks fail by `Rule30PulseRelay.exact_first_relay`.
  - Later pairs give the deadlines `Wall (r+1) (K+2r)`.

### Change to `Rule30ForcingWords`

There is one copy of the triangle. `Edge`, the boundary values it needs, now lives in `Rule30ForcingWords`, and `edge_of_black` derives it from 7m+2 black ticks for j ≤ 2m. `east`, `west`, `cell_iff` and `agree_iff_rows` are stated for `Edge` in place of the two black runs. `force`, `agree_iff` and the other results keep their statements. Only this module imports `Rule30ForcingWords`.

### Relation to the catalogue

- `Rule30ForcingWords.force` gives 7⌈j/2⌉+2 black ticks. Here the necessity direction is proved for every radius, including one-way forcing and a single obstructing target.
- `Rule30PulseRelay.nineBuilds`, `Rule30WallPotential.Refined.builds` and `Rule30WallPotential.sharpSeven` bound or fix the simultaneous wall time. `builds_iff` turns any such bound into a bound on the prefix. `H` itself, the least time, is new.
- `Rule30Realization` realizes every suffix. `Rule30LightCone` and `Rule30ZeroBoundaryBarriers` supply the cone and restart lemmas.

### Checks

On `2957f30` with core Lean 4.35.0 the module builds with warnings as errors. The whole catalogue builds with it (`lake build Ruliology`, 928 jobs). Compiled alone it takes about 0.8 s and 0.47 GB on an M5 laptop. The stock partial check passes on 15 headlines (245 constants), and on 12 for `Rule30ForcingWords` (111 constants), with no new axioms. The headlines use `propext`, `Quot.sound` and `Classical.choice`. For both modules a planted absent headline fails and the standalone `leanchecker` passes. A dependency check from the row's theorems and `budget_iff` finds only generated names outside them. The catalogue count in `Rule30PrizeKit.lean` is left for the merge batch, and the row ends the table *Added in the kit*.

[Rule 30 Prize entry R30-20261221-162bde](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-162bde). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
