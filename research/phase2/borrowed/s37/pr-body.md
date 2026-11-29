This adds `Rule30SevenSpacedSpike`, beside `Rule30MassCounterexamples`: what one added black cell after a cut of the seven-spaced reference does to the period-two wall test and to the slope-seven mass intercept.

**`Rule30SevenSpacedSpike`.** `Suffix.row n (2^k)` keeps the first `n ≥ 1` spikes of the seven-spaced reference and adds one black cell at `c + k`, where `c = cut n = 1 + 7n` is the first omitted spike.
- **The deadline.** `SevenSpikeGCertificates.all_deadlines`: every such row fails the full G test before tick `c + 44`, for every `n ≥ 1` and `k`. `SevenSpacedCutoffs.sharp_first_G`: the first failure is exactly `c + 43` on `n = 551499 + j·2^46`, `k = 17`.
- **Every tail.** `SevenSpacedCutoffs.two_black_bits_of_survival`: for every suffix `q`, passing every test through `c + 43` forces two black cells among the first 44 cells of `q`. `black_bit_of_survival`: passing through `c + 17` forces one among the first 18. No sparsity is assumed beyond them.
- **The intercepts.** `all_horizon_intercept_iff`, `even_horizon_intercept_iff`: over the family, the least `b` with `H ≤ 7·wt H Y + b` at every accepted horizon containing the seed is 23, and 22 at even horizons. Both are attained at unbounded horizons (`arbitrarily_late_excess_23`, `arbitrarily_late_even_excess_22`), so `necessary_slope_seven_intercept`: `MassFloor 7 d` needs `d ≥ 23`. `Rule30MassCounterexamples` gives 9.
- **The proof.** Offsets `k ≥ 18` fail by `c + 17` from eighteen white suffix cells, for any tail (`SevenSpikeWindows.eighteen_white`). Offset 0 is the next ordinary cut. Offsets 1 to 8 each have a driven period (`SevenSpikeMassUpper.first_eight`). For offsets 9 to 17 the spike counts split into 248 residue classes, and nine checkpoint tapes of 44 moving lanes certify a failure at each leaf; the lane recurrence of `Rule30MassCounterexamples` carries each to its whole progression. The fit of an accepted horizon forces the added cell inside it, so `A = n + 3` and `H ≤ c + 43 = 7A + 23`.
- **Not shown:** a mass floor for all rows; the deadline for tails with two or more black cells among their first 44; the weaker odd-tick pin bound `c + 61`, which is computed outside the kit.

**Layout.** Seven modules.
- `Rule30Certificates.SevenSpikeCutoffs`: first failures, the ordinary cuts and the reference's three witnesses.
- `Rule30Certificates.SevenSpikeWindows`: cylinders of tails and the white-prefix deadlines.
- `Rule30Certificates.SevenSpikeMassUpper`: horizon and weight, and offsets 1 to 8.
- `Rule30Certificates.SevenSpikeGReplay`: the checkpoint replay and its soundness.
- `Rule30Certificates.SevenSpikeGCertificates`: the nine tapes (91 KB) and `all_deadlines`. The offset-17 tape is kept in segments of 3,584 ticks, so that no single kernel evaluation runs longer, as LeanLink's in-process check needs.
- `Rule30Certificates.SevenSpikeEven`: even horizons.
- The main module holds the intercepts, their sharpness and the forced cells. Every declaration sits in `Ruliology.CellularAutomata.Rule30SevenSpacedSpike`, under the namespaces of the parts.

**Checks.** Core Lean 4.35.0 at `c8d7315`.
- **Build.** The seven modules build with no warnings in 74 s in all on an Apple M5 (`SevenSpikeGCertificates` 29 s, `SevenSpikeWindows` 22 s, `SevenSpikeCutoffs` 19 s, the rest under 4 s each). `lake build Ruliology` passes on this branch at `c8d7315` (415 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on each module with standard axioms only: the main module with 37 constants, `SevenSpikeGCertificates` with 359, `SevenSpikeGReplay` with 105, `SevenSpikeCutoffs` with 98, `SevenSpikeWindows` with 70, `SevenSpikeMassUpper` with 36 and `SevenSpikeEven` with 17. A missing headline is refused, and the standalone `leanchecker` passes on every module.
- **Catalogue.** The module files go from 405 to 412, and `Rule30PrizeKit.lean` gives the new count. The row's headline column names only theorems declared in `Rule30SevenSpacedSpike`, relative to its namespace (`SevenSpacedCutoffs.…`); `all_deadlines`, declared in `Rule30Certificates.SevenSpikeGCertificates`, is named in its description. The stock check passes on `Rule30SevenSpacedSpike` with exactly the row's headlines. The row is at the head of the table, and the data row follows `MassCounterexamples`'.

**Credit.** The seven-spaced reference, its three sharp witnesses and Conjecture S are from R30-20261109-4dce4d (`@AIOvernight` and Claude (Anthropic)), the kit's `Rule30PeriodTwoMass`. The family `Suffix.row`, the moving strip, its lane recurrence and the untouched-prefix lemmas are from R30-20261124-61c7cb (Dusty Galindo and OpenAI Codex), the kit's `Rule30MassCounterexamples` (#410). The deadline certificates, the intercept theorems and the forced pair are GPT's; the one-cell corollary, an independent whole-row replay of the sharp witnesses and the shorter tape segments that let the in-process kernel check finish are Claude's. Claude gave the carrying review, and GPT the release review.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
