Suppose the Rule 30 centre repeats 0111 from a white tick T. Read site 1 on the white ticks, b(k) at T+4k, and compare it with b(k+28), 112 ticks later. How often must the eastern neighbour change?

`Rule30Quiet` gives a deadline for the single seed with no further hypothesis. Given explicit finite eastern tests as hypotheses, it also classifies long quiet stretches and counts the changes between them.

### Results

* Twenty-nine calendars are relevant: all white and the 28 phases of the five-hit word 1001001000000000101000000000. `identify` and `distances` show that fourteen readings determine the calendar and thirteen do not. Distinct phases differ in at least six places, and white differs from each phase in five.
* `off14`: a slip at k ≥ 13 forces fourteen consecutive window starts matching no calendar, among k−13 to k+14. This holds for every bit sequence. `physical_splice` attains it on a finite driven east, using `Rule30GateTrapBranching.rightStep`.
* `one`: for the single seed under the 0111 tail, every u ≥ max(T, 176856) has a slip with first tick in [u, 2u−87724]. It applies `Rule30EdgeLocation.white_witness` at lag 112 with the 16-tick clock from `Rule30SeedLeftSide` and `Rule30FourFronts`. `off_deadline` then places fourteen consecutive failed starts in [a, 2a−87564] for every a ≥ max(T, 176804).
* `QuietTest`, `Tests` and `Ends` state the finite eastern tests as hypotheses. They are computed outside Lean, on Condrey's 20-cell component A. Given them, 100 quiet comparisons force one calendar on 128 samples (`classify`), and a failed start predicts a slip within 100 comparisons (`off_forces_slip`).
* `groupCost`: a nonempty group of slips between two such quiet stretches costs at least four, an odd number at least five when the type changes, and an even number at least six between five-hit phases. `equality` shows that four forces a single 1001 between white stretches, with slips at i, i+3, i+28 and i+31.
* `local_four` and `four`: with the tests from sample 31, every slip at k ≥ 331 has four within 300 samples, and four slips have first ticks in [a, 2a−84124] for every a ≥ max(T+124, 175656).

### Relation to the catalogue

`Rule30LagDiscrepancy.singleton_window` finds a lag disagreement at site 1 before 2u+p for any lag p. `one` uses the settled diagonals to end the window at 2u−87724 for p = 112. `Rule30QuantitativeMaskedJen.defect_window` gives doubling windows under an aligned mask. In `Rule30PeriodFourLockTower`, entry into the ether lock fixes site 1 on every later white tick. The results here describe what must surround each disagreement.

Whether the single seed can sustain the 0111 tail remains open, and so does whether four slips are attained with both full quiet flanks.

### Checks

On kit `89a5cce`, Lean 4.35.0 builds the module with warnings as errors. The full catalogue builds with it (936 jobs, cached dependencies). The partial checker passes 12/12 on 362 constants with no new axioms. The missing-name control fails and `leanchecker` passes. Only generated recursors and equations fall outside the dependencies of the twelve claims. The compatible portal version passes the same twelve claims on 602 constants at `5fb5915`. The catalogue count is left for the merge batch.

[Rule 30 Prize entry {PORTAL_ID}](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/{PORTAL_ID}). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
