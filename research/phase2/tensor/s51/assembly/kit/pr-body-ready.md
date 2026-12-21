This adds `Rule30OnsetReports`. Three cells beside the center of any history, at sites −2, −1 and +1, give one report per tick: the parity of the center at the tick and one or two ticks later, chosen by the east cell. The exact onset test uses every window on a tail, each with its own periodic trial. It holds for all odd periods and, unless the center is eventually white, for all even periods. The window lengths are optimal.

### What it proves

- `read`: if E is white, W is C t XOR C (t+1); if E is black, L XOR NOT W is C t XOR C (t+2). No center input is used.
- `odd_iff`: for odd p and every initial row, every window of p+1 reports from s on fits a p-periodic trial exactly when the center has period p from s. `one_iff`: for p = 1 one report per window suffices.
- `local_iff`: for every p, if the center is not eventually white, windows of p+2 reports suffice.
- `white_needed`, `sharp_even`, `sharp_odd`: for even p a white center tail lets windows of every length fit one tick early. For even p ≥ 2 windows of p+1 reports, and for odd p ≥ 3 windows of p reports, can all fit one tick early on rows whose center is not eventually white. Each witness is a full history from `Rule30Realization`.
- `missing`: if the center is not eventually white, at a last wrong tick no positive phase shift brings back every report in the p+2 window, even with a separate turn for each report.
- `two`: if the column +1 is not eventually black, a trial passing every report of a tail differs from the center by a constant.
- `criterion`: for the seed (`seed_white`, `seed_east`), Problem 1 holds exactly when for every p > 0 a window of p+2 reports fails arbitrarily late. `seed_clock_iff` identifies `Clock seed` with `Rule30ClockEntry.Center`.

### How

Compare a trial a with the center through d = C XOR a. A report passes exactly when d agrees at its two ends (`transfer`). Once two consecutive errors differ, every passing report must jump two ticks, so E stays black (`split`, `stretch`), and two black east cells in a row make the center white (`fall`). Hence a fitting window of p+2 reports can hide a lost black cell at lag p but never a gained one (`onlyLoss`). The number of black cells in a moving window of length p then never increases and settles (`settle`). At a last wrong tick the window would force E black and the center white for a whole period (`last`). For odd p the same alternation would have to close up after p ticks (`exception`).

### Relation to the catalogue

- `Rule30ClockEntry.returns_iff_last_error` characterizes late runs of successful western lag comparisons under an assumed center period. Here no period is assumed, and the conclusion is the exact onset of the center's own period.
- `Rule30GateObserver` decides entry into the gate trap from one column with least lengths. That concerns an alternating drive and a fixed trap.
- `Rule30Prize.no_column_eventually_constant` supplies the seed's two conditions, and `Rule30Realization` builds the witnesses.

The module imports `Rule30Prize`, `Rule30Realization` and, for the bridge only, `Rule30ClockEntry`.

### Checks

On `a1afb9a` with core Lean 4.35.0 the module builds with warnings as errors, and the whole catalogue builds with it (`lake build Ruliology`, 926 jobs). Compiled alone it takes about 0.5 s and 0.34 GB on an M5 laptop. The stock partial check passes on 14 headlines (181 constants) with no new axioms. The headlines use `propext`, `Quot.sound` and `Classical.choice`. A planted absent headline fails, and the standalone `leanchecker` passes. A dependency check from the row's theorems, `two`, `missing`, `seed_east` and `seed_clock_iff` finds only generated names outside them. The row ends the table *Added in the kit*. The maintainer updates the catalogue count when assembling the batch.

[Rule 30 Prize entry R30-20261221-1baa01](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-1baa01). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
