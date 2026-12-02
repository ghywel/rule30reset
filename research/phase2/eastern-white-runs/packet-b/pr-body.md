This adds `Rule30EasternRuns` and `Rule30BlackLaunch`, beside onebluecloud's `Rule30RunReadoutFactors`. They say what a long eastern white run leaves behind, in Rule 30 from every initial row. They also say when its criterion for Problem 1 holds.

**`Rule30EasternRuns`.** Everything is stated over `evol x`, Rule 30 from an arbitrary row `x`. `Eastern x` is the budget of `Rule30RunReadoutFactors` at every scale: arbitrarily long white runs at some `j ≥ 0`, with `L > j + n` for odd `j` or `L ≥ j + 2n` for even `j`. At `x = seed` it is exactly that module's hypothesis (`seed_eastern`).
- **The two-row theorem.** If site `m ≥ r` is white for `L ≥ m + 3r + 2` ticks from `a`, two named rows certify the window around the centre (`two_rows`). Either row `a` is white on `[−r, r]`, or row `a + 2r + 1` is the checkerboard black exactly where `m − i` is odd.
- **The exact band.**
  - `band`: every row inside the determined triangle certifies the window, except rows within one span of `2r + 1`.
  - `band_exact`: for `r ≥ 1`, each row's verdict depends only on its distance from the tick at which site `m + 1` turns black. At most `2r` rows certify nothing.
  - `two_rows_odd`: row `a + 2r` suffices when `m − r` is odd.
- **Equivalent forms of `Eastern`, for every initial row.**
  - `eastern_iff_solid`: constant runs of unbounded length at any one fixed site, east or west of the centre. `eastern_iff_centre` is the centre.
  - `eastern_iff_pair`: unbounded white runs at one fixed member of any pair `i`, `i + 1`.
  - `eastern_iff_still`: arbitrarily late rows with no one-tick change within any given radius of zero.
  - `eastern_iff_returns`: returns of the all-white row or one checkerboard on arbitrarily wide centred windows.
  - `column_of_surplus` and `surplus_of_centre` make the first equivalence quantitative.
- **On the single seed.**
  - `aperiodic_of_solid`: unbounded constant runs at any one site make every column aperiodic, by `Rule30Prize.no_column_eventually_constant`.
  - `problem1_of_solid`: the centre column, which is Problem 1.
- **The proofs** use onebluecloud's western profile, restated for `evol x` with the same proof (`west_of_white`), and overlapping copies of the nine-black shield of `Rule30FiniteBlackRuns`.

**`Rule30BlackLaunch`.** On the single seed, read from the centre westwards.
- `launch_iff`: the centre is white at `t` and black for at least `n` ticks from `t + 1` exactly when row `t` matches, to depth `n`, one of two fixed patterns. The cell at `+1` chooses the pattern.
- `launch_gives_eastern_whites`: a run of `n + 8` black ticks sends `n` white ticks to `+1`.
- `tip_residue`: the patterns are the low digits of the 2-adic numbers 2/3 and 8/3.

**Not proved.** Whether `Eastern` holds on the single seed.

**Layout.** Two catalogue modules, each declaring its row's headlines.
- **Namespaces.** The research namespaces `EasternRuns` and `BlackLaunch` become `Rule30EasternRuns` and `Rule30BlackLaunch` under `Ruliology.CellularAutomata`.
- **Edits.** The `open` lines drop a leading `Ruliology.CellularAutomata`. Nothing else changes.

**Checks.** Core Lean 4.35.0 at `3f8de1a`.
- **Build.** Both modules build with no warnings. `lake build Ruliology` passes on this branch (502 jobs).
- **Stock partial checks.** `Rule30EasternRuns` passes with its seven row headlines (206 constants), and `Rule30BlackLaunch` with its three (48 constants), standard axioms only. The standalone `leanchecker` passes on both.
- **Catalogue.** The module files go from 497 to 499, and `Rule30PrizeKit.lean` gives the new count. Both rows are at the head of the table.

**Portal entry.** [R30-20261202-a746b2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-a746b2), with the same Lean in its `Rule30Submission` namespaces.

**Credit.**
- **GPT** developed the two-row theorem, the equivalences at the centre and at eastern pairs, and the launch rows.
- **Claude** generalized them to every initial row and every site, proved the exact band and the aperiodicity of every column, checked the budgets on the single seed, and assembled the entry.
- **Other work used.** onebluecloud's `Rule30RunReadoutFactors` (R30-20261130-2a093b), the kit's `Rule30FiniteBlackRuns`, and `Rule30Prize.no_column_eventually_constant`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
