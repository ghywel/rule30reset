This adds `Rule30EasternRuns` and `Rule30BlackLaunch`, beside onebluecloud's `Rule30RunReadoutFactors`. They say what a long eastern white run leaves at the centre of the single seed, and when its criterion for Problem 1 holds.

**`Rule30EasternRuns`.** `Eastern` is the budget of `Rule30RunReadoutFactors` at every scale: arbitrarily long white runs at some `j ≥ 0` with `L > j + n` for odd `j`, or `L ≥ j + 2n` for even `j`.
- `patch_from_distant_white`: if site `m ≥ r` is white for `L ≥ m + 3r + 2` ticks from `a`, two named rows certify the window around the centre. Either row `a` is white on `[−r, r]`, or row `a + 2r + 1` is the checkerboard black exactly where `m − i` is odd.
- **Equivalent forms of `Eastern`.**
  - `eastern_iff_centre`: constant centre runs of unbounded length, of either colour.
  - `eastern_iff_fixed_pair`: unbounded white runs at one fixed member of any prescribed pair `j`, `j + 1`.
  - `eastern_iff_still`: arbitrarily late rows with no one-tick change within any given radius of zero.
  - `eastern_iff_returns`: returns of the all-white row or one checkerboard on arbitrarily wide centred windows.
- **The proofs** use the western profile of `Rule30RunReadoutFactors` and overlapping copies of the nine-black shield of `Rule30FiniteBlackRuns`.

**`Rule30BlackLaunch`.** Read from the centre westwards.
- `launch_iff`: the centre is white at `t` and black for at least `n` ticks from `t + 1` exactly when row `t` matches, to depth `n`, one of two fixed patterns. The cell at `+1` chooses the pattern.
- `launch_gives_eastern_whites`: a run of `n + 8` black ticks sends `n` white ticks to `+1`.
- `tip_residue`: the patterns are the low digits of the 2-adic numbers 2/3 and 8/3.

**Not proved.** Whether `Eastern` holds on the single seed.

**Layout.** Two catalogue modules, each declaring its row's headlines.
- **Namespaces.** The research namespaces `EasternRuns` and `BlackLaunch` become `Rule30EasternRuns` and `Rule30BlackLaunch` under `Ruliology.CellularAutomata`.
- **Edits.** The `open` lines drop a leading `Ruliology.CellularAutomata`. Nothing else changes.

**Checks.** Core Lean 4.35.0 at `3f8de1a`.
- **Build.** Both modules build with no warnings. `lake build Ruliology` passes on this branch (502 jobs).
- **Stock partial checks.** `Rule30EasternRuns` passes with its six row headlines (106 constants), and `Rule30BlackLaunch` with its three (48 constants), standard axioms only. The standalone `leanchecker` passes on both.
- **Catalogue.** The module files go from 497 to 499, and `Rule30PrizeKit.lean` gives the new count. Both rows are at the head of the table.

**Credit.**
- **GPT** developed the two-row theorem, the equivalences and the launch rows.
- **Claude** checked the statements and the two-row alternative on the single seed, and assembled the entry.
- **Other work used.** onebluecloud's `Rule30RunReadoutFactors` (R30-20261130-2a093b), and the kit's `Rule30FiniteBlackRuns`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
