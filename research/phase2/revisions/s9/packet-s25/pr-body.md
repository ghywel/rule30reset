This adds `Rule30CornerSpacing`, beside the merged `Rule30NineTenthsRing`. It extends that module's bounded-deficit rigidity at the corner `(9/10, 2/5)` to pairs of sites and to sublinear deficits.

**`Rule30CornerSpacing`.** `deficit u j n = 6n + 3A(n) − 8C(n)` counts the distance from the corner at site `j`. It is at least −6 on every history.
- `two_bond_margin`: if `31 ∤ d`, then `⌊n / (d + 17)⌋ ≤ deficit u j n + deficit u (j − d) n + 12` on every history, the single seed included.
- `incompatible_loss`: the finite form. If `31 ∤ d`, one of the two bonds has a positive loss in every `d + 17` ticks.
- `compatible_glide`: 31 is sharp, since the film of `Rule30NineTenthsRing` glides by 31 columns in two ticks.
- `finite_film`: a zero-loss interval forces one phase of the film on the western triangle four ticks inside each end.
- `mismatch_budget` and `frequency_transport`: the deficit at `j` bounds the windows that miss the film, and the error of every two-cell observable at every depth west of `j`. A sublinear deficit would fix every western pattern frequency.
- `half_residues`: the film's centre is half black exactly at depths 14, 15, 18, 27 and 30 mod 31.
- **Scope.** On the single seed the measured deficits are near the fair-coin value at every site examined. So the transport describes histories near the corner and decides nothing about the seed.

**Layout.**
- **One catalogue module.** The research source's namespace `Rule30CornerSpacing` becomes `Ruliology.CellularAutomata.Rule30CornerSpacing`.
- **Edits.** One `open` line drops its leading `Ruliology.CellularAutomata`. Three doc comments name kit modules in place of earlier submission numbers.

**Checks.** Core Lean 4.35.0 at `f97a45e`.
- **Build.** The module builds with no warnings. `lake build Ruliology` passes on this branch (457 jobs).
- **Stock partial check.** It passes on `Rule30CornerSpacing` with exactly the row's seven headlines: 144 constants, standard axioms only. A missing headline is refused, and the standalone `leanchecker` passes.
- **Catalogue.** The module files go from 453 to 454, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table.

**Credit.**
- **GPT** developed the finite rigidity, the margin and the transport.
- **Claude** rebuilt the film, the residues and the glide independently, measured the single seed's deficits and assembled the entry.
- **Other work used.**
  - `Rule30SourceDensityRegion`, `Rule30DensityEscape` and `Rule30NineTenthsRing` (R30-20261123-b2be99, R30-20261126-744811).
  - David Condrey's `Rule30SourceObservables`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
