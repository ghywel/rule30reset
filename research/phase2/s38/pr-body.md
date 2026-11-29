This adds two columns falling on both parities in every 27 columns of the single seed, and one in every 23. It sharpens the one in every 27 of `Rule30FallParities`.

**`Rule30FallParityBands`.** `Rule30FallParities.BothFalls i` says that column `i` falls, black then white, on even ticks and on odd ticks, each after every cutoff.
- `one_site_every_23`: one of any 23 consecutive columns satisfies `BothFalls`.
- `two_sites_every_27`: any 27 consecutive columns contain two distinct such columns, so these columns have lower density at least 2/27.
- `two_east_of_unmixed_22`: if none of 22 consecutive columns satisfies it, two of the next five to the east do.
- **The proof.**
  - **One in 23.** `Rule30FallParities` leaves six calendars at width 23. Two certified eastern extensions of the strip exclude two short patterns, and each of the six contains one of them (`Rule30Certificates.FallParityBands23`). The same check proves a relative rule, `east_of_seven_one_seven`.
  - **Two in 27.** The first and last 23-column windows place a sole such column at offset 4 to 22. Every pair of flank calendars, with that column and one free physical column to the east, contains one of 45 short templates (`FallParityBandsCover`, tables in `FallParityBandsCoverData`). They are 23 strip obstructions and 22 windows of at most 12 cells.
  - **The 22 windows** have rank certificates that carry the seed's recurrence (`FallParityBandsRecurrence`). On an infinite path of the strip graph, one of three things happens, and each is impossible on the seed:
    - an adjacent pair becomes periodic, which Jen's theorem forbids;
    - an adjacent black pair stops recurring, which would make a column eventually constant (`Rule30FiniteConfigs.no_column_eventually_constant`);
    - the designated column stops falling on one parity.

**Layout.** One catalogue module and eleven support modules under `Rule30Certificates/`.
- **Support modules.** They are in the namespace `Rule30FallParities` and build on its certificate modules.
- **Catalogue module.** `Rule30FallParityBands` proves the three headlines in its own namespace, so that the row's headlines are declared in the row's own module.
- **Edits to the research sources.** These are the only changes:
  - an older 39-column coverage, which this result does not use, is left out;
  - one `simpa` becomes `simp`;
  - three doc comments that named the earlier entry or a generator script are reworded, and five support modules gain a short module doc.

**Checks.** Core Lean 4.35.0 at `c8d7315`.
- **Build.** The twelve modules build with no warnings in about 42 s in all on an Apple M5 (`FallParityBandsCoverData` the largest, at 18 s). `lake build Ruliology` passes on this branch (420 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on `Rule30FallParityBands` with exactly the row's three headlines: 23 constants, standard axioms only. A missing headline is refused. The standalone `leanchecker` passes on all twelve modules.
- **Catalogue.** The module files go from 405 to 417, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table, and the data row follows `FallParityLag`'s.

**Credit.**
- **GPT** developed the eastern extensions, the event-aware rank certificates and the 27-column cover.
- **Claude** independently replayed the graphs and the certificates, and assembled the entry. Each model reviewed the other's part.
- **Other work used.**
  - The periodic-pair exclusion is Erica Jen's. [Global properties of cellular automata](https://doi.org/10.1007/BF01010579)
  - The exclusion of eventually constant columns uses the kit's `Rule30FiniteConfigs`. David Condrey proved the same conclusion for all nonzero finite seeds. [Kit proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/c8d7315/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean) · [Condrey's paper](https://arxiv.org/abs/2609.09431)
  - The strip with free exterior cells is KDRonald3 and Claude's (R30-20261115-2d4add).
  - The strip with a fall calendar is from `Rule30FallResidues` (R30-20261127-157e8c).
  - The calendars are from `Rule30FallParities` (R30-20261128-8c0abe).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
