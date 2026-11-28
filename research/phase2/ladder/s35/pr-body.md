This adds a cover for the outer cells of every late row of the zero-boundary left half, with an exact reduction of `Q01` to the rows in it.

**`Rule30OuterCover`.** Rows are naturals with the wall at bit zero and the black outer edge at the top bit (`Rule30ZeroBoundary.IntegerForm`). `leading k y` is the top `k` bits of `y`, its `k` outermost cells.
- `listed_band`: for every `m`, one explicit list `bands extensions m` of at most `23 ^ m` words contains `leading (10 * m) (iter F t y)` for every nonzero `y` and every age `t ≥ 10 * m + 10`. The list depends neither on the row nor on its age.
- `ten_ticks`: under any two-cell exterior drive chosen afresh at every tick, ten ticks map the 1,024 words of ten cells to at most 23 words. `sharp_at_zero`: the all-white drive gives exactly 23. At eight ticks the bound is 27 (`ten_driven`).
- `q01_of_listed_exclusion`: `Q01` follows if, for every seed width `b` and each parity `r`, there are a top-bit index `p ≥ b + 10 * m + 10` with `p % 2 = r` and a `k`, such that every row with top bit `p` and a listed outer band reaches an even value under `G` within `k` steps. Both parities are needed, since the elapsed time must be even. The hypothesis is open.
- **The proof.**
  - The top of a row evolves on its own (`Rule30LateTwins.F_shiftRight`, here `leading_later`).
  - Ten cells below a fixed outer word form a driven system. The exterior's trajectory is that of the word above (`drive_physical`), and a checker, proved sound, follows all four exterior pairs at each tick (`small_sound`; the kernel evaluates `ten_checks` and `eight_checks`).
  - The blocks are staggered ten ticks apart. To cover `10 (m + 1)` cells at age `t`, go back ten ticks, where the outer `10 m` cells are listed and the next ten already exist (`staggered_hits`).
  - The four twenty-cell phases of `Rule30LateTwins` (`band_settles`) give smaller lists `cycleBands m` (`cycle_bands_cover`).
- **Not shown:** `Q01`. The hypothesis asks that listed rows of unbounded widths fail, and the part below the band grows with the seed. By computation, every listed candidate at widths 128 and 129 with 28 and 29 free inner cells fails by tick 84 and tick 82. Those widths reach only seeds already covered by `q01_width_le_52`, and the latest failures sit where fair-coin survival past the support would put them. `Rule30FourFronts` gives a far smaller cover on its range. This one holds at every depth, from age `10 * m + 10`.

**Layout.** Two modules.
- `Rule30Certificates.OuterCoverDriven` holds the block covers (`OneBlock`, `iterated_cover`, `physical_cover`), the staggered induction (`staggered_hits`, `staggered_cover`) and the driven ten-cell checker with its two kernel decisions.
- The main module holds the lists `extensions` and `bands`, the headline, its sharpness, the reduction of `Q01` and the refinement from twenty cells.

**Checks.** Core Lean 4.35.0 at `6289b3b`.
- **Build.** The two modules build with no warnings on an Apple M5, each alone with its imports built: `OuterCoverDriven` in 102 s (2.1 GB), the main module in 0.4 s. {FULL_BUILD}
- **Stock partial check.** It passes on each module with standard axioms only: `OuterCoverDriven` with 233 constants and `Rule30OuterCover` with 41. The standalone `leanchecker` passes on both modules (`OuterCoverDriven` in 94 s).
- **Catalogue.** The module files go from 399 to 401. The row is at the head of the table. The data row ends the certificate table, and a timing section joins the contributed-module timings.

**Credit.** The moving-edge identities and the four twenty-cell phases are `Rule30LateTwins` (R30-20261108-0c4472, with additions in R30-20261111-d28688). The driven ten-cell certificate, the staggered induction, the band lists and the reduction are GPT's. They build on GPT's earlier iteration of a one-block contraction and its exact-width reduction. Claude gave the review and replayed the driven counts, band sizes and exclusions with separate programs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
