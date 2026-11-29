This adds named sites to `Rule30FallParities`: under an eventual period two of the centre, the falling parities of the columns west of it. It uses `Rule30Certificates.FallParityLag`, which reached main with #463.

**`Rule30WesternPeriodTwo`.** A column *falls* at tick `t` when it is black at `t` and white at `t + 1` (`Rule30FallResidues.Fall`). `Mixed i` says that column `i` falls after every cutoff on even ticks and on odd ticks. Suppose the centre column eventually has period two.
- `forced_western_calendar`: there is a parity `a` such that the centre and the columns −1, …, −8 fall arbitrarily late on parity `a`, and from some tick on on no other parity. Column −2 is the exception: it does the same with the other parity.
- `no_period_two_of_calendar`: two of these nine columns falling arbitrarily late on parities outside that pattern exclude period two. Examples are −1 and −2 on one common parity, or one column on both parities.
- `western_localization_of_period_two`: either column −17 is mixed or every column from −16 to −9 is. `no_period_two_of_western_omissions` is the resulting test at two named sites.
- **The proof.**
  - The kit's normal form (`Rule30PeriodTwo.normalize`) gives a black-first clock. On it, column −1 reads a golden word `s` on the white-centre ticks (`golden`).
  - `cell_left` reconstructs every western column from `s` (`Rule30WesternTrace.reconstruct`).
  - **Near sites.** Five symbols decide the falling phase at depths 1 to 8 (`no_western_fall`). Depths 1 to 4 already follow from the skeleton's `m1_even` to `m4_odd`.
  - **Every column keeps falling.** No column of the seed is eventually constant (`Rule30FiniteConfigs.no_column_eventually_constant`), so the falls continue.
  - **Far sites.** Two omitted parities, at depth 17 and at one depth from 9 to 16, are first moved to a common black-first origin. That leaves a graph of nine-symbol golden words. On it, 32 rank certificates (`checkGolden`, with the records of `Rule30FallParities.pairAny_of_records`) make `s` eventually periodic. Then column −1 and the centre are both eventually periodic, which Jen's theorem forbids.
- **Not shown.**
  - Whether any named column is mixed on the seed.
  - Anything beyond depth 8 at a single site. There both phases are locally possible.
  - Period two itself.

**Layout.** Four modules, all in the namespace `Rule30WesternPeriodTwo`.
- `Rule30WesternTrace`: the reconstruction and the near sites, on `Rule30PeriodTwo` and `Rule30FallResidues`.
- `Rule30Certificates.WesternGoldenRank`: the golden graph and its checker, on `Rule30Certificates.FallParityLag`.
- `Rule30Certificates.WesternGoldenData`: the 32 certificates.
- `Rule30WesternPeriodTwo`: the calendar, the two-site test and the far sites.

**Checks.** Core Lean 4.35.0 at `c8d7315`.
- **Build.** The four modules build with no warnings in 9.0 s in all on an Apple M5 (`WesternGoldenData` 5.0 s, `WesternGoldenRank` 3.1 s). `lake build Ruliology` passes on this branch at `c8d7315` (412 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on each module with standard axioms only:
  - `Rule30WesternPeriodTwo`, 46 constants;
  - `Rule30WesternTrace`, 43;
  - `WesternGoldenRank`, 79;
  - `WesternGoldenData`, 100.

  The standalone `leanchecker` passes on all four.
- **Catalogue.** The module files go from 405 to 409, and `Rule30PrizeKit.lean` gives the new count. The row's headline column names only theorems declared in `Rule30WesternPeriodTwo`; `no_western_fall`, declared in `Rule30WesternTrace`, is named in its description. The stock check passes on `Rule30WesternPeriodTwo` with exactly the row's headlines. The row is at the head of the table, and the data row follows `FallParityLag`'s.

**Credit.**
- The named-site theorems, the reconstruction and the golden certificates are GPT's. The forced calendar and the two-site test are Claude's. Claude gave the carrying review, and GPT the release review.
- The normal form and the golden readings are the kit's `Rule30PeriodTwo`. The contradiction is Jen's.
- Lowry's `Rule30SpacingRenormalization`, `Rule30EventReturns` and `Rule30WestSixReading` reconstruct western columns under other hypotheses.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
