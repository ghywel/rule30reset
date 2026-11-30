This adds `Rule30PhaseCensus`, beside the merged `Rule30TerminalHearing`. It keeps that module's hypothesis and proves a stronger conclusion about the single seed's centre column.

**`Rule30PhaseCensus`.**
- `one_in_seven_every_length`. Assume `Rule30TerminalHearing.PairDensity 1 7`: one disjoint pair per seven age-depth positions in Galindo's terminal census, at arbitrarily large widths. Then every list containing all the centre's temporal words of a length `k > 0` has `v` members with `(4 * 32 ^ 7) ^ k ≤ v ^ 7 * (39 ^ 7) ^ k`. So the centre has at least `2 ^ (c k)` words of every length, with `c = 2/7 − log₂(39/32)`, and its orbit closure would have topological entropy at least `c`.
- **The proof's steps** (`Rule30Certificates.PhaseCensusVocabulary`). It bounds the western vocabulary at width `s` by the number of centre words of length `s + 1` times the five-cell cap `9 (39/32) ^ s` (`horizontal_from_clocks`). It makes no assumption that the centre repeats. The census then gives the bound at one width (`temporal_budget`, `one_in_seven_forces_temporal_growth`), and submultiplicativity carries it to every length.
- **A finite test with western forks alone** (`Rule30Certificates.PhaseCensusForks`). For a proposed onset `T` and period `P`, a list of disjoint forks at width `s` whose two ages are at least `T` and differ by a multiple of `P` satisfies `4 ^ (s * forks) ≤ (T + P * (9 * 39 ^ s / 32 ^ s)) ^ N` (`phase_fork_budget`). Evidence against every onset and period therefore gives Problem 1 (`problem1_of_phase_forks`, `problem1_of_critical_census`).
- **Not proved.** The census hypothesis for the seed. Its largest census at computed widths nears one pair per two positions, but no proof reaches unbounded widths.

**Layout.** One catalogue module and two support modules under `Rule30Certificates/`, all in the namespace `Rule30PhaseCensus`. Each declares the theorems its row or data row names. The research sources are unchanged apart from the module header and three doc comments that name kit modules in place of an earlier submission number.

**Checks.** Core Lean 4.35.0 at `f97a45e`.
- **Build.** The three modules build with no warnings. `lake build Ruliology` passes on this branch (459 jobs).
- **Stock partial check.** It passes on `Rule30PhaseCensus` with the row's headline: 28 constants, standard axioms only. A missing headline is refused, and the standalone `leanchecker` passes on all three modules.
- **Catalogue.** The module files go from 453 to 456, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table, and the data row follows `HorizontalDiversityFive`'s.

**Credit.**
- **GPT** developed the every-length bound and the finite test.
- **Claude** read them, reproduced the constants from the seed census and assembled the entry.
- **Other work used.**
  - D. Galindo's census, product bound and five-cell certificate (`Rule30TerminalCensus`, `Rule30HorizontalDiversityBounds`; R30-20261125-fa5c14, R30-20261125-70fb8c).
  - `Rule30TerminalHearing` (R30-20261126-14e62a).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
