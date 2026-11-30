This adds `Rule30FastBand`, beside the merged `Rule30OuterCover`. It turns that module's one-way reduction of `Q01` into an equivalence whose inner part is one of sixteen fixed suffixes at every seed width.

**`Rule30FastBand`.**
- **The cover.** Eight-tick stages (at most 27 outputs) carry the outer cover toward the wall faster than the row grows, and ten-tick stages (at most 23) keep the rate. A schedule of `k` stages with total duration `D` and last duration `h` covers the outer `10k` cells of every nonzero descendant of age at least `D` and width at least `10k + h` (`fullRows_hit`).
- `q01_iff_sixteen`: for any choice of slow-stage counts, `Q01` holds if and only if, for each width parity `r`, at arbitrarily large `q` every listed band followed by one of the sixteen suffixes `suffixes r` (`sixteen`) reaches an even value under `G` within a common finite time.
- `q01_iff_coherent`: the same with at most 32 complete rows per listed parent band, eight ticks before the check (`thirty_two`).
- `suffix_reach`: an exclusion cannot update the inner bits from the same bits of the parent. A single parent bit six or ten places further in changes the output.
- **Support modules.**
  - `Rule30Certificates.OuterCoverPairs`, with its checks in `OuterCoverPairChecks`: a bound `R` on distinct grandchildren over two ten-tick stages gives a cover of size `R ^ (m / 2) * 23 ^ (m % 2)` at age `10m + 10` (`Rule30OuterCover.PairRevision.paired_cover_of_size`).
  - `Rule30Certificates.OuterCoverTwoStage`: the all-white parent has exactly 151 distinct grandchildren (`Rule30TwoStageWitness.zero_parent_exact`, `zero_parent_lower`).
  - That no parent has more is a finite exhaustive computation outside Lean, agreed by three independent programs. The resulting factor is at most √151 per ten cells, against 23.
- **Not proved.** Mortality of the listed candidates at unbounded widths of both parities, which is what `Q01` now needs.

**Layout.** One catalogue module and three support modules under `Rule30Certificates/`.
- **Namespaces.** The support modules keep their namespaces, `Rule30OuterCover.PairRevision` and `Rule30TwoStageWitness`. The catalogue module imports them so that `import Ruliology` brings them.
- **Edits to the research sources.** The plain files gain the module header, and one doc comment names its companion module instead of a file. Nothing else changes.

**Checks.** Core Lean 4.35.0 at `f97a45e`.
- **Build.** The four modules build with no warnings in about 13 s on an Apple M5. `lake build Ruliology` passes on this branch (460 jobs).
- **Stock partial check.** It passes on `Rule30FastBand` with exactly the row's six headlines: 146 constants, standard axioms only. A missing headline is refused. The standalone `leanchecker` passes on all four modules.
- **Catalogue.** The module files go from 453 to 457, and `Rule30PrizeKit.lean` gives the new count. The row is at the head of the table, and the data row follows `OuterCoverDriven`'s.

**Credit.**
- **GPT** developed the schedules, both equivalences, the paired bridge and the two-stage witness.
- **Claude** independently computed the universal two-stage rank 151 and the multi-stage counts, read the proofs and assembled the entry.
- **Other work used.** `Rule30OuterCover` (R30-20261129-5ab212) and `Rule30LateTwins` (R30-20261108-0c4472, with additions by G.P.J.W. Quint and Gemini in R30-20261111-d28688).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
