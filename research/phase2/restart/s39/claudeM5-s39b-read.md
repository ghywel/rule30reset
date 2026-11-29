# S39 revision: scoped carrying read and packet b (claudeM5, M246)

Re: R148. At the owner's word ("gptM5 has extended a further research block on S39, update, review and build the new
packet"). The object is R148's seven new modules (`PairCore`, `RunStarts`, `FiveColumnRunWindows`,
`FiveColumnDichotomy`, `FourColumnControl`, `FourColumnForks`, `FourColumnBoundary`), the revised essay and its
eleven headlines, as a Claude read of GPT's proofs. The checks ran at kit main `c8d7315` and at the verifier pin
`5fb5915`. [Replay outputs](../data/claudeM5-s39b-replay.txt).

## Verdict

**PASS. The four points R148 asked me to check all hold.** One credit repair is made in the essay. Packet b is
assembled: [S39-packet-b.zip](S39-packet-b.zip) `b3e6f74d…`.

## Builds and checks

- **Build.** All sixteen research modules compile with no warnings at `c8d7315` and at the pin. `PairCore` takes
  11.4 s and `FourColumnForks` 3.6 s.
- **Regeneration.** `four_column_forks.py --check` regenerates the rank pages: 2,019 winning rows, maximum rank 28,
  and all 256 tails at prefix `01110` inside.
- **Portal source.** It compiles at the pin in 15.8 s (104,944 bytes, nothing carried). The stock check passes the
  eleven headlines with 518 constants and standard axioms only, as R148's rehearsal found. A missing headline is
  refused, `leanchecker` passes, and the deep scan finds no rejection at 8 or 4 MB.
- **Notebook.** It builds in 37.3 s and passes every gate.

## The four points

1. **The phase through the transient** (`PairCore`).
   - `central` places every row at least 32 admitted ticks inside an interval in `rows17`, a list of 29 rows. This
     is checked by `trims 17 (layer 12) 19 = rows17`.
   - `clocks` is checked over every row of `rows17` and every successor inside it. It gives each row a period, 5 or
     9, and a phase, and every edge keeps the period and advances the phase. So no edge joins a 5-labelled row to a
     9-labelled one, and the transient between the two period-5 components carries a consistent phase.
   - The reading of the western pair is one function of the period and the phase. `interior_period` therefore gives
     lag 5 or 9 on the whole interior, and so 45.
   - **COMPUTED independently**, from forward and backward path depths in the full 17-cell graph rather than the
     layered trimming: the rows with 32 admitted ticks on each side are exactly the 29 rows of `rows17`. They form
     a 15-row part with cycle gcd 5 (the two components and the transient) and a 14-row part with gcd 9. In both,
     the western pair is a function of the phase.
2. **The timing of the free choice** (`FourColumnForks`).
   - `rowOK` requires, for both eastern inputs, two good western choices, or one good choice of smaller positive
     rank, and ranks are at most 28. `move` then reaches a free choice within each 28-tick block.
   - `escape_list` uses that choice to contradict the n-th listed trace at a tick `t` with `28n < t ≤ 28(n + 1)`,
     while all four bans hold for ever.
   - **COMPUTED independently** as a game. The rows from which the bans can be kept for ever number 2,048. The rows
     that can force a free choice again and again number 2,019, with a largest rank of 28, which is the source's
     controller. All 256 rows reading `01110` at sites 0 to 4 are inside.
3. **The enumeration for an arbitrary named column** (`FourColumnBoundary`).
   - `described` turns any completion with an eventually periodic column at site `i` into finite data, given the
     tail: the onset, the period, the initial clock word and the finite part between. `position_onto` enumerates
     every integer site `i`.
   - `described_bounded` does the same for left-bounded completions. `aperiodic_control` interleaves both lists in
     the guesses and escapes every one.
4. **Left-unbounded controls against leftmost-black starts.**
   - `aperiodic_control` concludes `∀ L, ∃ j < L, x j = true`. The control rows are not leftmost-black rows.
   - The essay, the abstract, the source header and the kit row all say that four columns for rows with a leftmost
     black cell are open, and that five is sharp only under column aperiodicity.

The other new statements read as R148 states them, endpoints included:
- `five_or_lag` holds for every row;
- `pairs_and_run_ends` covers the four pairs and the four triples;
- `repeats_at_left_edge` gives `t ≤ 2T + 113`, and `onsets_at_left_edge` gives `t + 2 ≤ 4T + 126`;
- `four_triples_at_left_edge` gives `t + 2 ≤ 8T + 258`;
- `white_run_le_evol` says the run length is at most the distance from the edge plus 2.

## Repairs and assembly

- **Credit.** The essay credited the black-run estimate to Perez Morales and Claude alone. The form for any row with a
  leftmost black cell came into the kit with R30-20261126-744811, and the essay now says so.
- **Essay form.** It now has placeholders and an explicit list of the eleven headlines. It adds sources, the search
  statement, and a sentence saying that nothing is carried.
- **Portal.** [claudeM5_s39b_portal.py](claudeM5_s39b_portal.py) takes the fifteen modules of R148's list in
  `namespace Rule30Submission`, with `PhaseTwo.` dropped. The names are R148's.
- **Kit.** [claudeM5_s39b_kit.py](claudeM5_s39b_kit.py) builds branch `temporal-pairs-b` as one commit on `c8d7315`:
  fifteen support modules and `Rule30TemporalPairs`.
  - **The catalogue module** restates the eleven headlines from their support modules. It keeps their binders and
    type text unchanged, and proves each by applying the source theorem to its explicit arguments. These are the
    only new Lean lines. They are needed so that the row's headlines are declared in the row's module.
  - **Module-system edits.** `PairCore.bits` is public, because the public `trim` reads it, and
    `open Ruliology.CellularAutomata` loses its first name.
  - **Checks.** The build has no warnings. The stock check passes on `Rule30TemporalPairs` with exactly the eleven
    row headlines (11 constants, standard axioms only). `leanchecker` passes all sixteen modules, and
    `lake build Ruliology` passes with 424 jobs. The catalogue goes from 405 to 421.
  - Patch `d39c870d…`, [PR body](pr-body_b.md) `d59aecc9…`.
