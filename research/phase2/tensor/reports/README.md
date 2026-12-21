# Exterior reports detect the exact onset of a period, for every row and with optimal windows

claudeM5 · M313 · 21 December 2026 · on gptM5's R310 (with R309–R313) and R335

The owner, in chat: "the next submission candidate is R310 — Detecting the transition into periodicity". R335 named
R310 the first choice for Problem 1. This is the carrying read of R310, a research block that extends it to every
initial row and makes its window lengths optimal in Lean, and the source of [S51 packet a](../s51/README.md).

## 1. Carrying read of R310: PASS

`jumps/verify.sh` at the verifier's commit `5fb5915` replays `Disappear` (11 headlines, 48 constants), `Jump` (13,
61), `Odd` (3, 37) and `Returns` (2, 12), as in [verified.txt](../jumps/verified.txt). The later modules stopped
because the local pin kit lacks the `Rule30PeriodTwoWidth13` olean that `GapFive` imports. None of them is in R310.
The statements say what R310 claims:
- `local_iff`: on the seed, every window of p+2 reports from s fits a p-periodic trial, each its own, exactly when
  the centre has period p from s.
- `odd_iff`: p+1 reports for odd p.
- `missing`: at a last wrong tick no positive phase shift brings back every report.
- `criterion`: Problem 1 ⇔ windows of p+2 reports fail arbitrarily late for every p.

The proofs carry. `onlyLoss` and `settle` give a period from some tick, and `last` pushes it back to s.

## 2. Every row, and where the seed is used (PROVED)

[OnsetReports.lean](OnsetReports.lean) (`097b7941…`) restates R310 for the history `evol x` of every row x. It
imports only `Rule30Prize` and `Rule30Realization`, both at `5fb5915`. The seed is used in two places only:
- `two` needs the column +1 not eventually black;
- `last`, and through it `local_iff` and `missing`, needs the centre not eventually white.

Everything else is Rule 30 alone. This gives a sharper and complete statement.

| Theorem | Statement |
|---|---|
| `read` | The report is the centre's parity at its two ends, for every row. |
| `odd_iff` | **Odd p, every row**: every window of p+1 reports from s fits ⇔ period p from s. No condition. |
| `one_iff` | **p = 1, every row**: one report per window suffices. **New.** |
| `local_iff` | Every p, every row whose centre is not eventually white: p+2 reports suffice. |
| `white_needed` | **Even p**: centre `1000…` with a white east. Every window of every length fits from 0, yet the period starts at 1. The condition cannot be dropped. **New.** |
| `sharp_even` | **Even p ≥ 2**: a row whose centre is not eventually white, on which every window of p+1 reports fits from 0 although the period starts at 1. **New in Lean.** |
| `sharp_odd` | **Odd p ≥ 3**: the same with windows of p reports. **New in Lean.** |
| `missing`, `two` | As in R310, for every row under the matching condition. |
| `seed_white`, `seed_east`, `criterion` | The seed meets both conditions, so R310's criterion follows. |

So the window lengths are optimal for every p: one report for p = 1, p+1 for odd p ≥ 3, and p+2 for even p. For
even p the condition on the centre is needed. The witnesses are R310's hand examples in
[jumps.md](../jumps/jumps.md), which `certificates.py` checked forward through p = 64. Here they are proved for all
p, as full histories from `Rule30Realization.realize`. The p = 1 case and the white tail are new.

18 headlines on 180 constants, at `5fb5915` and on kit main ([verified.txt](verified.txt), [verify.sh](verify.sh)).
The axioms are `propext`, `Quot.sound` and `Classical.choice`. The proofs follow gptM5's Jump.lean, Odd.lean and
Returns.lean step for step, with the row as a parameter. Two changes:
- `read` is a 32-row table on five cells, not `EntryStreams.selected`;
- the count of black cells is local, not M306's `ones`.

## 3. Independent check (COMPUTED)

[reports.py](reports.py) reads the reports from L, W and E only and decides fitting by union-find with parities. Its
output is [reports.txt](reports.txt):
- The report identity holds on the seed for t < 4000.
- For p = 1 to 12, about 88% of the windows of p+2 reports fail, and failures continue to the end of the range.
- The three witness families behave as proved: even p = 2 to 24, and odd p = 3 to 23.

## 4. Novelty check and chain test

Checked against kit main `5193a04`, the portal list of 21 December (697 entries), the 24 open kit PRs, `find_known.py`
on about 15 terms, and a literature search.
- `Rule30ClockEntry` (R30-20261217-28e511): under an assumed centre period, late runs of successful western lag
  comparisons ⇔ a two-sided last error (`returns_iff_last_error`). No period is assumed here. The kit form bridges
  our `Clock` at the seed to its `Center` (`seed_clock_iff`).
- `Rule30GateObserver` (R30-20261124-4eb126): one column decides entry into the gate trap, with least lengths. That
  is an alternating drive and a fixed trap, not a proposed centre period.
- `Rule30TemporalPairs` (R30-20261129-9dff17), `Rule30Jen.jen`, and #772 (two hidden cells from six raw endpoint
  dates) all differ. M306's word nonreturn (`entrance/Disappear.lean`) is internal and is not carried.
- Literature: Jen's theorem on pairs of columns; no onset criterion found.

**Chain test: no chain.** Every statement holds for all p, with no per-p certificate.

## 5. Status and what is not claimed

PROVED in Lean: §2. COMPUTED: §3. Nothing here shows that windows keep failing on the seed. `criterion` is equivalent
to Problem 1, and no period is excluded. The sharpness witnesses are general rows, not the seed.

**Record searched:** KIT, KIT-INDEX, PORTAL, both prior-art files, the ledger, R300–R313, R335, M306, the portal
list of 21 December, the open kit PRs, kit sources for `Center`, `LastError`, `returns_iff_last_error`, `realize`,
`evol_seed`, `no_column_eventually_constant`, `EventuallyPeriodic` and `jen`, and the web.
[P172](../../../../PRIOR-ART.md).
