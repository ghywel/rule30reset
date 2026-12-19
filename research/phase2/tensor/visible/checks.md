# What was verified

[Results](README.md) · R284–R286 · 19 December 2026

## Exact proof replay

Run [verify.sh](verify.sh) from this directory. It uses Lean 4.35.0, the dependencies
of kit main 95a302d and the original #765 commit
fc680a661c7507ccaac806bb9787c053026c90d5 from a built checkout. The test here used
the dependencies in the checkout at 056463a. The script reconstructs and hashes the
original S49 source, compiles it and the reused R274/R278 dependencies in a fresh
output directory. It never edits the kit. The extension has not been ported to the
reduced API of the pending kit revision.

```sh
out=$(mktemp -d)
bash verify.sh /path/to/built-kit "$out/proofs"
```

All three modules passed compilation with warnings as errors, standalone leanchecker
and the kit's Check.lean in partial mode with no new axioms. Replay totals include
supporting declarations.

| Module | Named checks | Constants | Scope |
|---|---:|---:|---|
| [Branches.lean](Branches.lean) | 8 | 83 | Only kit main needed. Fixed literal pair, location and deadline, visible outcomes and exact centre-only criterion |
| [Gaps.lean](Gaps.lean) | 7 | 39 | Dependence on a resolved context, escape from a repeated stretch, two no-clock criteria, upper bound on gaps |
| [Square.lean](Square.lean) | 2 | 8 | Four concrete dates with the same previous four ticks and opposite outcomes, by kernel reduction with R278's packed rows |

The core input from the kit is
[Rule30MaskedJen.window_jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean).
The centre-only equivalence is the right-special criterion in
[Rule30MorseHedlund](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30MorseHedlund.lean).
For the gap estimate the proof invokes
[sevenCap](../s49/release/revision/FourLog.lean), which uses
[Rule30SevenCellChannel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean).
The implication from a settled patch is S49's `Determined.eastFixed`.
Compare [past work on physical switches](../network/README.md).

## Computation and hand proofs

```sh
set -eo pipefail
for name in controls resolved sample feedback
do
    python3 -B "$name.py" | diff -u "$name.txt" -
done
```

Use Python 3 with assertions enabled. All four runs passed. The decimal
approximations in feedback.txt are for display. The certificate uses integers.

* [controls.py](controls.py) checks forward orbits reconstructed from a centre trace
  and empty initial east. [Proofs](controls.md) of the two infinite constructions,
  the free-west probability statement and its threshold are by hand. The threshold
  is for one particular way of certifying an arrival.
* [resolved.py](resolved.py) enumerates finite eastern launch possibilities through
  memory 15. Direct scalar enumeration checks the small memories. It also checks
  the two bounded-run loops, scans 131,072 seed dates and gives [counts](resolved.txt).
* [sample.py](sample.py) independently computes the centre and both neighbours,
  compares with the ternary encoding, exhaustively verifies the actual 42-tick
  example by its eastern prefixes and checks the two surrounding compulsory dates.
  It checks three returns and searches for all four local outcomes over one shared
  past through tick 65,535. [Results](sample.txt).
* [feedback.py](feedback.py) checks the adaptive eastern strip estimate with
  integer weights and small controls. Its relevance to prediction errors is
  explained in [feedback.md](feedback.md). The arguments about word counts and
  entropy in [multiplicity.md](multiplicity.md) are by hand.

No asymptotic claim about the actual seed is inferred from a finite scan.
