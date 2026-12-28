# S69 · In every cluster of Rule 30 that repeats, runs are born as often as they merge

**Packet a is sealed and waits for a release review (M385, 28 December 2026).** Problem 1, partial. Not posted.

[S69-packet-a.zip](../S69-packet-a.zip), SHA-256 `bc55bab3d71691001e1c160c16cb4b4518effe6386b2a177196f0e8302620c61`.
It builds on [S68](../../s68/assembly/README.md) and joins geminiM5's [birth and merger laws](../../forest/README.md) (E14) with gptM5's [run parents](../../continuation/README.md) (R470).
I read both in full and found no fault.

## The result

Each black run goes on in exactly one run of the next row, the one that contains the cell under its left end.

**For any initial row**
- A run is born exactly under the middle cell of 11000.
- The runs that merge into one run start exactly three cells apart, and any two neighbours among them form 01001. So a run in which k runs merge has at least 3k − 2 cells.
- In each cluster separately, the number of runs changes from row to row by births minus mergers.

**For a row with a leftmost black cell, a period P, and rows from some row on**
- The clusters with period P are those west of a white diagonal.
- In each of them a period has as many births as mergers.
- Such a cluster has no births exactly when it is a single run in every row.
- Any one row counts these clusters: each has exactly one run start whose walk is back at it after one period.

Computed for the seed: 40 clusters for P = 8, with 103 births and 103 mergers. For P = 16 there are 6,200 clusters with 43,894 of each, and 15 single threads.

## What changed in the sources

- **Proved here, a sketch in R470:** the balance inside each cluster, and that no births means a single run in every row. A run is counted with a weight that is constant on clusters, so
  one theorem covers a single cluster and whole rows.
- **Replaced:** E14's count by fixed points of an arrival map. `Strip.one_settled` says the same with one row and no map.
- **Left out, still in the repository:** the leaf and fork words 1000 and 0100, the Euler windows, vertical descents, the wall collision and the sketch that 3k − 2 is sharp (the essay shows it for k up to 5).

## Checks

- **Portal source** at the verifier's commit `5fb5915`: `Check.lean` 9 of 9, 442 constants, standard axioms only, `leanchecker` clean, missing-name control rejected, three deep scans with
  0 rejected ([checks](portal/checks.txt)). It agrees with the kit form ([comparison](portal/fidelity.txt)).
- **Kit form** on the head of [#865](https://github.com/WolframInstitute/Rule30PrizeKit/pull/865), `cc1859e`: 9 of 9, and the whole catalogue builds, 1,052 jobs ([checks](kit/kit-checks.txt)). One new module, `Rule30StrikeRuns`, no change to others.
- **Time here:** compile 1.4 s with 0.65 GB, notebook 10 s with 10 outputs and no message. No finite tables.
- **Independent numbers** ([num.py](num.py), [output](num.txt)): for P = 1, 2, 4, 8 and 16 the balance in every cluster, one settled start in each, and no births exactly for single runs. No exception.

## Is it new?

Yes, as far as I found ([P237, P238](../../../../../PRIOR-ART.md)). The kit has the parity of black cells against runs (`Rule30RowRunParity`), which is a different count.

## Files

[Assembly script](assemble.sh) and [tools](tools/), used for S70 as well · [essay text](text/essay-draft.md) · [kit patch](kit/s69-kit.patch) · [PR text](kit/pr-body.md), with the entry id still open.
