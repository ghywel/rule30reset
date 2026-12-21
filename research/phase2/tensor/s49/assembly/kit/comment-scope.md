Thank you for the careful review. The revision, rebased on `{BASE}`, follows each point.

1. The weaker aperiodicity variants are gone, from `delayedMask` to `EastSearch.flagAperiodic`.
2. The three comparisons and the row lists, from `previousOr` to `survives`, are gone.
3. The single depths and memories, `barred` to `memoryThree` with `one`, `two`, `row` and `table`, are gone. They
   stay with the submission.
4. `Full.align` and `first` are gone, so `shiftRecord` and `firstSplit` are each proved once and reused. Full histories are now
   `Rule30LateObservation.History`, imported directly. `Orbit` is gone.
5. The lag results, `Match` and `Cap` to `prescribed` with `simultaneousLag`, are now `Rule30ReversalLags`. It imports
   `Rule30DiagonalReversal` and has its own row.

`alignedAge` stays, as you suggested. The two files have 1,280 and 357 lines, against 2,393 before. Each passes the
stock partial check on your main theorems, 9 and 4, with standard axioms. A dependency check from those 13 theorems
finds nothing else unused apart from generated names and `alignedAge`. The whole catalogue builds ({JOBS} jobs).
