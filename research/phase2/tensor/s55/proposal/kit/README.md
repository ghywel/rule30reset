# Rule30CalendarBreaks · Draft catalogue and PR scope

[Module](../Rule30CalendarBreaks.lean) · [Retained names](headlines.txt) · [Types](../checks/claims.txt) · [Scope](../checks/scope.txt)

## Proposed catalogue text

For any family of p-periodic records identified by d consecutive readings, a disagreement at distance p forces w−d consecutive rejected starts for width w ≥ p ≥ d with enough lookback. At equality the two records determine the full slip set. Every ambiguity of length d−1 realises such a switch on a free stream, and excluding shortest switches at one width improves every greater width. The single-seed centre and OR mask provide a common discrepancy on a deadline. This extends our work on Russell Foltz-Smith’s question and David Condrey’s 0111 wall using Trevor Cappallo’s edge bound.

Suggested catalogue names are `alternative`, `longer`, `realize`, `observed_detect` and `observed_run`.

## Proposed PR description

This extends our work on [Russell Foltz-Smith’s question](https://un1crom.github.io/rule30/rule30-research-map.html#wall) and [David Condrey’s 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) using Trevor Cappallo’s edge bound. [Rule30Quiet](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) handles one dictionary. The new proof applies to any family of reference streams without assuming closure under rotation. Standard pattern overlaps give the recognition step. The precise internal discrepancy set, sharpness and trimming argument let a future proof exclude switches once for all larger widths.

One new module imports Rule30EdgeLocation. The only declarations outside the checked dependencies are generated for Switch. Keep the local dictionary, Nersissian’s right-half step, the 31-sample example and finite exclusions in the essay. There is no dependency on #788. No centre period is excluded. Verify attribution and add the portal ID when assembling.
