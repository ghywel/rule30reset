# Rule30WindowPeriods · Draft catalogue and PR scope

[Module](../Rule30WindowPeriods.lean) · [Retained names](headlines.txt) · [Types](../checks/claims.txt) · [Scope](../checks/scope.txt) · [Optional extension](../Uniform.lean)

## Proposed catalogue text

For any a ≥ 0, Q ≥ 2 and L ≥ 1, the singleton centre and OR mask have L consecutive windows of width 2Q−2+L each rejecting every period through Q, beginning at some s in [a,2a+L]. A finite centre clock with one white per cycle gives the corresponding result on eastern samples. The general finite transfer has sharp width and deadline on binary words. This extends our work on Russell Foltz-Smith’s question about David Condrey’s 0111 wall using Fine–Wilf overlap and Trevor Cappallo’s edge bound. Related repeat bounds are due to George Mamaladze and BigOtis.

Suggested catalogue names are `observed_run_any`, `moving_periods`, `moving_periods_sharp`, `moving_deadline_sharp` and `eastern_run_of_settled`.

## Proposed PR description

This extends our work on [Russell Foltz-Smith’s question](https://un1crom.github.io/rule30/rule30-research-map.html#wall) about [David Condrey’s 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) using [Fine–Wilf overlap](https://doi.org/10.1090/S0002-9939-1965-0174934-9) and Trevor Cappallo’s edge bound. Related repeat bounds are due to George Mamaladze and BigOtis. Given one mismatch per candidate period, the same L consecutive starts reject every proposed period through Q even when the choice changes between windows. The first-start bound is independent of Q. The windows grow with Q. The centre alone remains open.

The core imports Rule30EdgeLocation and has no dependency on Rule30Quiet or Rule30CalendarBreaks. The three numerical examples stay in the portal essay. All core declarations are in scope. The optional proof imports Rule30Orbit.Returns for `joint_early`. If retained, put it in a separately importable kit file, rerun the two claims under the resulting module name and credit the earlier result in the row. Confirm attribution and add the portal ID when assembling.
