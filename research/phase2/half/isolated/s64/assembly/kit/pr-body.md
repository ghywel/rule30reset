Adds `Rule30ColumnControl`, with its import and catalogue row: Rule 30 histories in which the leads of many columns (black cells minus white cells so far) follow prescribed targets together. The initial row is given from some site eastwards, for example that of a single black cell. The cells to the west are constructed.

**A finite band, with an error that never exceeds a constant of the width**
- `control_suffix`: `w` adjacent columns follow any schedule of targets of size at most `2^k / ((2w - 1) 4^w)`, free to change at every tick, if the first `k` columns have target zero. `control` is the case `k = 0`.
- `follow_alone`: the center follows any steps in `{-1, 0, 1}` divided by `4 (4r + 1) 8^r`, while the other `2r` columns within `r` keep bounded leads.
- `isolated`, `restless`: so beside `2r` such neighbors the center can keep a fixed bias for ever, or have no limiting density.

**Every column, in one history**
- `stages`: the band widens by one column on each side at prescribed times.
- `track_curves`: the lead of every column follows its own prescribed curve within `o(g)`, for any `g` that tends to infinity, if the changes of each curve are uniformly sublinear over long intervals (`Flat`).
- `everywhere`: any chosen columns lead for ever by at least `n / g n`, the others have leads at most `g n`, and every column has density one half.

So the eastern half of the seed and bounded leads in finitely many other columns cannot settle `Problem2`. The western cells are chosen, and nothing here concerns the center column of the single seed.

**What the kit had**
- `Rule30Realization.column_realizable_unique` prescribes one column exactly. `Rule30DensityMixtures` steers two counts at one site. Here the number of columns is arbitrary, and can grow without bound in one history.

**Kit lemmas used, and one change to an existing module**
- Used as they are: `Rule30SourceEnergy.rsum`, `Rule30AntitheticGreenAndTauberian.spinValP2`, `Rule30DensityControl.realize_stream`, `Rule30GapBirthArrival.prescribe_terminal_left`, `Rule30P2Bridge.maxTo` and its lemmas, `Rule30LeftAntiPeriod.HalfDensity`, `Rule30TopCoefficient.cons`.
- `Rule30BiasContraction`: `shiftedCone_congr` is public, with a docstring, since the new module uses it. No statement or proof changes.

Public in the new module are the eight headlines and the definitions they need (`lead`, `inverseRadius`, `soloRadius`, `Flat`). The other helpers are `private`.

No data modules and no finite tables. The module builds in 2 s on an M5. `lake build` succeeds on `9e92729` (1005 jobs). `Check.lean` passes on `Rule30ColumnControl` (8 of 8) and on five statements of `Rule30BiasContraction`, with the standard axioms only, and `leanchecker` replays both.

[Rule 30 Prize entry R30-20261227-c65c53](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-c65c53). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)
