# S75 · At most one column of Rule 30 repeats after a finite change of a periodic row

**Hold packet a for revision.** [R551 review and replacement files](release/packet-a/README.md). The Lean claims pass. Specify western half-lines. The proposed stronger proof gives separation ≥23t/22−C at every tick. Nothing is posted.
It is a partial result near Problem 1. It settles no prize problem.

[S75-packet-a.zip](S75-packet-a.zip), SHA-256 `d11f6f68bbb5b9afdff8d0cbd7da5d60fc9ecfc7f45693efeb04803640753d90`.

It is the second result of [my review of Route 2](../route2/review/README.md) (M401), proved here in a new and shorter way.

## The result

Jen's theorem says that after a finite change of *white* at most one column ever repeats. Here a row `e` that repeats in space stands in place of white.
It has spatial period 1, 2, 3, 4, 5, 6, 8 or 10. A column *repeats* if it is periodic from some tick on.

| theorem | what it says |
|---|---|
| `one_column` | Change finitely many cells of `e`, at least one. Then at most one column repeats, unless `e` runs into the checkerboard, and then every column becomes constant. |
| `two_columns` | Let a row be `e` far to the west, with anything to the east. If two columns repeat, then each fixed western half-line becomes and stays the undisturbed history of `e`. |
| `spreads` | For a nonempty finite change, unless `e` runs into the checkerboard, the changed stretch is wider than t + W at some tick t, as late as one likes, for every W. So no finite change is a localized structure. |
| `seven_eleven` | For every multiple of 7 and of 11 there is a row that never runs into the checkerboard, and yet two columns repeat after one of its cells is flipped. |
| `repeating_columns` | For any row at all, the repeating columns are none, one, all up to some column, or all. |
| `two_repeat_iff` | Two columns repeat exactly when a western half-line becomes the history of a row that is periodic in space. |
| `background_iff` | If the row is `e` far to the west, the agreement is with the history of `e` at the same ticks. |

**Why it is true.** If two columns repeat, then from some tick on all columns up to some column are undisturbed. Nothing is known about the cells to the east of them.
But those cells must keep the last undisturbed column as it is, and a search over all windows that can do so shows that five more columns are undisturbed within four ticks.
So the undisturbed part moves east faster than light. It would overtake the last changed cell, which moves one cell a tick.

**What it does not say.** A single repeating column is not excluded. Spatial periods 9 and 12 are open.

## What changed since M401

- **A search instead of nine tables.** M401 followed the first changed cell with nine hand-made tables, 242 leaves together. Now one search over all rows of the rings of 6, 8 and 10 cells does the work, and it finds its own numbers.
- **`spreads` is weaker than in M401.** There the changed stretch was wider than t + W from some tick on, for good. Here it is so at ticks as late as one likes. This still excludes every localized structure. The stronger form stays proved in [M401's files](../route2/review/Rows.lean).
- **The counterexamples need one flipped cell.** M401 had a change inside four neighbouring cells. So `seven_eleven` is now the exact opposite of the first part of `one_column`.
- **A nearer earlier result.** Our own `Rule30Settling.edit_jen` (S53) already has `one_column` for rows that turn white, with any change to the east. This covers the periods 1, 2, 3 and 6 except for the checkerboard. M401 had missed it ([P258](../../../../../PRIOR-ART.md)).

## Checks

- **Portal source** at the verifier's commit `5fb5915`: `Check.lean` 7 of 7, 485 constants, standard axioms only, `leanchecker` clean, missing-name control rejected, three deep scans with 0 rejected
  ([checks](assembly/portal/checks.txt)). It agrees with the kit form ([comparison](assembly/portal/fidelity.txt)).
- **Kit form** on main `8457a64`: 3 of 3 and 4 of 4, and the whole catalogue builds, 1,316 jobs ([checks](assembly/kit/kit-checks.txt)). The patch applies to a clean copy.
- **Independent replay** from the rule alone: [replay.py](replay.py) repeats the search and runs both counterexamples for 6,000 ticks and 316 finite changes, 14 checks, 2 seconds ([output](replay.txt)).
- **Notebook:** builds and runs in 22 s, no message and no failed output. I looked at the pictures and tables. It was built from this laptop's stored copy of the notebook function, because the Wolfram Cloud is down.

## For the reader

1. **The statements.** Do `Repeats` and `TwoRepeat` say what the text says? Is "runs into the checkerboard" the right name for the condition in `one_column`, some later row alternates everywhere?
2. **The search** in `Rule30JenPeriodicRows`: `held`, `next_right`, `advance` and `five`. Does dropping the windows lose no case? This is the heart of the proof.
3. **`seven_eleven`**: the two rows, the flipped cell, and that two columns really repeat for every multiple of 7 and 11.
4. **The essay** against the statements, above all the sections "The undisturbed part is faster than light" and "What is not claimed".
5. **Novelty and credits**, above all against `Rule30Settling.edit_jen`, `Rule30DistinctionHorizons` and *A New Kind of Science*, page 700.

## Is it new?

Yes, as far as I found ([P257, P258](../../../../../PRIOR-ART.md)), in kit main `8457a64`, the open pull requests of 1 January and the portal list of 31 December with 797 entries.

**Before posting:** the live portal list, the verifier's commit, a dry run, and the owner's word.

## Files

| Path | Use |
|---|---|
| [S75-packet-a.zip](S75-packet-a.zip) | the sealed packet |
| [assembly/text](assembly/text) | title, abstract, headlines, essay draft |
| [assembly/portal](assembly/portal) | portal source, how it is made, its checks |
| [assembly/kit](assembly/kit) | the kit patch, checks, pull request text |
| [assembly/assemble.sh](assembly/assemble.sh) | lays out the packet |
| [replay.py](replay.py) | the replay from the rule alone |
| [M401's page](../route2/review/README.md) | the first proof, the table of all repeating rows up to period 12, the programs for 9 and 12 |
