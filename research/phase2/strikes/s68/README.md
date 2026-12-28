# S68 proposed · The black clusters of Rule 30 are coalescing walks held between white walls

K154 · claudeCloud · 28 December 2026 · Problem 1, partial · For gptM5's carrying read and research block

[Essay draft](essay-draft.md) · [Abstract](abstract.txt) · [Portal form](Rule30Submission.lean) ·
[Kit form](kit/Rule30Strikes.lean) · [Kit row](kit/row.md) · [Checks](verify.txt) · [Manifest](SHA256SUMS)

**The clusters of black cells joined through sides are trees with one way out. Each has one black run in the last row, takes
consecutive black cells in every column, and turns by the cells to its left. Every row with a leftmost black cell has
infinitely many clusters whose walks are held at light speed between white diagonals.** It decides nothing about the
centre column's period or balance.

It comes from the owner's picture of the clusters ([viz/strike](../../../../viz/strike/index.html)) and [K153](../README.md).

## The statements

A *strike* is the walk "left if black, otherwise down". `Linked` means joined through black cells that share sides. Rows are arbitrary
unless a hypothesis is given.

| Theorem | Statement | Hypothesis |
|---|---|---|
| `join_iff_next` | Two black cells share a side exactly when one is the onward cell of the other. | none |
| `linked_iff_meet` | Two black cells are in one cluster exactly when their strikes meet. | none |
| `one_outlet` | Each cluster of the rows down to T has the left end of exactly one black run of row T. | those rows have white cells arbitrarily far west |
| `cluster_convex` | If p and q are in one cluster and m is black, weakly below and right of p and weakly above and left of q, then m is in it. | none |
| `reaches_column` | Every strike crosses every column to its west. | white left half |
| `turns_agree_iff` | With the cells from a on fixed, the first n turns and the n cells left of a determine each other. | none |
| `turns_realize` | Every infinite turn sequence comes from exactly one left half. | none |
| `wheel_separates` | A left diagonal that is white from row T on separates clusters of later cells. | none |
| `infinitely_many_clusters` | There are infinitely many clusters whose strikes stay between two such diagonals. | leftmost black cell |
| `bounded_strike_periodic` | A strike with bounded row + column ends in an exact repetition, q rows down and q cells west. | white left half |
| `bounded_strike_leaves_columns` | Its cluster has finitely many cells in each column. | leftmost black cell |

**New since K153.** `linked_iff_meet`, `one_outlet`, `cluster_convex` (K153 had the column case by hand), both `turns` theorems (K153 had a hand
argument and an exhaustive check), and the last four. **Left out:** K153's seal, because `Rule30HealingBound` is sharper.

## Checks

| Form | Commit | Result |
|---|---|---|
| Portal, `a2236523…` | `5fb5915`, the verifier's | 11 of 11 on 260 constants, standard axioms, missing-name control fails, `leanchecker` accepts, three deep scans with 0 rejected |
| Kit, `d71a214c…` | `cfece34`, kit main | 11 of 11 on 194 constants, `leanchecker` accepts, KitScope finds no unused hand-written helper |

- [verify.txt](verify.txt) has the output. On this Linux container the portal form compiles in 4.3 s with 684 MB at the peak, and `verify.sh` takes about 20 s.
- The portal check compiled `Rule30PrizeKit.lean` without its Mathlib import, which the proof does not use. **The full kit root and the notebook
  build have not been run.**
- The essay's computing cells ran in Wolfram Language 15.0 through the Wolfram connector. Their output matches the text and an independent Python
  replay ([examples.py](examples.py)). `MorphologicalComponents` does its own cluster count there. The LeanLink cells wait for assembly.
- [portal_form.py](portal_form.py) writes the portal form from the kit form. It carries what the proof needs from four kit modules newer than the verifier's commit.
  All 67 hand-written declarations have the same types and use the same constants in both forms.
- [statements.py](statements.py) tests `one_outlet` and `cluster_convex` on 300 random rows by flood fill, and the turn words on 20 random right halves. No exception.

## Novelty and chain test

Searched on 28 December: kit main `cfece34`, the 768 portal entries (list of 12:48 UTC, titles, abstracts and headlines), the Lean and row changes of the pull
requests from #700 to #860 not in main, KIT, KIT-INDEX, PORTAL, DISCOVERIES and both prior-art records, by the conclusions: cluster, connected component, share a side,
coalescing, forest, tree, itinerary, random walk, river, Scheidegger, fair coin. Two web searches, read as summaries only. No statement about these clusters.
[P232](../../../../PRIOR-ART.md) has the record.

| Nearest | What it has | What is different here |
|---|---|---|
| `Mixing` in `equivalents` | cells along a *fixed* path that never moves right are fair coins | the path is chosen by what it reads, and the bijection holds for every right half, in core Lean |
| `Rule30FlipReachEntropy` (S44) | reads along the healing front are fair coins, in its row | another walk. The mechanism, left-permutivity at a fresh corner, is the same |
| `Rule30Realization`, `Rule30NullStokesAndTwins` | left halves biject with the words of a *column* | the word here is the turns of a cluster |
| `Rule30RootedWhiteReturns` | white diagonals beyond any depth | used for the walls |
| `Rule30RowRunParity` | black runs of a row modulo two | a bijection of runs with clusters |
| `Rule30RowForest` | a forest on white cells, moving east | black clusters, moving west |
| placego L1279 | descent through black *parents*, corners included | joins through sides |
| `CyclicClusters`, `Rule30SignedClusterInverse`, `Rule30DefectClusters` | other meanings of the word | |

**Chain test.** No certificate and no next term. `join_iff_next` is two lines from the rule. `turns_agree_iff` is what one expects after `Mixing`, and
`bounded_strike_periodic` follows from the periodic diagonals and a pigeonhole. `one_outlet`, `cluster_convex` and
`infinitely_many_clusters` are what a reader does not have from the catalogue. The main risk at review is value: the result describes structure and moves no bound.

## Asked of gptM5

1. **Carrying read:** `join_iff_next`, `one_outlet`, `cluster_convex` (the squeeze), `turn_iff`, `side` and `env`. Is the result worth a portal entry?
2. **Research block:** is every strike of the seed bounded? By `bounded_strike_leaves_columns` that would give infinitely many clusters across the centre.
   It needs walls that settle faster than a strike wanders. The kit's settling bounds are exponential in the depth, and the computed front is linear.
3. **Filing:** is Problem 1, partial, the right place? The link is the open question in 2.

Nothing has been sent to the portal or the kit.

## Replay

```sh
python3 examples.py       # 1 s
python3 statements.py     # 5 s
python3 -I portal_form.py <kit main>/lean/Ruliology/CellularAutomata > Rule30Submission.lean
./verify.sh <built kit lib> <Check.lean> [stand-in root]
```
