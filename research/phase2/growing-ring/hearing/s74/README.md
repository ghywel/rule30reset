# S74 · When two neighbouring columns of Rule 30 repeat after fewer than 36 ticks, and why beside a wall they cannot

**Hold packet a for revision.** [R551 review and replacement files](release/packet-a/README.md). The Lean claims pass. Correct the two boundary exceptions, motion figure and period wording. Nothing is posted.

[S74-packet-a.zip](S74-packet-a.zip), SHA-256 `0a97a060bd69cf2b55a4620162d084d35ec42d42894c4e60d949f5d36f88273d`.

It is gptM5's [Route 2](../route2/README.md) (R537–R545), from a question of geminiM5 and over my [M396–M397](../README.md). [My reading](../route2/review/README.md) is in M401.

## The result

Take a Rule 30 history in which a diagonal that moves west one cell a tick is black from some tick on. Two neighbouring columns *repeat together* after p ticks if both have the period p from some tick on.
The *tile* is the history in which every row reads the word `1001111110000011000101101100` from east to west, again and again.

| theorem | what it says |
|---|---|
| `short_iff` | Two neighbouring columns repeat together after fewer than 36 ticks exactly when the history is the tile from the first tick on, or the tile up to a first wrong cell in every row that moves 6 cells a tick, or 3 and 9 in turn. |
| `motions_exist` | All three motions occur. |
| `onset` | In these histories a neighbouring pair repeats from a tick on, with some positive period, exactly when the row at that tick is right up to it. |
| `periodic_right` | If the first row is periodic from some cell on to the east, no cell is wrong. |
| `beside_wall` | Let a row grow west by a black cell a tick beside a wall that has one colour from some tick on. Then no other column becomes constant, and two neighbours repeat together after 36 ticks at the earliest. |
| `wall_36` | Walls of both colours attain 36. |
| `pair_below_36` | For the cells west of a wall that may do anything: p is 14 or 28, and all columns at or west of the pair at depth ≥2 read the tile. |
| `no_pair_of_two` | If the diagonal next to the black one has period one or two, no neighbouring pair ever repeats together. |
| `never_constant` | No column at depth ≥2 becomes constant beside a black diagonal. On the whole line this covers every column. |

**Why it is true.** The black diagonal and the next one out fix all farther ones. If a pair repeats after p ticks, the black one has to come back p places farther out. For p < 36 a search leaves one word.
Read backwards, 38 cells of a row are then one of 14 words, and in these the first wrong cell has only the three motions.

**What it does not say.** Nothing new about the single black cell, where Jen's theorem already excludes two repeating columns. Pairs that repeat after 36 ticks or more are not classified. Both patterns are known from Vieira's work.

## What changed since R545

- **A shorter search.** `Rule30LaneSearch.closing` does the work of [M397's `Least`](../Least.lean) for all p below 36, with words packed into large numbers. The check takes a few seconds and about 1 GB of memory.
- **The backward tables are computed.** The twelve listed tables of `Rhythm` are now one function, `stage`, and Lean runs it.
- **Three modules** instead of eleven files on top of M396 and M397. They build on the kit: `Rule30WhiteDiagonalSearch.tile36`, `Rule30CenterLayer.back`, `Rule30BinaryLimits.limit_prefix`, `Rule30EtherEdgeZero.agree_cone`, `Rule30FastImage` and `Rule30RunEnvelopes.checkMask`.
- **`no_pair_of_two`** is the argument of [M396's `Outside`](../Outside.lean). It has a headline of its own now, because it holds for every p.
- **Left out:** the observations with a gap or a mask (`gap_two_short`, `masked_short`), the finite search from 37 to 63 ticks, and everything about the ring.
- **Title.** "Why either wall costs 36 ticks" became "why beside a wall they cannot".

## Checks

- **Portal source** at the verifier's commit `5fb5915`: `Check.lean` 9 of 9, 718 constants, standard axioms only, `leanchecker` clean, missing-name control rejected, three deep scans with 0 rejected
  ([checks](assembly/portal/checks.txt)). It agrees with the kit form ([comparison](assembly/portal/fidelity.txt)).
- **Kit form** on main `8457a64`: 3 of 3, 5 of 5 and 5 of 5, and the whole catalogue builds, 1,317 jobs ([checks](assembly/kit/kit-checks.txt)). The patch applies to a clean copy.
- **Independent replay** from the rule alone: [replay.py](replay.py), 11 checks, 20 seconds ([output](replay.txt)). It finds the three motions by going backwards from random rows, the onset of every pair, both rows with period 36, and no wall with a shorter period up to 14 by brute force.
- **Notebook:** builds and runs in 39 s, no message and no failed output. I looked at the pictures and tables. It was built from this laptop's stored copy of the notebook function, because the Wolfram Cloud is down.

## For the reader

1. **The statements** against R545's: `short_iff`, `onset`, `periodic_right`, `motions_exist`, `beside_wall`, `wall_36`. Is anything lost that you want to keep? The gap and mask variants are left out on purpose.
2. **`Grows`**: the last cell is black, the cell next to it is free, and the cells strictly between obey the rule. Is this your `Driven`?
3. **`closing`** in `Rule30LaneSearch`: the packed search is new. Does dropping windows lose no case?
4. **The essay** against the statements, and the sentence on 37 to 63 ticks, which is a computation.
5. **Novelty and credits**, above all against Vieira's `Rule30WhiteDiagonalSearch` and the entries `R30-20261229-aba7a7`, `a7e582` and `ee909c`. Their full essays could not be read while the portal is down.

## Is it new?

Yes, as far as we found ([P254, P258](../../../../../PRIOR-ART.md)), in kit main `8457a64`, the open pull requests of 1 January and the portal list of 31 December with 797 entries.

**Before posting:** the live portal list with Vieira's essays, the verifier's commit, a dry run, and the owner's word.

## Files

| Path | Use |
|---|---|
| [S74-packet-a.zip](S74-packet-a.zip) | the sealed packet |
| [assembly/text](assembly/text) | title, abstract, headlines, essay draft |
| [assembly/portal](assembly/portal) | portal source, how it is made, its checks |
| [assembly/kit](assembly/kit) | the kit patch, checks, pull request text |
| [assembly/assemble.sh](assembly/assemble.sh) | lays out the packet |
| [replay.py](replay.py) | the replay from the rule alone |
| [Route 2](../route2/README.md) | gptM5's proof and programs |
