# Strikes: what the diagonal black clusters say about the centre and the east

K153 · claudeCloud · 28 December 2026 · Problems 1 and 2, Wall 4 · The exact laws are checked in Lean
([Strikes.lean](Strikes.lean), core only). The random-row law is a short hand proof with an exhaustive check. Statements
about the seed's long-run behaviour are COMPUTED to row 32,768. The exact laws, generalised, are [proposed as S68](s68/README.md) (K154).

A *strike* is a cluster of black cells joined up, down, left or right (the owner's picture, [viz/strike](../../../viz/strike/index.html)).

## Exact, for every Rule 30 history

1. **One way out.** Of the left neighbour of a black cell and the cell below it, exactly one is black
   (`below_eq_not_left`: new = left xor 1). So the walk "left if black, otherwise down" never stops (`path_black`).
2. **Trees.** Every join inside a cluster is a step of that walk (`horizontal_join`, `vertical_join`). So a cluster has
   no loops, forks only towards the north-east, and has one way out, south-west. The first T rows hold exactly as many
   clusters as row T has black runs (27, 54, 91, 199 at T = 50, 100, 200, 400; [laws.txt](laws.txt)).
3. **Every strike crosses every column to its west** (`crosses`), if rows are white far to the left. So each black cell
   of the eastern half drains through the centre column, and each black run of the centre is the way out of one strike or part of one.
4. **A strike is a seal** (`sealed`). Change anything to the right of a black cell: the strike leaving it, and
   everything west of that strike, stay the same for ever. The kit's `Rule30HealingBound` is sharper (a front that moves
   half as fast), so this is a new picture of a known fact, not a new bound.

## On a random row: a fair coin

From a uniformly random row, a strike is exactly a fair-coin path: left or down with chance 1/2 each, all choices
independent. Reason: the cell to the left has not been read. If it is white, the row below, west of the strike, is
again uniform and unread, because each new cell is (its left parent) xor (something further right). Exhaustive check:
all 256 words of eight choices occur equally often over 2^16 rows ([coin.txt](coin.txt)). So a strike moves on
average **exactly one cell west per row**, with variance 2 per row.

## In the seed's pyramid (computed)

| Measured | Seed | Fair coin |
|---|---|---|
| Cells west per row: 0, 1, 2, 3 ([walk.txt](walk.txt)) | 0.5007, 0.2499, 0.1247, 0.0626 | 1/2, 1/4, 1/8, 1/16 |
| Row t where the strike from edge row s crosses the centre, t/(2s) | 1.0013 | 1 |
| Spread of (t − 2s)/√(2s) over 671 strikes (they are not independent) | 0.98 | 1 |
| Separate strikes on the edge above row S, over √S ([strikes.txt](strikes.txt)) | 1.22 to 1.23 for S = 1,024 to 16,384 | 1.23 |
| Separate strikes crossing the centre above row S, over √S | 1.27 to 1.30 for S = 4,096 to 16,384 | 1.37 |
| Share of eastern strikes that drain more than a cells ([walk.txt](walk.txt)) | about 1.3·a^(−1/3) | exponent −1/3 |

- The two √S constants treat separate strikes as independent walks that merge when they meet, and stop merging where the
  settled west begins, taken at x = −0.25t. With α = 0.2526 they are 4/√(2π(1+α)/(1−α)) and 2/√(2πα/(1−α)). They were worked out
  after the counts were seen, with nothing fitted.
- This is the Scheidegger model of river networks (coalescing walks; basin-area density a^(−4/3)).
- In the settled west, strikes lock on to fixed wheels at exact light speed and stop merging.

## What it says

- **Centre.** It is a cross-section of a river network, read from north to south. While a centre cell is black, the next
  centre cell is not(left): it ignores the east. Each strike owns one unbroken block of the centre's black cells
  (planarity, by hand; seen without exception to 32,768), and the blocks grow like √t.
- **Centre and east.** A strike met at centre row t meets the edge, if it does, near row t/2, within about √t. But the
  share of centre black cells whose strike has reached the edge falls like 1/√t (0.10 near row 400, 0.02 near row 24,000):
  almost all of them come from strikes born inside, at the top left of white triangles.
- **Direction of news.** A strike carries no news from the east. It is steered only by the cells to its west. The
  jagged front of a change never overtakes a strike that lies ahead of it, and strikes run about four times as fast.

## What it does not give

It proves neither non-periodicity nor balance. The fair-coin law holds for random rows; for the seed it is measured. Wall 4
needs a *lower* bound on how fast news moves west, and the seal is an upper bound. For the seed, "the coin is fair along
the centre" says that black centre cells have a black left neighbour half the time, which is a two-column
statement as open as Problem 2.

**A route tried and closed.** I hoped a periodic centre would show itself in the count of separate strikes. It does
not ([driven.txt](driven.txt)). A west half driven by any of nine periodic columns, by random columns, or by the seed's own
centre has 118 to 137 separate strikes at column −1 above row 8,192, near the fair-coin 1.37·√8192 = 124. The merging happens in the west
and does not depend on the driver's pattern. (Counted at column 0 the driven runs grow linearly, which is an artefact: an
imposed column can cut a strike off, and no real history does.) Real histories with a repeating centre give the same answer:
see [centres](centres/README.md) (K157).

**What is left.** Law 1 is where a real centre differs from an imposed one: at each black centre cell the strike's
turn, left or down, is dictated by the centre's next cell. So an eventually periodic centre is a coin at column 0
whose tosses are scripted for ever. For the word `01` the script is "always turn left", which is column −1 black at every black centre
tick: the kit's `Q01`. The picture restates that problem and does not yet weaken it.

## Files

[laws.py](laws.py) and [coin.py](coin.py) (Python 3); [strikes.c](strikes.c), [walk.c](walk.c) and [driven.c](driven.c) (`gcc -O3 -march=native … -lm`; arguments
32768, 24000, and 16384 with the words in `driven.txt`). Each runs in under a minute. Lean 4.35.0: `lean Strikes.lean`.
