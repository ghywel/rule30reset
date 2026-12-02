# Following Lowry's marks across columns

On row $s$, take a black cell, then $l$ white cells immediately to its right. Observe the column $j$ just beyond those whites. If it is black on row $s+l$, it has a Lowry mark of width $l$. The colour at $j$ on the starting row is free. This works on any full-line Rule 30 orbit. Restart the western half as all white, using the actual future of column $j$ as the boundary. Its first failed consistency check is exactly $l$. Hence one fixed column with unbounded marked widths has infinitely many distinct futures. Lowry's Problem 1 criterion takes that column to be zero on the singleton. [Lowry's definition and proof](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30MarkedGaps.lean)

## How far one gap carries

Keep the same starting row and the same western black cell. From a mark of width $l$ at $j$, every adjacent column through $j+k$ is marked, at successive widths $l+1,\ldots,l+k$, **if and only if** both intervals below are white.

- On row $s$, the $k$ cells from $j$ through $j+k-1$. They extend the original gap.
- On row $s+l$, the $2k$ cells immediately east of $j$. They keep every subsequent arrival black.

For one step, the arriving black is the left input to the next cell down and right. Rule 30 gives black there precisely when both other inputs are white. For the converse across many steps, Cappallo's constant-diagonal theorem forces the entire eastern white interval on the first arrival row. White triangles give sufficiency. A missed candidate ends the uninterrupted chain. The same gap can mark a later column. [Cappallo with Claude, diagonal triangle](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30DiagonalWords.lean#L106)

A complete positive gap, black followed by $w$ whites and another black, always gives a first mark. Start at the first white and go down and right. The first black is exactly $h=\lceil w/2\rceil$ steps later. The first $w-1$ cells to the east are white, and the next is black, so the diagonal stays white until precisely that step. The mark has width $h$. Its column depends on where the gap opens.

## Two singleton rows

- **Age 1,622.** There is a black at −10 and a black at +1, with ten whites between. The common western black gives marks of width 7 at −2 (age 1,629), 8 at −1 (1,630), and 9 at zero (1,631). Column zero reads white, white, black over those three ticks.
- **Age 34,429.** The black at −23 precedes 22 whites and a black at zero. The marked columns from the first white through zero are −11, −9, −8, −7, −5, −3, −2 and 0. The run of three at −9, −8 and −7 ends at −6. The missed candidate at −1 still leaves a mark at zero a tick later, the kit's width-22 witness. [Singleton mark and echo](https://github.com/WolframInstitute/Rule30PrizeKit/blob/3f8de1a/lean/Ruliology/CellularAutomata/Rule30OffCenterEcho.lean#L258)

The first example was checked with a site-by-site evolution and an integer-packed row. For either example, use bit $t+j$ for site $j$ at age $t$, start with $a=1$, and advance by `(a << 2) ^ ((a << 1) | a)`.

## What would cross Wall 2

A chain of $k$ hops from $-k$ to zero forces the centre to read $k$ whites followed by black. Its first arrival row has a white interval from $-k+1$ through $k$, which contains the backward cones for the first $k$ centre ticks. The final centre tick is the last mark. Arbitrarily late two-hop crossings on the singleton would exclude eventual alternation. Unbounded crossing depths would give unbounded marked widths at zero and prove Problem 1. The example establishes one crossing. Neither recurrence statement is proved here.

[Lean proofs](AcrossColumns.lean) · Six headlines checked against kit `3f8de1a`, 80 replayed constants and no new axioms.
