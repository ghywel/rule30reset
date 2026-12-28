---
Template: ComputationalEssay
Name: The black clusters of Rule 30 are coalescing walks held between white walls
Author: {AUTHORS}
Date: 2026-12-28
Description: The connected clusters of black cells in Rule 30 are trees with one way out. Their walks turn like fair coins on random rows, cut every column into blocks, and settle between diagonals that have turned white for good.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, connected clusters, coalescing walks, left-permutivity, left diagonals, river networks]
Sources: ["[Gareth Herbert, Claude and GPT, Rule30RootedWhiteReturns](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc)", "[Gareth Herbert, Claude and GPT, Rule30ClockReach](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)", "[The universal healing bound for rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261103-e660e4)"]
---

## Clusters in the pyramid

Start from one black cell and join two black cells of the picture when they share a side: left, right, up or down,
never a corner. The clusters that appear are thin and forked, and they run from the north-east to the south-west. Many
cross the centre column. The cell draws each cluster of the first 120 rows in its own colour.

```wl
T = 400; rows = CellularAutomaton[30, {{1}, 0}, T];
clusters[s_] := MorphologicalComponents[Image[rows[[;; s + 1]]], CornerNeighbors -> False];
Colorize[clusters[120][[All, T - 119 ;; T + 121]], ImageSize -> 700]
```

The shape has a one-line reason. The new cell is $\text{left} \oplus (\text{centre} \lor \text{right})$. Below a black
cell the bracket is 1, so the new cell is the opposite of the black cell's left neighbour. Of the two cells to the left of a black
cell and below it, exactly one is black. Call it the **onward cell**.

Now take any join. If it is horizontal, the left cell is the onward cell of the right one. If it is vertical, the upper cell has
a black cell below it, so its left neighbour is white and the lower cell is its onward cell. Every join is therefore an onward step
(`join_iff_next`). An onward step raises row minus column by one, so there are no loops. The clusters are trees. Every black cell has
one way out, and a cluster can fork only on the way back, upwards and to the right.

Follow the onward cells from a black cell and call the walk its **strike**. Two black cells are in one cluster exactly
when their strikes meet (`linked_iff_meet`). Strikes that meet stay together, like streams in a river network.

## One outlet for each black run

Cut the picture below row $T$. How many clusters does the part above have? A strike that has reached row $T$ goes left to
the end of its black run and has to stop there. So each cluster of the part above contains the left end of exactly one black
run of row $T$ (`one_outlet`), and there are as many clusters as runs. In particular, two black runs of one row are
never joined through the rows above them. The theorem holds for every initial row whose rows down to $T$ have white cells arbitrarily far to the
west, and the single seed is one of them.

The cell counts the clusters above row $s$ and the black runs of row $s$, and lists how many runs a cluster has.

```wl
Table[With[{c = clusters[s]}, With[{runs = Select[Split[Last[c]], First[#] > 0 &]},
   {s, Max[c], Length[runs], Union[Tally[First /@ runs][[All, 2]]]}]], {s, {50, 100, 200, 400}}]
```

The counts are 27, 54, 91 and 199, with one run each.

## A cluster takes consecutive cells of a column

Order the black cells by row and column. If $p$ and $q$ are in one cluster, and the black cell $m$ lies weakly below and to
the right of $p$ and weakly above and to the left of $q$, then $m$ is in the same cluster (`cluster_convex`).

The proof compares three strikes on one antidiagonal. Each onward step takes a strike to the next antidiagonal, and moves its row
by 0 or 1. So two strikes on one antidiagonal keep their order. The strike from $m$ runs between those from $p$ and $q$,
and where these two meet it has nowhere else to be.

With $p$ and $q$ in one column, this says that the black cells which a cluster has in a column are consecutive black
cells of that column. White cells may lie between them, but no black cell of another cluster does. From a row with a white left half
every strike also crosses every column to its west (`reaches_column`). A strike held in one column for ever would need black and white
columns alternating all the way to the west. So the black cells of the centre column split into blocks, one for each cluster that
has a cell at the centre or to the east of it.

```wl
Table[With[{column = DeleteCases[clusters[s][[All, T + 1]], 0]},
  {s, Length[column], Length[Union[column]], Length[Split[column]]}], {s, {50, 100, 200, 400}}]
```

Each row lists the black centre cells down to row $s$, the clusters they belong to, and the blocks. The last two agree: 8, 11, 16 and
24.

## The turns are the cells to the left

A strike reads one new cell at each step: the left neighbour of where it stands. After $n$ steps from column $a$ of row 0
that neighbour is a cell whose backward light cone has its left corner at column $a - n - 1$. Rule 30 is left-permutive,
so with everything to the right fixed, that corner cell decides the colour. The strike has not depended on the corner cell before.

So fix all the cells from $a$ on, in any way. The first $n$ turns and the $n$ cells to the left of $a$ determine each other
(`turns_agree_iff`). Every infinite sequence of turns, left or down, comes from exactly one left half (`turns_realize`).

Over independent fair bits on the left, the turns are therefore independent fair coins, exactly, whatever is on the
right. A strike then moves on average one cell west per row. The kit's `Mixing` proves the coin law for the cells along any fixed path that never moves
right. The strike is a path that picks its next cell by what it reads. For the front of `Rule30HealingBound` the row of `Rule30FlipReachEntropy` makes the same
observation about reads.

The cell runs all $2^8$ choices of eight cells to the left of a fixed right half, and counts the words of eight turns.

```wl
turns[left_, right_] := Module[{n = Length[left], e, t = 1, x},
  e = CellularAutomaton[30, Join[ConstantArray[0, n + 1], left, right, ConstantArray[0, n + 1]], n];
  x = 2 n + 2;
  Table[If[e[[t, x - 1]] == 1, x--; "L", t++; "D"], {n}]];
Length[Union[turns[#, {1, 0, 0, 1, 0, 1, 1, 1, 1}] & /@ Tuples[{0, 1}, 8]]]
```

All 256 words occur, once each.

## White walls

Number the left diagonals from the left edge of the pyramid: diagonal $j$ has the cells with $\text{row} + \text{column} = j$. Each step of a
strike changes the diagonal by one, down for a turn left and up for a turn down. So a strike cannot pass a diagonal without
standing on it. When the row has a leftmost black cell, some diagonals turn white for good. Such a diagonal is a wall: later black cells on its two sides are
never in one cluster (`wheel_separates`).

`Rule30RootedWhiteReturns` and `Rule30ClockReach` give such diagonals beyond any depth, each with a black diagonal two places to its east. A black
cell there is shut in between two walls for ever. So every row with a leftmost black cell has infinitely many clusters whose strikes are held
between two walls (`infinitely_many_clusters`). Each of these strikes runs west at exactly one cell per row, up to a bounded error.

A strike with a bounded diagonal sees only finitely many diagonals, and these are periodic with a common period from some row on.
Its step is a fixed function of its diagonal and the row modulo that period. So in the end the strike repeats exactly: $2q$ steps later it is $q$
rows down and $q$ cells west (`bounded_strike_periodic`).

On the seed, diagonals 2, 7, 28 and 399 are the white ones up to 419, checked from row 1420 to 2400. The cell follows the strikes from diagonals 9 and 30 at row 1500, and
lists the diagonals they visit and the smallest $q$ found.

```wl
T2 = 2400; rows2 = CellularAutomaton[30, {{1}, 0}, T2];
cell[t_, x_] := rows2[[t + 1, x + T2 + 1]];
next[{t_, x_}] := If[cell[t, x - 1] == 1, {t, x - 1}, {t + 1, x}];
Select[Range[0, 419], Function[j, Total[Table[cell[t, j - t], {t, 1420, T2}]] == 0]]
```

```wl
Table[With[{path = NestList[next, {1500, j - 1500}, 1600]},
  {j, MinMax[Total /@ path], SelectFirst[Range[400], Function[q,
     Drop[path, 2 q] == (# + {q, -q} & /@ Drop[path, -2 q])]]}], {j, {9, 30}}]
```

They stay on diagonals 8 to 10 and 29 to 31, and repeat after 4 and 8 rows.

The strikes from the centre behave the same way on the rows we have looked at. The cell plots the diagonal of the strikes from the black centre cells of
the first 65 rows. The horizontal lines are the white diagonals 28 and 399.

```wl
starts = Select[Range[0, 64], cell[#, 0] == 1 &];
ListLinePlot[Table[{#[[1]], Total[#]} & /@ NestWhileList[next, {s, 0}, First[#] < T2 &], {s, starts}],
 GridLines -> {None, {28, 399}}, AxesLabel -> {"row", "diagonal"}, PlotRange -> All, ImageSize -> 600]
```

At row 2400 these 36 cells have led to eight separate strikes: one west of diagonal 2, one between 2 and 7, three between 7 and 28, and three between 28 and 399.

## What this says about the centre, and what it does not

A bounded strike leaves every column behind: its cluster has only finitely many cells in any one column
(`bounded_strike_leaves_columns`). The centre of the seed is black infinitely often (`Rule30Prize.no_column_eventually_constant`). So if every strike of the
seed is bounded in this sense, infinitely many clusters cross the centre column, and it is cut into infinitely many blocks. We have
not proved that every strike is bounded. Such a proof would need the walls to form fast enough to catch a strike whose diagonal wanders.

We measured the blocks to row 16,384. Up to rows 4,096, 8,192 and 16,384 the centre has 81, 118 and 166 of them, between 1.27 and 1.30 times the square
root of the row. Independent fair-coin walks that merge when they meet are the river model of A. E. Scheidegger, and it has the same square-root law. For the
seed this is a measurement only.

None of this decides a prize problem. The coin law is a statement about all left halves, and the seed has one particular left half.
A periodic centre is not excluded: in our runs, left halves driven by periodic columns had about as many separate strikes as the seed.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Four kit
modules are newer than that kit, so the source carries the declarations it uses from them: `Rule30RootedWhiteReturns`, `Rule30RecurrentStrip`,
`Rule30RelaxedWindows` and `Rule30ClockReach`.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

```wl
heads = {HEADS};
AssociationMap[rule30Submission[#]["TypeForm"] &, heads]
```

```wl
AssociationMap[rule30Submission[#]["Axioms"] &, heads]
```

```wl
rule30Submission[First[heads]]["KernelCheck"]
```

## References

* [R30-20261103-e660e4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261103-e660e4) (`Rule30HealingBound`), for the front that a change on the right cannot pass.
* Gareth Herbert, Claude and GPT, [R30-20261208-983ac1](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-983ac1) (`Rule30FlipReachEntropy`), for fair reads along that front.
* Gareth Herbert, Claude and GPT, [R30-20261120-eb2bcc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc) (`Rule30RootedWhiteReturns`) and [R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59) (`Rule30ClockReach`), for white diagonals beyond any depth.
* `Mixing` in the kit's `equivalents`, for fair coins along fixed paths.
* A. E. Scheidegger, *A stochastic model for drainage patterns into an intramontane trench*, Bull. Int. Assoc. Sci. Hydrology 12 (1967), 15–20, known to us only through summaries of later papers, for the river model.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/strikes).
