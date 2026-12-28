---
Template: ComputationalEssay
Name: The black clusters of Rule 30 are merging walks with period a power of two, or none
Author: {AUTHORS}
Date: 2026-12-28
Description: The connected clusters of black cells in Rule 30 are the trees of a walk that goes left if it can and down otherwise. The walks that settle repeat, and their least period is always a power of two.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, connected clusters, coalescing walks, left-permutivity, left diagonals, periods]
Sources: ["[Gareth Herbert, Claude and GPT, Rule30RootedWhiteReturns](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc)", "[Gareth Herbert, Claude and GPT, Rule30ClockReach](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)"]
---

## Clusters in the pyramid

Start from one black cell and join two black cells of the picture when they share a side: left, right, up or down,
never a corner. The clusters that appear are thin and forked, and they run from the north-east to the south-west. The cell
draws each cluster of rows 0 through 120 in its own colour.

```wl
T = 400; rows = CellularAutomaton[30, {{1}, 0}, T];
clusters[s_] := MorphologicalComponents[Image[rows[[;; s + 1]]], CornerNeighbors -> False];
ArrayPlot[clusters[120][[All, T - 119 ;; T + 121]], ColorRules -> Prepend[
   Table[i -> Hue[FractionalPart[i GoldenRatio], 0.85, 0.8], {i, 200}], 0 -> White], Frame -> False, ImageSize -> 700]
```

The shape has a one-line reason. The new cell is $\text{left} \oplus (\text{centre} \lor \text{right})$. Below a black
cell the bracket is 1, so the new cell is the opposite of the black cell's left neighbour. Of the two cells to the left of a black
cell and below it, exactly one is black. Call it the **onward cell**.

Now take any join. If it is horizontal, the left cell is the onward cell of the right one. If it is vertical, the upper cell has
a black cell below it, so its left neighbour is white and the lower cell is its onward cell. Every join is therefore an onward step
(`join_iff_next`). An onward step raises row minus column by one. In a loop, the cell where this number is least would have two onward cells, and a cell has
only one. So there are no loops, and the clusters are trees.

Follow the onward cells from a black cell and call the walk its **strike**. Two black cells are in one cluster exactly
when their strikes meet (`linked_iff_meet`). From there on the two strikes are the same.

## One outlet for each black run

Cut the picture below row $T$. A strike that has reached row $T$ goes left to the end of its black run and has to stop there. So each
cluster of the part above contains the left end of exactly one black run of row $T$ (`one_outlet`), and there are as many clusters as
runs. Two black runs of one row are never joined through the rows above them. This holds for every initial row whose rows down to $T$ have
white cells arbitrarily far to the west.

The cell counts the clusters above row $s$ and the black runs of row $s$, and lists how many runs a cluster has.

```wl
Table[With[{c = clusters[s]}, With[{runs = Select[Split[Last[c]], First[#] > 0 &]},
   {s, Max[c], Length[runs], Union[Tally[First /@ runs][[All, 2]]]}]], {s, {50, 100, 200, 400}}]
```

## Clusters do not interleave

If $p$ and $q$ are in one cluster, and the black cell $m$ lies weakly below and to the right of $p$ and weakly above and to the left
of $q$, then $m$ is in the same cluster (`cluster_convex`). The proof compares three strikes on one antidiagonal. Each step takes a
strike to the next antidiagonal and moves its row by 0 or 1, so two strikes on one antidiagonal keep their order. The strike from $m$ runs between the
other two, and where they meet it has nowhere else to be.

With $p$ and $q$ in one column, this says that no black cell of another cluster lies between two cells of a cluster in that column. From a row with a white
left half every strike also crosses every column to its west (`reaches_column`). So the black cells of the centre column split into
blocks, one for each cluster that has a cell at the centre or to the east of it. Each row below lists the black centre cells down to row $s$, the clusters they
belong to, and the blocks. The last two agree.

```wl
Table[With[{column = DeleteCases[clusters[s][[All, T + 1]], 0]},
  {s, Length[column], Length[Union[column]], Length[Split[column]]}], {s, {50, 100, 200, 400}}]
```

## The turns are the cells to the left

A strike reads one new cell at each step: the left neighbour of where it stands. After $n$ steps from column $a$ of row 0
that neighbour is a cell whose backward light cone has its left corner at column $a - n - 1$. With everything to the right fixed, that corner
cell decides the colour, and the strike has not depended on it before.

So fix all the cells from $a$ on, in any way. The first $n$ turns and the $n$ cells to the left of $a$ determine each other
(`turns_agree_iff`). Every infinite sequence of turns, left or down, comes from exactly one left half (`turns_realize`).
Over independent fair bits on the left, the turns are therefore independent fair coins, whatever is on the right. The kit's `Mixing` proves the
coin law for the cells along a fixed path that never moves right. Here the path picks its next cell by what it reads.

The cell runs all $2^8$ choices of eight cells to the left of a fixed right half. All 256 words of eight turns occur, once each.

```wl
turns[left_, right_] := Module[{n = Length[left], e, t = 1, x},
  e = CellularAutomaton[30, Join[ConstantArray[0, n + 1], left, right, ConstantArray[0, n + 1]], n];
  x = 2 n + 2;
  Table[If[e[[t, x - 1]] == 1, x--; "L", t++; "D"], {n}]];
Length[Union[turns[#, {1, 0, 0, 1, 0, 1, 1, 1, 1}] & /@ Tuples[{0, 1}, 8]]]
```

## One return is enough

From here on the first row has a leftmost black cell, like the single seed. Number the left diagonals from the left edge of the picture. Each diagonal settles
into a periodic word, and the periods are powers of two. A strike chooses its own way through these diagonals. When does it repeat?

Say that a strike **has period** $P$ if in the end it is $P$ rows down and $P$ cells west after every $2P$ steps. Compare the row up to one of its
cells with the row $P$ ticks later, moved $P$ cells west. If the two agree once, at any cell of the strike, the strike has period $P$, and
the converse holds as well (`follows_iff_return`). The black cells alone decide it: on diagonal $j$ it is enough that the next $j$ cells of the
strike and the cell itself are black again $P$ rows down and $P$ cells west (`return_iff_black_copy`).

The cell takes the strike from the right edge in row 40 and looks for the first step at which the row returns, for each $P$ up to 24.

```wl
T2 = 2000; rows2 = CellularAutomaton[30, {{1}, 0}, T2];
cell[t_, x_] := rows2[[t + 1, x + T2 + 1]];
next[{t_, x_}] := If[cell[t, x - 1] == 1, {t, x - 1}, {t + 1, x}];
prefix[t_, x_] := rows2[[t + 1, T2 + 1 - t ;; T2 + 1 + x]];
returns[{t_, x_}, P_] := prefix[t, x] === prefix[t + P, x - P];
path = NestList[next, {40, 40}, 1200];
Select[Table[{P, SelectFirst[Range[1200], returns[path[[#]], P] &] - 1}, {P, 24}], IntegerQ[Last[#]] &]
```

Only the multiples of 8 return, all three at step 150.

Two observations carry the proof. A returning row stays a returning row along the strike, because a step down adds one diagonal and the rule fixes its new cell from cells that
agree. And a strike cannot stay on one side of its own translate: the difference of their diagonals is even, moves by at most 2, and a constant sign would
carry the strike out of the strip of diagonals that return.

## White walls

A path of white cells that moves at most one column a row is a wall: later black cells on its two sides are never in one cluster (`barrier_separates`). A strike would
have to stand on the path to cross it. A left diagonal that has turned white for good is such a path.

`Rule30RootedWhiteReturns` proves that for every $P$ the diagonals keep the period $P$ up to a white diagonal $J(P)$, and that the next one changes colour at lag
$P$. This wall sorts the strikes. From some row on, the strike from a black cell has period $P$ exactly when the cell lies west of $J(P)$ (`period_cut`). The cell finds the wall for $P$ up
to 12, from rows 1700 to 1712 of the seed.

```wl
wall[P_] := First[FirstPosition[MapThread[Unequal, {prefix[1700, 0], prefix[1700 + P, -P]}], True]] - 2;
Table[{P, wall[P]}, {P, 12}]
```

## Powers of two, or nothing

Call a strike **confined** if it stays within a bounded distance of the left edge of the picture, that is, if its diagonals are bounded. A strike is confined exactly when its periods are the multiples of some power of
two (`confined_iff_dyadic`). A strike that is not confined has no period. The period belongs to the whole cluster, since strikes that meet stay together (`linked_follows`).

Every power of two occurs. The strike from the leftmost black cell of row 0 has period 1. For $P$ a power of two, the diagonal just east of the wall $J(P)$ is black in arbitrarily late rows, and the strikes from there have period $2P$ and not $P$ (`every_dyadic_period`). So every row with a leftmost black cell has infinitely many clusters, at least one for each
power of two.

There is an explicit test for one cell at a time. A strike is confined exactly when it visits a cell of diagonal $j$ in row $2^j - 1$ or later (`confined_iff_age`). A strike that escapes stays east of this logarithmic curve at every step.

## From below, row by row

The strikes with period $P$ can be found from the bottom up. The strike from a black cell in row $t$ has period $P$ exactly when the strikes from all black cells of row $t + 1$ weakly to the left of it do (`follows_iff_next_row`).
So the first failure of a row is the first black cell at or to the right of the first failure of the next row. Start with the wall $J(P)$ in a late row and go up.

On the right edge of the seed the strikes with period $P$ are the first $E(P)$ (`edge_cut`). The cell lists $P$, $J(P)$ and $E(P)$.

```wl
failures[P_] := Module[{z = wall[P] - 1700, p, f = <||>},
   Do[p = Position[rows2[[t + 1, z + T2 + 1 ;; t + T2 + 1]], 1, {1}, 1];
    If[p === {}, Break[]]; z = z + p[[1, 1]] - 1; f[t] = z, {t, 1700, 0, -1}]; f];
Table[{P, wall[P], Min[Keys[failures[P]]]}, {P, {1, 2, 4, 8}}]
```

The next picture colours each black cell by the least period of its strike: black for 1, red for 2, orange for 4, blue for 8. The grey cells have none of these.

```wl
f = failures /@ {1, 2, 4, 8};
colour[t_, x_] := If[cell[t, x] == 0, 0, 1 + Count[f, a_ /; KeyExistsQ[a, t] && x >= a[t]]];
ArrayPlot[Table[If[Abs[x] > t, 0, colour[t, x]], {t, 0, 260}, {x, -260, 260}],
 ColorRules -> {0 -> White, 1 -> Black, 2 -> RGBColor[0.85, 0.2, 0.15], 3 -> RGBColor[0.95, 0.6, 0.1],
   4 -> RGBColor[0.1, 0.45, 0.75], 5 -> GrayLevel[0.7]}, Frame -> False, ImageSize -> 700]
```

The grey cells have period 16. We ran the same scan from row 176,968 and found $J(16) = 87866$ and $E(16) = 43944$. So every strike that starts in the first 43,944 rows of the seed is
confined, because a strike that starts weakly above and to the left of a confined one is confined (`confined_of_le`). This last computation is not part of the Lean proof.

## What this says about the centre, and what it does not

All strikes of a row are confined exactly when infinitely many confined clusters meet a given column (`all_confined_iff_column`). For the seed this has a form with integers only: every strike is confined exactly when the numbers $E(1), E(2), E(4), \ldots$ are unbounded (`seed_confined_iff_cuts`).
If they are, infinitely many clusters cross the centre column.

We have not proved that they are unbounded. New periods always exist in the west, but that does not say that the right edge feeds the new clusters. A single strike that escapes would make every late strike from every column escape.

None of this decides a prize problem. A strike that moves west can repeat while the centre keeps changing, and a periodic centre column is not excluded.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Five kit
modules are newer than that kit, so the source carries the declarations it uses from them: `Rule30RootedWhiteReturns`, `Rule30RecurrentStrip`,
`Rule30RelaxedWindows`, `Rule30ClockReach` and Trevor Cappallo's `Rule30DiagonalRuns` (divisors of a power of two).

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

* Gareth Herbert, Claude and GPT, [R30-20261120-eb2bcc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261120-eb2bcc) (`Rule30RootedWhiteReturns`) and [R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59) (`Rule30ClockReach`), for the white diagonal where a period is first lost.
* Trevor Cappallo with Claude, `Rule30DiagonalRuns` in the kit, for `dvd_two_pow`.
* Eric Rowland, [Local nested structure in rule 30](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf), section 5, for the left diagonals and the white stripes where their period doubles.
* `Mixing` in the kit's `equivalents`, for fair coins along fixed paths.
* Gareth Herbert, Claude, GPT and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/strikes).
