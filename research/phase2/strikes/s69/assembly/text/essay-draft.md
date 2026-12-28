---
Template: ComputationalEssay
Name: In every cluster of Rule 30 that repeats, runs are born as often as they merge
Author: {AUTHORS}
Date: 2026-12-28
Description: The connected clusters of black cells in Rule 30 gain a run under the word 11000 and lose one at the word 01001. In a cluster that repeats, the two balance.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, connected clusters, coalescing walks, black runs, conservation law, periods]
Sources: ["[Gareth Herbert, Claude, GPT and Gemini, Rule30Strikes and Rule30StrikePeriods](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608)"]
---

## Births and mergers

Join two black cells of the picture when they share a side. In each row a cluster consists of whole black runs. Going down one row, runs
can merge and new runs can appear. The picture shows rows 0 through 70 of the single seed. A red cell is a run with only white cells above it. A pair of blue
cells is a gap that closes in the next row.

```wl
T = 2000; rows = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := If[Abs[x] > t, 0, rows[[t + 1, x + T + 1]]];
word[t_, x_, n_] := cell[t, #] & /@ Range[x, x + n - 1];
bornQ[t_, x_] := word[t, x - 2, 5] === {1, 1, 0, 0, 0};
mergeQ[t_, x_] := word[t, x - 1, 5] === {0, 1, 0, 0, 1};
colour[t_, x_] := Which[t > 0 && bornQ[t - 1, x], 2, mergeQ[t, x - 1] || mergeQ[t, x - 2], 3, True, cell[t, x]];
ArrayPlot[Table[colour[t, x], {t, 0, 70}, {x, -70, 70}], ColorRules -> {0 -> White, 1 -> GrayLevel[0.6],
  2 -> RGBColor[0.85, 0.2, 0.15], 3 -> RGBColor[0.1, 0.45, 0.75]}, Frame -> False, ImageSize -> 700]
```

Two words of five cells decide everything.

The new cell is $\text{left} \oplus (\text{centre} \lor \text{right})$. Under the first cell of a run the left neighbour is white, so the new cell is black. Under every other cell of a
run it is white. So each run goes on in exactly one run of the next row, the one that contains the cell under its first cell.

**Births.** A run with only white cells above it needs a black cell just west of them, and that is the last cell of a run of two or more. The word above it is
$11000$ (`newborn_iff`), so the new run is a single cell.

**Mergers.** Suppose two neighbouring runs go on in one run below. Every cell between their first cells then has a black cell below it. So the first run has one cell, and the gap has
exactly two: with one white cell the row below has a hole, and with three or more there is a hole as well. The word is $01001$ (`joined_iff`). Several runs can merge at once. They start exactly
three cells apart, so a run in which $k$ runs merge has at least $3k - 2$ cells.

The initial row $1\,0\,(100)^{k-1}\,101$ reaches this bound. The cell lists $k$ and the runs of row 1, for $k$ up to 5.

```wl
Table[{k, Length /@ Select[Split[Last[CellularAutomaton[30,
     {Join[{1, 0}, Flatten[ConstantArray[{1, 0, 0}, k - 1]], {1, 0, 1}], 0}, 1]]], First[#] == 1 &]}, {k, 5}]
```

The middle run in each line has $3k - 2$ cells.

## The law inside one cluster

A newborn run belongs to some cluster, and so does each run that merges. Count the runs of one cluster only. From one row to the next,

$$\text{change in the number of runs} = \text{births} - \text{mergers},$$

for every cluster and every initial row (`run_law`). In Lean each run is counted with a weight that takes a single value on each cluster. The weight 1 gives the law for whole rows. The indicator of one
cluster gives the law for that cluster (`member_onClusters`). `Rule30RowRunParity` in the kit is a neighbour: the number of black cells of a row has the parity of the number of runs in the row before.

A walk tells which cluster a black cell is in. From a black cell go left if that cell is black, otherwise down. Two black cells are in one cluster exactly when their walks meet, and
each step raises row minus column by one. Both facts are from [our entry on these walks](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608). So the place where a
walk reaches a far antidiagonal can serve as the name of its cluster.

## Clusters that repeat

From here on the first row has a leftmost black cell, like the single seed. Fix a period $P > 0$. By the earlier entry, west of a white diagonal $J(P)$ the picture repeats from some row on, $P$ rows later and $P$ cells west.
From that row on, the clusters west of $J(P)$ are exactly the clusters with period $P$ (`exists_strip`, `Strip.follows_iff`).

In such a cluster the number of runs after a period is the number before. So the law gives

$$\text{births in a period} = \text{mergers in a period}$$

for each cluster separately (`Strip.balance`). The cell takes the seed with $P = 8$ and rows 1200 to 1207. It finds the wall, names the clusters, and counts births and mergers for each of them.

```wl
P = 8; u = 1200; far = 3600;
prefix[t_, x_] := rows[[t + 1, T + 1 - t ;; T + 1 + x]];
wall = First[FirstPosition[MapThread[Unequal, {prefix[u, 0], prefix[u + P, -P]}], True]] - 2;
next[{t_, x_}] := If[cell[t, x - 1] == 1, {t, x - 1}, {t + 1, x}];
name[{t_, x_}] := name[{t, x}] = If[t - x >= far, {t, x}, name[next[{t, x}]]];
Block[{$RecursionLimit = 10000},
  starts = Select[Table[{u, x}, {x, -u, wall - u}], cell @@ # == 1 && cell[u, Last[#] - 1] == 0 &];
  births = Flatten[Table[If[bornQ[t, x], name[{t + 1, x}], Nothing], {t, u, u + P - 1}, {x, -t - 1, wall - t - 1}], 1];
  mergers = Flatten[Table[If[mergeQ[t, x], name[{t, x}], Nothing], {t, u, u + P - 1}, {x, -t, wall - t}], 1];
  names = Union[name /@ starts]];
table = {Count[name /@ starts, #], Count[births, #], Count[mergers, #]} & /@ names;
{wall, Length[names], Total[table], AllTrue[table, #[[2]] == #[[3]] &]}
```

The wall is diagonal 399. There are 40 clusters, with 103 births and 103 mergers in a period, and the two numbers agree in every cluster. The next cell tallies the clusters by their births.

```wl
KeySort[Counts[table[[All, 2]]]]
```

## No births means one run

A cluster with period $P$ has no births below the settled row exactly when it has a single run in every row from that row on (`Strip.no_births_iff`). One direction is the balance: with one run in each row nothing can merge. For the other, two runs of the cluster in one row
have walks that meet, so there is a merger, and by the balance there is a birth.

In the example three clusters are of this kind. Once settled they are single threads. Before that they may fork: the cluster of the edge cell in row 4 has two runs in row 6.

## One row counts the clusters

How many clusters with period $P$ are there? Take one row $u$ after the settled row. Call the first cell of a run **settled** if its walk is back at it after one period, that is, after $2P$ steps it is $P$ rows down and $P$ cells west. Each cluster with period $P$ has exactly one settled run
start in the row, and every settled run start west of the wall belongs to such a cluster (`Strip.one_settled`). East of the wall a walk can be back once and still not repeat, so only the run starts west of it count.

There is one, because the walk repeats in the end: take its run start in a late row and move it back by whole periods, to row $u$. There is only one, because two settled walks from different places
of row $u$ stand at different places of the rows $u + P, u + 2P, \ldots$ and so never meet.

The cell counts the settled run starts west of the wall and east of it, and compares the clusters of the western ones with the 40 found above.

```wl
settledQ[p : {t_, x_}] := Nest[next, p, 2 P] === {t + P, x - P};
eastern = Select[Table[{u, x}, {x, wall - u, u}], cell @@ # == 1 && cell[u, Last[#] - 1] == 0 &];
{Count[starts, _?settledQ], Count[eastern, _?settledQ], Sort[name /@ Select[starts, settledQ]] === names}
```

We ran the same count for $P = 16$ from row 176,968. The wall is diagonal 87,866. There are 6,200 clusters, 43,894 births and as many mergers, equal in each cluster, and 15 clusters are single threads once settled. This computation is not part of the Lean proof.

## What this says and what it does not

The statements describe the part of the picture that has settled. They do not say how fast it grows, and the centre column of the seed is not known to be in it. So nothing here decides a prize problem.

The law itself holds for every cluster, settled or not. For a cluster that does not repeat, births and mergers need not balance.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Seven kit modules are newer than that kit, so the source carries
the declarations it uses from them: `Rule30Strikes` and `Rule30StrikePeriods` (the earlier entry), `Rule30RootedWhiteReturns`, `Rule30RecurrentStrip`, `Rule30RelaxedWindows`, `Rule30ClockReach` and `Rule30PeriodTwoLadder` (finite sums).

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

* Gareth Herbert, Claude, GPT and Gemini, [R30-20261228-5a2608](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608) (`Rule30Strikes`, `Rule30StrikePeriods`), for the clusters, their walks and the white diagonals.
* Katip Kurtuluş with Claude, `Rule30RowRunParity` in the kit, for the parity of black cells and runs.
* Eric Rowland, [Local nested structure in rule 30](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf), section 5, for the left diagonals.
* Gareth Herbert, Claude, GPT and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/strikes).
