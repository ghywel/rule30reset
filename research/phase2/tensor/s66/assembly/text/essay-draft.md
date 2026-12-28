---
Template: ComputationalEssay
Name: Rows before a wide black interval in Rule 30, and a margin for white runs
Author: {AUTHORS}
Date: 2026-12-28
Description: Every Rule 30 row that becomes black on a wide interval within 1,015,809 ticks repeats every 192 cells there, and this shortens the longest possible white run at the centre by 812,568 ticks.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, preimages, white runs, spatial period]
Sources: ["[bair82, black ancestors of white gaps, in the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean)", "[Gareth Herbert, Claude and GPT, the logarithmic margin for white runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)", "[Mateo Molina with GPT, Gemini and Grok, alternating preimages](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-85dfc4)"]
---

## Going back from black

A row of Rule 30 can be followed backwards. In $y_j = x_{j-1} \oplus (x_j \lor x_{j+1})$ the western cell is
$x_{j-1} = y_j \oplus (x_j \lor x_{j+1})$, so two adjacent cells of $x$ and the row $y$ give every cell of $x$ to their west.
What can we say about $x$ if, $h$ ticks later, a long interval is black?

One tick back, the pattern 001 repeats. Further back the patterns become longer, but only slowly. The cell below follows all
ancestors of the black row on a ring of 96 cells, up to a shift, for 300 levels. It lists the levels where the longest
period grows, and the largest number of different rows on one level.

```wl
step[n_][v_] := BitXor[BitAnd[2 v, 2^n - 1] + BitShiftRight[v, n - 1],
   BitOr[v, BitShiftRight[v] + 2^(n - 1) BitAnd[v, 1]]];
parents[n_][y_] := Module[{b = Reverse[IntegerDigits[y, 2, n]], x, p, q},
   Union[Flatten[Reap[Do[x = ConstantArray[0, n]; {p, q} = s;
        Do[x[[j]] = p; {p, q} = {BitXor[b[[j]], BitOr[p, q]], p}, {j, n, 1, -1}];
        If[{p, q} == s, Sow[FromDigits[Reverse[x], 2]]], {s, Tuples[{0, 1}, 2]}]][[2]]]]];
canon[n_][v_] := Min[NestList[BitAnd[2 #, 2^n - 1] + BitShiftRight[#, n - 1] &, v, n - 1]];
period[n_][v_] := With[{d = IntegerDigits[v, 2, n]}, SelectFirst[Divisors[n], RotateRight[d, #] == d &]];
tree = NestList[Union[Flatten[Map[canon[96] /@ parents[96][#] &, #]]] &, {2^96 - 1}, 300];
periods = Max[period[96] /@ #] & /@ tree;
{TableForm[{First[#][[1]], First[#][[2]]} & /@ SplitBy[Transpose[{Range[0, 300], periods}], Last],
   TableHeadings -> {None, {"level", "longest period"}}], Max[Length /@ tree]}
```

A row 160 ticks before black repeats every 48 cells and looks irregular otherwise. Near the end the period drops to 24, 12, 6 and 3,
and then the whole row turns black in one tick.

```wl
ancestor = Reverse[IntegerDigits[tree[[161, 1]], 2, 96]];
ArrayPlot[CellularAutomaton[30, ancestor, 160], ImageSize -> 260]
```

## The theorem

A ring shows only the periods that divide its length, and in a real evolution a black interval is finite, with unknown cells to its
east. The theorem covers every row. Take **any** row $x$ and any $h$ from 1 to 1,015,809. If the row after $h$ ticks is black
on $[l, r]$ and $r - l \ge 12h + 1343220$, then

$$x_{j+192} = x_j \quad\text{whenever}\quad l - h \le j \quad\text{and}\quad j + 192 \le r - 12h - 1343220.$$

This is `black_slab_period`. Taking a longer and longer interval, every row that is all black after $h$ ticks has period 192
(`black_ancestor_period`). A row before a black interval gains one cell in the west on each tick back. In the east it loses some.

The cell takes a black interval of 12,000 cells and goes back 400 ticks, choosing two cells at random in the
east each time. The plot shows how many cells at the eastern end do not yet repeat every 192 cells. The slope is six or seven here. The
census bounds the worst case over all choices and depths.

```wl
SeedRandom[30];
back[y_] := With[{s = RandomInteger[1, 2]},
   Append[Reverse[FoldList[{BitXor[#2, BitOr[#1[[1]], #1[[2]]]], #1[[1]]} &, s, Reverse[y]][[All, 1]]], s[[2]]]];
rowsBack = NestList[back, ConstantArray[1, 12000], 400];
{Union[Flatten[CellularAutomaton[30, Last[rowsBack], 400][[-1, 401 ;; -401]]]],
 ListLinePlot[Table[With[{x = rowsBack[[h + 1]]},
     12000 + h - FirstPosition[BitXor[Drop[x, 192], Drop[x, -192]], 1, {Length[x] - 191}][[1]] - 191], {h, 400}],
   AxesLabel -> {"ticks back", "cells lost"}, ImageSize -> 320]}
```

## How a million levels are checked

Up to a shift, at most 39 rows of period 192 occur at each depth. The source holds only the deepest 39. Lean steps them forward
while it reads the file and keeps every 4096th level. These copies are not trusted. The kernel recomputes all the steps, on integers that
hold 156 rings each: four stretches of 4096 ticks side by side. Two facts are needed at each level.

**No other predecessor.** An isolated black cell in the image decides everything to its west: if $y$ reads 010 about
$j$, then $x_{j-1}$ and $x_j$ follow from the cells of $y$, whatever is further east (`west_of_marker`). More generally the block
$0\,1^{3k+1}\,0$ decides the cells west of it. Where a ring has no such block, a second predecessor among the 39 rows is
exhibited, and Troy Lowry's theorem says that there are never more than two (`Rule30InverseSpatialPeriod`).

**What is lost.** Each ring carries a token at the eastern end of the interval where the row is known. A tick moves it to
the next isolated black cell, three or more cells away. The laps round the ring are counted, and at the end the largest
count bounds the loss. It is about 12 cells per tick for the worst ring. Charging two full periods on each tick would cost 384.

The cell counts the isolated black cells in the ancestors above. It gives their mean distance, and shows that some ancestors have
none. There the longer blocks, or a second predecessor, are needed.

```wl
isolated[v_] := BitAnd[v, BitXor[2^96 - 1, BitOr[BitAnd[2 v, 2^96 - 1] + BitShiftRight[v, 95],
    BitShiftRight[v] + 2^95 BitAnd[v, 1]]]];
counts = DigitCount[isolated /@ Flatten[tree[[2 ;;]]], 2, 1];
{Min[counts], N[96/Mean[counts]]}
```

## White runs

Read down a fixed column of a configuration with a leftmost black cell. Suppose it is white for $L$ ticks from age $a$, and is $m$ cells from the
edge at that time. Going west from the column, the row at age $a$ has a white interval, one black cell, and then an
alternating stretch, together $L$ cells (Mateo Molina's `Rule30AlternatingPreimageSync`).

* An alternating stretch can be rewound, at a cost of four cells per tick at its eastern end. It reaches the left edge, where the next cells west
  are white, so it was short.
* A wide white interval comes either from a wider white one or from a black one (bair82's `Rule30VacuumGapAncestry`). Going back, some row
  within $H + 1$ ticks is black on a wide interval, or white at its own left edge, which is impossible.
* $H$ ticks before that black interval the row repeats every 192 cells, up to the left edge. But 192 cells west of the
  leftmost black cell the row is white. So the interval cannot have started near the edge.

Counting cells gives, for every $H$ with $96 \le H \le 1015809$, $\;2H + 1 \le a$ and $15H + 1343223 \le m$,

$$5L + 4H \le 5m + 400$$

(`white_every_column`). At the centre of the single seed $m = a$, and from $a = 16580358$ the largest $H$ gives

$$L + 812568 \le a$$

(`white_seed_far`). So a white run that starts at age $a$ ends at least 812,568 ticks before age $2a$. The next cell compares this margin with the
one in the catalogue, $14\lfloor\log_2 a\rfloor + 87656$ (`Rule30ClockReach`), and finds the first age from which ours is larger.

```wl
ours[a_] := With[{H = Min[1015809, Quotient[a - 1343223, 15]]}, If[H < 96, 0, Ceiling[(4 H - 400)/5]]];
clock[a_] := 14 (BitLength[a] - 1) + 87656;
{TableForm[{#, clock[#], ours[#]} & /@ {2^21, 3*10^6, 5*10^6, 10^7, 16580358, 10^9, 10^20},
   TableHeadings -> {None, {"age", "clock margin", "this margin"}}],
 SelectFirst[Range[2990000, 3000000], ours[#] > clock[#] &], Ceiling[(812568 - 87656)/14]}
```

The logarithm wins again when $\lfloor\log_2 a\rfloor \ge 51780$. The step from the census to white runs is a theorem for any depth $H$,
any period $p \le 2H$ and any loss $C$ (`white_run_of_slab_period`), so a deeper census or a proof for all depths would give a
larger margin at once.

## What is not claimed

Real white runs at the centre are far shorter than either bound. The cell gives the longest one in the first 20,000 ticks.

```wl
centre = Flatten[CellularAutomaton[30, {{1}, 0}, {20000, {{0}}}]];
Max[Length /@ Select[Split[centre], First[#] == 0 &]]
```

The margin does not grow with $a$, so it says nothing about whether the centre column is periodic. We do not know how the period of an ancestor
grows with its depth. The kit proves that it doubles at most once in three levels
(bair82's `Rule30InverseDoublingPause`). In the census it doubles six times in a million levels.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the
standard axioms only. Some kit modules are newer than that kit, so the source carries the declarations it uses from Troy
Lowry's `Rule30InverseSpatialPeriod`, Mateo Molina's `Rule30AlternatingPreimageSync` and `Rule30PeriodicPreimageDepth`, and bair82's
`Rule30VacuumGapAncestry`, to which the last three theorems there are our additions.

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

The kernel check replays all 809 declarations, the census included.

```wl
rule30Submission[First[heads]]["KernelCheck"]
```

## References

* bair82 with OpenAI Codex and ChatGPT, [`Rule30VacuumGapAncestry`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean) and `Rule30InverseDoublingPause` in the kit, for the black predecessors of white intervals, the period cap and the slow doubling.
* Mateo Molina with GPT, Gemini and Grok, [R30-20261201-85dfc4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-85dfc4) (`Rule30AlternatingPreimageSync`), for white runs and alternating stretches.
* Troy Lowry with OpenAI Codex, `Rule30InverseSpatialPeriod` in the kit, for the two-predecessor theorem.
* Gareth Herbert, Claude and GPT, [R30-20261224-50be59](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59) (`Rule30ClockReach`), for the logarithmic margin.
* Jacob Dyer and collaborators, [R30-20261126-19e94d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-19e94d), for a bound on white runs in every column.
* Gareth Herbert and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/r407a/ancestry).
