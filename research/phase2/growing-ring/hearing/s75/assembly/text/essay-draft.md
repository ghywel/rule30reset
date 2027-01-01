---
Template: ComputationalEssay
Name: When at most one column of Rule 30 repeats after a finite change of a periodic row
Author: {AUTHORS}
Date: 2027-01-01
Description: Jen's theorem on two periodic columns of Rule 30, with a periodic row in place of the white outside. It holds at spatial periods 1 to 6, 8 and 10 with one exception, and there every nonempty finite change spreads over at least 4t/3 columns up to an additive constant. At 7 and 11 it fails.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodic columns, periodic background, localized structures]
Sources: ["[Rule30Jen in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Jen.lean)", "[Rule30FiniteConfigs in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean)", "[Rule30Settling in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Settling.lean)"]
---

## Two columns in a white sea

Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$. Problem 1 asks whether the centre column of a single black cell ever becomes periodic. Erica Jen proved in 1986 that no two columns of this history can both do so. The same holds for every row that is white far to the west and not white everywhere.

What does this theorem need from the white outside? We replace white with a row that repeats in space, such as 1000 again and again. Then we change finitely many of its cells and ask which columns of the history repeat. A column **repeats** if it is periodic from some tick on. Two columns may have different periods.

In the pictures one cell is flipped, and time runs down. Grey is the undisturbed background. Blue cells differ from it.

```wl
pair[word_, t_] := Module[{n = Length[word], k, e}, k = Ceiling[(t + 100)/n]; e = Flatten[ConstantArray[word, 2 k]];
   {k n, CellularAutomaton[30, e, t], CellularAutomaton[30, MapAt[1 - # &, e, k n + 1], t]}];
colors = {0 -> White, 1 -> GrayLevel[0.86], 2 | 3 -> RGBColor["#257de0"]};
panel[name_ -> word_] := Module[{z, u, v}, {z, u, v} = pair[word, 60];
   ArrayPlot[(u + 2 BitXor[u, v])[[All, z - 69 ;; z + 71]], PlotLabel -> name, Mesh -> False, ImageSize -> 370, Background -> White, ColorRules -> colors]];
GraphicsRow[panel /@ {"1000, spatial period 4" -> {1, 0, 0, 0}, "10, the checkerboard" -> {1, 0}, "1000000, spatial period 7" -> {1, 0, 0, 0, 0, 0, 0}}, ImageSize -> 1140]
```

These are three different outcomes. On the left the change spreads to both sides, and at most one column repeats. In the middle its western end moves east on the whole, and every column returns to the background. On the right its western end stays in a narrow strip, and all columns to the west of it go on repeating.

## At most one column

Let $e$ be a row of spatial period 1, 2, 3, 4, 5, 6, 8 or 10. The row that alternates white and black is the **checkerboard**. It never changes. We say that $e$ runs into the checkerboard if some later row of its history alternates.

**Change finitely many cells of $e$, at least one. If $e$ does not run into the checkerboard, then at most one column repeats. If it does, then every column becomes constant** (`one_column`).

The next statement needs no finite change. Let a row agree with $e$ far to the west, with anything at all to the east. **If two columns repeat, then every column repeats, and each fixed western half-line becomes and stays the undisturbed history of $e$** (`two_columns`). How long this takes may depend on the half-line.

For white $e$ the first statement is Jen's theorem. For rows $e$ that turn white after some ticks it is known too, for any change to the east, from our `Rule30Settling` (`edit_jen`). This already covers the spatial periods 1, 2, 3 and 6, since all such rows turn white or run into the checkerboard.
At 4, 5, 8 and 10 there are other rows, which never turn white. Up to a shift they run into the history of 1000, 11100, 11100000 or 1011100000.

The next cell takes all rows on rings of 6, 8 and 10 cells and keeps those that come back after some number of ticks. It leaves out the checkerboard and counts the others. Every row of these rings runs into one of them or into the checkerboard, within 46 ticks.

```wl
turn[w_] := Last[CellularAutomaton[30, w, 1]];
late[n_] := Select[FixedPoint[Union[turn /@ #] &, Tuples[{0, 1}, n]], MemberQ[BitXor[#, RotateLeft[#]], 0] &];
rows = Join @@ (late /@ {6, 8, 10});
Length /@ (late /@ {6, 8, 10})
```

## The undisturbed part is faster than light

Why can no two columns repeat? Let $e$ be a row that does not run into the checkerboard, and suppose that two columns repeat. The finitely many columns between them are driven by two repeating columns, so they repeat as well. So do all columns to the west, because a column is fixed by the two columns to the east of it. From some tick on this whole half-line is the history of a row that is periodic in space, and that history must be the one of $e$ (`background_iff`).

We call a cell **right** if it is what it would be without the change, and wrong if it is not. So from some tick on all columns up to some column $c$ are right. We may wait until $e$ has become one of the rows above.

Now look at column $c+1$. We know nothing about the cells to the east of $c$. But column $c$ has to stay right, and this limits what can stand next to it. So we list all windows of 8 cells that can stand there and run the rule on them. At each tick a cell of either colour enters at the east end, and we drop every window that makes column $c$ wrong.
If column $c+1$ were wrong at some tick, then after some more ticks no window would be left. So column $c+1$ is right too.

The next cell does this for the 86 rows from above. For each row it finds how many ticks earlier column $c$ must have become right, so that column $c+1$ is right by now. For 76 rows the answer is 0, and it is never more than 3.

```wl
slide[w_][{m_, v_}] := Module[{k = If[m[[1]] == 1, v, Select[v, BitAnd[#, 1] == m[[2]] &]], x}, x = m[[1]] + 2 Join[k, k + 2^w];
   {turn[m], Union[BitAnd[BitXor[x, BitOr[BitShiftRight[x], BitShiftRight[x, 2]]], 2^w - 1]]}];
settled[m_, b_] := Module[{s = Nest[slide[8], {Nest[turn, m, 3 - b], Range[0, 255]}, b]},
   Last[Nest[slide[8], {First[s], Select[Last[s], BitAnd[#, 1] != s[[1, 2]] &]}, 23]] === {}];
need = Association[Table[Nest[turn, m, 3] -> LengthWhile[Range[0, 3], ! settled[m, #] &], {m, rows}]];
KeySort[Counts[Values[need]]]
```

Column after column, we can ask how long it takes until five more columns are right. The answer is at most four ticks.

```wl
wait[m_] := Max[MapIndexed[If[need[#1] >= First[#2], First[#2], 0] &, NestList[turn, m, 2]]];
five[m_] := First[Nest[{#[[1]] + wait[#[[2]]], RotateLeft[Nest[turn, #[[2]], wait[#[[2]]]]]} &, {0, m}, 5]];
Max[five /@ rows]
```

So the right part grows by more than one cell a tick, and every column becomes right at last. This is the second statement. After a finite change it is absurd. The last changed cell moves east by exactly one cell a tick, because its eastern neighbour always changes next. The right part would overtake it. Hence two columns cannot both repeat.

On the checkerboard the right part can be slower, and there is no contradiction. By a theorem of G.P.J.W. Quint with Gemini in the kit's `Rule30MultiStrainHealing` it still gains at least two cells in nine ticks, whatever stands to the east. So there every column becomes constant.

## Spatial periods 1 to 6: the change must be gone by tick 7

For the rows of spatial period 1 to 6 no wait is needed at all, from tick 7 on. If the columns up to $c$ are right from now on, then column $c+1$ is right now. The next cell checks this at tick 7 for all rows on rings of 4, 5 and 6 cells except the checkerboard. Later rows are covered too, since each of them is the row at tick 7 of another row.

```wl
four = Union[Nest[turn, #, 4] & /@ Join[Tuples[{0, 1}, 4], Tuples[{0, 1}, 5], Tuples[{0, 1}, 6]]];
Counts[settled[#, 0] & /@ Select[four, MemberQ[BitXor[#, RotateLeft[#]], 0] &]]
```

So let the columns up to $c$ be right from some tick on. Then so is column $c+1$, from the same tick on, and then column $c+2$, and so on. The whole row is right. Now go back by one tick. That row is right far to the west, and all rows after it are right everywhere. So it is right everywhere too, and we can go back to tick 7.

**Let $e$ have spatial period 1, 2, 3, 4, 5 or 6 and not run into the checkerboard, and let a row agree with $e$ far to the west. Two columns of its history repeat exactly when the two histories are the same from tick 7 on** (`same_iff`). For white $e$ this is Jen's theorem for all rows that are white far to the west.

At spatial period 10 this is no longer so. The picture shows a row that agrees with 1011100000 in the west. Its first wrong cell runs east by 7, 6 and 5 columns in turn. So column after column becomes right, but something wrong is always left. This is no signal. We made the row backwards in time, from a late row to the first one, so its eastern cells were prepared.

There are such rows for any number of ticks. We follow 26 cells, from the first wrong cell or the cell before it on. At every step back they spell one of 15 words, whatever we choose farther east. At spatial period 8, outside the checkerboard case, no such escape lasts for ever. A search over windows of up to 56 cells leaves nothing that could go on for ever. So two columns repeat there only if the two histories are the same from tick 16 on. Both are computations and not part of the Lean source.

```wl
ten = {1, 0, 1, 1, 1, 0, 0, 0, 0, 0};
made = Join[Flatten[ConstantArray[ten, 6]], IntegerDigits[16^^b79b98861c5428f6910249bd5cd2f22a264388f133553c574e60b436263b424953bdb130b67ede52, 2, 320]];
{u, v} = CellularAutomaton[30, #, 39] & /@ {Flatten[ConstantArray[ten, 38]], made};
ArrayPlot[(u + 2 BitXor[u, v])[[All, 42 ;; 335]], ColorRules -> colors, Mesh -> False, Background -> White, ImageSize -> 1100]
```

## How fast a change spreads

If some cells stay wrong, where do they go? Again we wait until $e$ has become one of the 86 rows. Let all columns up to $c$ be right for six ticks, and then let the cell in column $c$ be wrong. **Then the cell in column $c-3$ is wrong at most nine ticks later, and until then all columns up to $c-3$ are right.** The next cell checks this for the 86 rows, now with windows of six cells next to column $c-3$.

```wl
arrive[m_] := Module[{s = {m, Range[0, 63]}},
   Do[s = slide[6][{First[s], Select[Last[s], Mod[#, 8] == FromDigits[s[[1, {4, 3, 2}]], 2] &]}], 6];
   s = {First[s], Select[Last[s], BitGet[#, 2] != s[[1, 4]] &]};
   LengthWhile[NestList[slide[6], s, 12], Last[#] =!= {} &]];
Max[arrive /@ rows]
```

This step repeats itself. So once wrong cells have moved west in this way, they go on for ever, by at least three columns in nine ticks.

It starts from every wrong cell that is late enough for its place. Let a row agree with $e$ at all columns below $a$, with anything from $a$ on. **If the cell in column $x$ is wrong at tick $t$, and $4(x-a)+468<5t$, then at every later tick $N$ some cell in column $x+(t+315-N)/3$ or to the west of it is wrong** (`west_of_difference`). Behind this line the right part, which is faster than light, would have made the cell right. So another cell is wrong at least five columns farther west, at most four ticks before or 110 ticks after it. The same holds for that cell, and so on.

This leaves only two cases. Either no cell behind the line is ever wrong, and then every column becomes right. Or the wrong cells go west for ever. So **two columns repeat exactly when no cell with $4(x-a)+468<5t$ is wrong** (`fast_iff`).

After a finite change the last wrong cell moves east by one cell a tick, so at some tick it is behind the line. **If $e$ does not run into the checkerboard, then after a nonempty finite change the distance between the leftmost and rightmost wrong cells in row $t$ is at least $4t/3-C$** (`spreads`). When only one cell is wrong the distance is zero. The constant $C$ depends on the change, but not on $t$.

The rate is the best possible. Flip one cell of 11100, at column 0. **Then at every tick $t$ all cells to the west of column $-5-t/3$ are right** (`slowest`). To the east nothing is faster than one cell a tick. So no two wrong cells of row $t$ are more than $4t/3+5$ columns apart.

The plot shows the first wrong column after one cell is flipped at column 0. The blue lines belong to the four rows from above. There the change goes west by 1/3, 1/2, 2/3 and 1 cell a tick, and at tick 1,000 it is at column −334, −500, −668 and −1000.

```wl
first[word_, t_] := Module[{z, u, v}, {z, u, v} = pair[word, t]; First /@ SparseArray[BitXor[u, v]]["AdjacencyLists"] - z - 1];
kinds = {{"#257de0", "", {"11100", "1000", "1011100000", "11100000"}}, {"#f47230", ", in a strip", {"1000000"}}, {"#8a8a8a", ", open", {"100100000", "100100000000"}}};
curves = Join @@ Table[{w, k[[1]], w <> k[[2]], first[ToExpression /@ Characters[w], 1000]}, {k, kinds}, {w, k[[3]]}];
ListLinePlot[Transpose[{Range[0, 1000], #}] & /@ curves[[All, 4]], PlotStyle -> (Directive[RGBColor[#], AbsoluteThickness[2]] & /@ curves[[All, 2]]),
 PlotRange -> {{0, 1000}, {-1020, 20}}, Axes -> False, Frame -> {{True, False}, {True, False}}, FrameLabel -> {"ticks", "first wrong column"},
 Epilog -> (Text[Style[#3, 12, GrayLevel[0.2]], {1012, Last[#4]}, {-1, 0}] & @@@ curves), PlotRangeClipping -> False, ImagePadding -> {{60, 150}, {45, 10}}, ImageSize -> 800]
```

So on these rows no finite change is a localized structure, whether it stands still or moves, unless the row runs into the checkerboard. Trevor Cappallo proved that a localized structure can only move east, at exactly one cell a tick (`spatially_periodic` in `Rule30SuperluminalWaves`). Stephen Wolfram searched for them on backgrounds with blocks of up to 25 cells, and some of this kind exist (*A New Kind of Science*, [page 700](https://www.wolframscience.com/nks/p700/)).

## Spatial periods 7 and 11

The orange line stays in a narrow strip. **For every multiple of 7 and for every multiple of 11 there is a row of that spatial period that never runs into the checkerboard, and yet two of its columns repeat after one cell is flipped** (`seven_eleven`). The spatial period need not be the least one. A row that repeats every 7 cells also repeats every 14.

The two rows are 0111000, which turns into a shift of 1000000, and 00101011101. In each of them we flip the cell at column 0. Then no column up to $-5$ in the first row, and up to $-2$ in the second, ever changes from its undisturbed history. The next cell runs both for 2,000 ticks and returns the least and the greatest position of the first wrong column.

```wl
MinMax[first[#, 2000]] & /@ {{0, 1, 1, 1, 0, 0, 0}, {0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1}}
```

The proof for all ticks follows windows once more, now from the changed row itself. Next to column $-5$ we keep all windows of 13 cells, and next to column $-2$ all windows of 20 cells. After 17 ticks the first list closes. Eight ticks later it contains no new window. The second list closes after 22 ticks, and the same holds 17 ticks later. None of the windows ever changes the column beside it.
For 1000000 a front that stands still was known from our `Rule30EtherEdgeZero`.

## Any starting row

Two statements hold for every row of the whole line.

* The repeating columns are none, a single one, all up to some column, or all (`repeating_columns`).
* Two columns repeat exactly when, from some tick on, a western half-line is the history of a row that is periodic in space (`two_repeat_iff`).

## What is not claimed

Nothing here excludes a single repeating column. Problems 1, 2 and 3 stay open.

Spatial periods 9 and 12 are open as well. The grey lines in the plot belong to the two rows that we could not decide there. A solver found cells to the east that keep the first changed cell from moving west for 40 to 80 ticks, from most of its starting places. So no search through short windows has ended.
We expect the same result as at 8 and 10. We ran 6,120 finite changes for 6,000 ticks on these two rows and on the undecided 1010000 and 10100000000 at spatial periods 7 and 11. All of them went west. This is a measurement and not a proof.

The rates 1/3 and 4/3 are the best ones. We did not try to make the numbers 7, 315 and 468 as small as possible.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Some modules that we use are newer than that kit. The source carries the declarations that we need from them, unchanged and under their modules' names. The parts `Rule30TwoColumns` and `Rule30JenPeriodicRows` are new.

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

* Erica Jen, Global properties of cellular automata, *Journal of Statistical Physics* 43 (1986), 219–242, in the kit as [Rule30Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Jen.lean) and, for every row with a leftmost black cell, [Rule30FiniteConfigs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean).
* Gareth Herbert with Claude and GPT, [Rule30Settling](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Settling.lean), [R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb): the first statement for rows that turn white. [Rule30EtherEdgeZero](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EtherEdgeZero.lean): a front on 1000000 that stands still.
* G.P.J.W. Quint with Gemini, [Rule30MultiStrainHealing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean), [R30-20261202-907516](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-907516): the advance of the checkerboard. [Rule30DistinctionHorizons](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DistinctionHorizons.lean), [R30-20261205-83505b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-83505b): Jen's theorem for the difference from a second history that is white to the west.
* Trevor Cappallo with Claude, [Rule30SuperluminalWaves](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SuperluminalWaves.lean), [R30-20261203-5f5879](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-5f5879): structures that return to themselves. With OpenAI Codex and Dot, [Rule30EtherTiles](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EtherTiles.lean), [R30-20261219-562984](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-562984): on the row 1000 a change moves two cells west every four ticks.
* Mateo Molina with Gemini, Claude and GPT, [Rule30EtherExpansion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EtherExpansion.lean) and [Rule30WallLocking](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WallLocking.lean), [R30-20261219-90c2ba](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261219-90c2ba): the last changed cell.
* Mateus Felipe da Silveira Vieira with Claude, [Rule30UndisturbedStarts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30UndisturbedStarts.lean), [R30-20261228-ce8200](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-ce8200): two columns beside white, with an explicit deadline.
* Stephen Wolfram, *A New Kind of Science*, 2002, [page 700](https://www.wolframscience.com/nks/p700/): localized structures in Rule 30.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/growing-ring/hearing/s75) with the programs behind the computed statements.
