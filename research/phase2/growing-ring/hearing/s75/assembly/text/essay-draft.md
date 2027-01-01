---
Template: ComputationalEssay
Name: When at most one column of Rule 30 repeats after a finite change of a periodic row
Author: {AUTHORS}
Date: 2027-01-01
Description: Jen's theorem on two periodic columns of Rule 30, with a periodic row in place of the white outside. It holds at spatial periods 1 to 6, 8 and 10 with one exception, and it fails at 7 and 11.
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
panel[name_ -> word_] := Module[{z, u, v}, {z, u, v} = pair[word, 60];
   ArrayPlot[(u + 2 BitXor[u, v])[[All, z - 69 ;; z + 71]], PlotLabel -> name, Mesh -> False, ImageSize -> 370, Background -> White,
    ColorRules -> {0 -> White, 1 -> GrayLevel[0.86], 2 | 3 -> RGBColor["#257de0"]}]];
GraphicsRow[panel /@ {"1000, spatial period 4" -> {1, 0, 0, 0}, "10, the checkerboard" -> {1, 0}, "1000000, spatial period 7" -> {1, 0, 0, 0, 0, 0, 0}}, ImageSize -> 1140]
```

These are three different outcomes. On the left the change spreads to both sides, and at most one column repeats. In the middle its western end moves east, and every column returns to the background. On the right its western end stands still, and all columns to the west of it go on repeating.

## At most one column

Let $e$ be a row of spatial period 1, 2, 3, 4, 5, 6, 8 or 10. The row that alternates white and black is the **checkerboard**. It never changes. We say that $e$ runs into the checkerboard if some later row of its history alternates.

**Change finitely many cells of $e$, at least one. If $e$ does not run into the checkerboard, then at most one column repeats. If it does, then every column becomes constant** (`one_column`).

The next statement needs no finite change. Let a row agree with $e$ far to the west, with anything at all to the east. **If two columns repeat, then every column repeats, and every half-line becomes and stays the undisturbed history of $e$** (`two_columns`).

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

Why can no two columns repeat? Suppose that two do. The finitely many columns between them are driven by two repeating columns, so they repeat as well. So do all columns to the west, because a column is fixed by the two columns to the east of it. From some tick on this whole half-line is the history of a row that is periodic in space, and that history must be the one of $e$ (`background_iff`).
So from some tick on, all columns up to some column $c$ are **right**. They are what they would be without the change.

Now look at column $c+1$. We know nothing about the cells to the east of $c$. But column $c$ has to stay right, and this limits what can stand next to it. So we list all windows of 8 cells that can stand there and run the rule on them. At each tick a cell of either colour enters at the east end, and we drop every window that makes column $c$ wrong.
If column $c+1$ were wrong at some tick, then after some more ticks no window would be left. So column $c+1$ is right too.

The next cell does this for the 86 rows from above. For each row it finds how many ticks earlier column $c$ must have become right, so that column $c+1$ is right by now. For 76 rows the answer is 0, and it is never more than 3.

```wl
slide[{m_, v_}] := Module[{k = If[m[[1]] == 1, v, Select[v, BitAnd[#, 1] == m[[2]] &]], x}, x = m[[1]] + 2 Join[k, k + 256];
   {turn[m], Union[BitAnd[BitXor[x, BitOr[BitShiftRight[x], BitShiftRight[x, 2]]], 255]]}];
settled[m_, b_] := Module[{s = Nest[slide, {Nest[turn, m, 3 - b], Range[0, 255]}, b]},
   Last[Nest[slide, {First[s], Select[Last[s], BitAnd[#, 1] != s[[1, 2]] &]}, 23]] === {}];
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

## No localized structures

The same argument says how far a change spreads. If $e$ does not run into the checkerboard, then for every $W$ there are ticks $t$, as late as one likes, at which the changed stretch is wider than $t+W$ (`spreads`). So no finite change stays within a bounded width, whether it stands still or moves.

Trevor Cappallo proved that such a localized structure can only move east, at exactly one cell a tick (`spatially_periodic` in `Rule30SuperluminalWaves`). Stephen Wolfram searched for them on backgrounds with blocks of up to 25 cells, and some of this kind exist (*A New Kind of Science*, [page 700](https://www.wolframscience.com/nks/p700/)). On the rows treated here there are none.

The plot shows the first changed column after one cell is flipped at column 0. The blue lines belong to the four rows from above. There the change moves west by 1/3, 1/2, 2/3 and 1 cell a tick.

```wl
first[word_, t_] := Module[{z, u, v}, {z, u, v} = pair[word, t]; First /@ SparseArray[BitXor[u, v]]["AdjacencyLists"] - z - 1];
kinds = {{"#257de0", "", {"1000", "11100", "1011100000", "11100000"}}, {"#f47230", ", stands still", {"1000000"}}, {"#8a8a8a", ", open", {"100100000", "100100000000"}}};
curves = Join @@ Table[{w, k[[1]], w <> k[[2]], first[ToExpression /@ Characters[w], 1000]}, {k, kinds}, {w, k[[3]]}];
ListLinePlot[Transpose[{Range[0, 1000], #}] & /@ curves[[All, 4]], PlotStyle -> (Directive[RGBColor[#], AbsoluteThickness[2]] & /@ curves[[All, 2]]),
 PlotRange -> {{0, 1000}, {-1020, 20}}, Axes -> False, Frame -> {{True, False}, {True, False}}, FrameLabel -> {"ticks", "first changed column"},
 Epilog -> (Text[Style[#3, 12, GrayLevel[0.2]], {1012, Last[#4]}, {-1, 0}] & @@@ curves), PlotRangeClipping -> False, ImagePadding -> {{60, 150}, {45, 10}}, ImageSize -> 800]
```

## Spatial periods 7 and 11

The orange line stands still. **For every multiple of 7 and for every multiple of 11 there is a row that never runs into the checkerboard, and yet two of its columns repeat after one cell is flipped** (`seven_eleven`).

The two rows are 0111000, which turns into a shift of 1000000, and 00101011101. In each of them we flip the cell at column 0. Then no column up to $-5$ in the first row, and up to $-2$ in the second, ever changes from its undisturbed history. The next cell runs both for 2,000 ticks and returns the least and the greatest position of the first changed column.

```wl
MinMax[first[#, 2000]] & /@ {{0, 1, 1, 1, 0, 0, 0}, {0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1}}
```

The proof for all ticks follows windows once more, now from the changed row itself. Next to column $-5$ we keep all windows of 13 cells, and next to column $-2$ all windows of 20 cells. After 17 ticks the first list closes. Eight ticks later it contains no new window. The second list closes after 22 ticks, and the same holds 17 ticks later. None of the windows ever changes the column beside it.
For 1000000 a front that stands still was known from our `Rule30EtherEdgeZero`.

## Any starting row

Two statements hold for every row of the whole line.

* The repeating columns are none, a single one, all up to some column, or all (`repeating_columns`).
* Two columns repeat exactly when, from some tick on, a whole half-line is the history of a row that is periodic in space (`two_repeat_iff`).

## What is not claimed

Nothing here excludes a single repeating column. Problems 1, 2 and 3 stay open.

Spatial periods 9 and 12 are open as well. The grey lines in the plot belong to the two rows that we could not decide there. A solver found cells to the east that keep the first changed cell from moving west for 40 to 80 ticks, from most of its starting places. So no search through short windows has ended.
We expect the same result as at 8 and 10. We ran 6,120 finite changes for 6,000 ticks on these two rows and on the undecided 1010000 and 10100000000 at spatial periods 7 and 11. All of them went west. This is a measurement and not a proof.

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
