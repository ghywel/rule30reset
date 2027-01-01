---
Template: ComputationalEssay
Name: When two neighbouring columns of Rule 30 repeat after fewer than 36 ticks, and why beside a wall they cannot
Author: {AUTHORS}
Date: 2027-01-01
Description: If two neighbouring Rule 30 columns beside a black diagonal repeat together after fewer than 36 ticks, the history is one tile from its first tick on, or this tile as far as one moving cell. Beside a constant wall 36 is the least number of ticks.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodic columns, boundary conditions]
Sources: ["[Rule30Jen in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Jen.lean)", "[Rule30WhiteDiagonalSearch in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WhiteDiagonalSearch.lean)", "[Rule30DrivenLeft in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean)"]
---

## Two columns that repeat together

Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$. Problem 1 asks whether the centre column of a single black cell ever becomes periodic. Erica Jen proved that two columns of this history cannot both do so. The proof uses the white outside.

What happens if something else stands outside? The western edge of a finite row is a black diagonal that moves west by one cell a tick. We keep this diagonal and allow anything to the west of it. A single column still never becomes constant (`never_constant`). But two neighbouring columns can now repeat together. We ask when they can do so after fewer than 36 ticks, and the answer is complete.

## The pattern takes over

Take the word

1001111110000011000101101100

of 28 letters and write it into a row again and again, from east to west. In the next row it stands six cells farther east. This history is the **tile**. All its columns repeat after 14 ticks. Of the diagonals that move west one cell a tick, every seventh is black. We call a cell **right** if it is the cell of the tile, and wrong if it is not.

Now take any Rule 30 history of the whole line. Let some diagonal that moves west one cell a tick be black from some tick on. Let two neighbouring columns repeat together after fewer than 36 ticks, from some tick on. **Then the history is the tile from the first tick on, or it is the tile up to a first wrong cell in every row. This cell moves east by six cells every tick, or by three and nine cells in turn** (`short_iff`).

Conversely, every history of this form has such a diagonal and such a pair. Each of the three motions occurs, six every tick, three then nine, and nine then three (`motions_exist`).

The pictures show the three motions. Time runs down, and east is on the right-hand side. Grey is the tile, orange the first wrong cell, and blue the rest of the row. For each picture we take a late row that is right up to the orange cell and random after it. Then we go back 50 ticks. A row is fixed by the next row and two cells at its eastern end, and these two are chosen at random.

```wl
word = {1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0};
tile[t_, i_] := word[[Mod[14 - i + 6 t, 28] + 1]];
before[row_, free_] := Append[Reverse[First /@ FoldList[{BitXor[#2, BitOr @@ #1], First[#1]} &, free, Reverse[row]]], Last[free]];
history[place_, n_] := Module[{d = 6 n + place, rows},
   rows = NestList[before[#, RandomInteger[1, 2]] &, Join[Table[tile[n, i], {i, -40, d - 1}], {1 - tile[n, d]}, RandomInteger[1, 120]], n];
   Reverse[MapIndexed[Take[#1, place + 20 + First[#2] + {0, 120}] &, rows]]];
panel[name_ -> place_] := Module[{h = history[place, 50][[;; 17]], first},
   first = First[FirstPosition[#, 1]] & /@ BitXor[h, Table[tile[t, i], {t, 0, 16}, {i, place - 20, place + 100}]];
   ArrayPlot[MapIndexed[Which[#2[[2]] < first[[#2[[1]]]], #1, #2[[2]] == first[[#2[[1]]]], 4, True, #1 + 2] &, h, {2}],
    ColorRules -> {0 -> White, 1 -> GrayLevel[0.55], 2 -> RGBColor["#dcebfb"], 3 -> RGBColor["#257de0"], 4 -> RGBColor["#f47230"]},
    PlotLabel -> Style[name, 13], Mesh -> False, ImageSize -> 1000]];
SeedRandom[8];
GraphicsColumn[panel /@ {"six cells every tick" -> 0, "three, then nine" -> 19, "nine, then three" -> 22}, ImageSize -> 1000, Spacings -> 8]
```

No signal moves faster than light here. The orange cell only marks how much of the row agrees with the tile. The whole row was there from the start.

The motion also gives the exact time. **Two neighbouring columns repeat from a tick on, with some common period, exactly when the row at that tick is right up to them** (`onset`). So they begin to repeat at the tick at which the orange cell has passed them.

If the first row is periodic from some cell on to the east, then there is no wrong cell at all (`periodic_right`). So a row that is white far to the east has no such pair, because it is not the tile.

## Beside a wall

Now put a wall at the eastern end. It is a column that may do anything for a while and then keeps one colour, black or white. To the west of it a row grows by one black cell a tick. The cell next to the black one is free in every row, and all cells between it and the wall obey the rule.

**Then no other column ever becomes constant. Two neighbouring columns, at any distance from the wall, repeat together after 36 ticks at the earliest** (`beside_wall`). The pair of the wall and its neighbour is included. So that neighbour alone cannot repeat earlier either.

This bound is reached. **Beside a wall of either colour there is such a row in which every column repeats after 36 ticks** (`wall_36`).

The pictures show these two rows for 108 ticks. The wall is the last column on the right. The free cells are white, black, white again and again.

```wl
add[wall_][{row_, t_}] := {Join[{{0, 1, 0}[[Mod[t, 3] + 1]]}, BitXor[#1, BitOr[#2, #3]] & @@@ Partition[Join[{1}, row, {wall}], 3, 1]], t + 1};
grow[wall_, start_, n_] := Join[{1}, First[#], {wall}] & /@ NestList[add[wall], {start, 0}, n];
starts = {1 -> {1, 0, 1, 1, 1, 1, 1, 0}, 0 -> {1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1}};
GraphicsRow[Table[ArrayPlot[PadLeft[#, 128, 2] & /@ grow[First[s], Last[s], 108], ColorRules -> {0 -> White, 1 -> GrayLevel[0.25], 2 -> RGBColor["#dcebfb"]},
   PlotLabel -> Style[If[First[s] == 1, "black wall", "white wall"], 13], FrameTicks -> {{{1, 0}, {37, 36}, {73, 72}, {109, 108}}, None}, Mesh -> False, ImageSize -> 480], {s, starts}], ImageSize -> 1000]
```

The next cell runs both rows for 200 ticks and finds the least period of each of the 99 columns next to the wall. It is 36 every time.

```wl
least[c_] := SelectFirst[Range[60], Drop[c, #] === Drop[c, -#] &];
Table[Union[Table[least[#[[-j]] & /@ Select[grow[First[s], Last[s], 200], Length[#] >= j &]], {j, 2, 100}]], {s, starts}]
```

With a white outside there would be no such row. Then no column beside a constant wall repeats at all, by `Rule30DrivenLeft` in the kit.

## Why fourteen

A cell is fixed by the two columns to the east of it. So if two neighbouring columns repeat after $p$ ticks, all columns to the west of them do. Then the diagonal $p$ places farther out reads what the black one reads $p$ ticks later. So it is black as well.

Let the diagonal next to the black one read the word $d$. Two neighbouring diagonals fix the next one farther out, so $d$ fixes them all. We need words $d$ for which the diagonal $p$ places out is black and the one after it reads $d$ again, $p$ letters on.

If $d$ has period one or two, this never happens, for any $p$ (`no_pair_of_two`). A white outside is of this kind. For $p < 36$ we search. Whether diagonal $p$ is black at a tick depends on a window of $p/2+1$ letters. One large number has a bit for each window, and shifts of this number show which windows can stand between long black stretches. Nothing is left for $p < 36$ except $p = 14$ and $p = 28$, where $d$ reads 1110 again and again.

The next cell computes the first diagonals for this word and lists the black ones, each with the diagonal after it. After 14 places the next diagonal must read 1110 from the fifteenth letter on. That is 1011, and it fits. After 7 places it must read 0111, and after 21 places 1101, and neither fits.

```wl
pairs = NestList[{Last[#], BitXor[RotateLeft[First[#]], BitOr @@ #]} &, {{1, 1, 1, 1}, {1, 1, 1, 0}}, 28];
Association[Table[If[First[pairs[[k + 1]]] === {1, 1, 1, 1}, k -> StringJoin[ToString /@ Last[pairs[[k + 1]]]], Nothing], {k, 0, 28}]]
```

These are the diagonals of the tile. So from the tick on at which the pair repeats, the row is right up to the pair. In Lean the row ends at some column in the east, and this column and its neighbour are left out of the claim (`pair_below_36`). On the whole line we can put the end as far east as we like.

## Why only these motions

If a row is right far to the west, so is the row before it. So every row, back to the first one, is right up to some cell. Now we count the cells from a cut that moves six cells a tick, with all cells to the west of the cut right in every row.

If the first cell after the cut is wrong in some row, it is wrong in the row before too, if there is one. This is the motion of six cells every tick.

Otherwise look at the 38 cells after the cut. The next row fixes them, except for two unknown cells at their eastern end. So with each row that comes after it, the row can read fewer words there. The next cell counts them for none to ten such rows. Each row fixes seven more cells until there are 38, and then the number of words only falls. With ten rows 14 words are left. Every row has ten rows after it, also the first one.

```wl
right = Table[tile[0, j], {j, -5, 27}];
parents[w_] := before[Join[right[[;; 5]], w], #] & /@ Tuples[{0, 1}, 2];
stage = NestList[Union[Select[Take[#, UpTo[38]] & /@ Flatten[parents /@ #, 1], First[#] == right[[6]] &]] &, {{}}, 10];
Length /@ stage
```

In these 14 words the first wrong cell stands 19 or 22 cells after the cut, or the first 28 cells are right. The next cell lists where it stands in the row before.

```wl
place[w_] := LengthWhile[Range[28], w[[#]] == right[[# + 5]] &];
Union[Flatten[Table[place[w] -> place[v], {w, Last[stage]}, {v, parents[w]}]]]
```

So the places 19 and 22 take turns while the cut moves six cells a tick. This gives steps of three and nine cells. If the first 28 cells are right, we move the cut 28 cells to the east and ask again. Either a wrong cell is found at last, or the whole row is the tile.

All three motions occur, because we can find a row before any given row. So for any number of ticks there is a history that keeps its motion for so long, and by compactness there is one that keeps it for ever.

## Why a wall allows no shorter period

Count the columns from the wall, which is column 0, to the west. Let two neighbouring columns repeat after fewer than 36 ticks. Then they and all columns to the west of them read the word of the tile, with the wall and column 1 as possible exceptions (`pair_below_36`). If two neighbouring columns read the word, the next one to the east must read it as well, after at most two ticks, since any other cell there would spoil one of the two (`next_column`). So the tile comes nearer to the wall, column after column, until it covers column 2.

Column 1 can still differ from the tile. But it does not fit between the tile and a wall of one colour. For each of the 28 positions of the word, for both colours of the wall and for both cells that column 1 can start with, eleven ticks give a contradiction.

## What is not claimed

* A single repeating column is not excluded. Nothing new is said about the single black cell, where Jen's theorem already excludes two repeating columns. Problems 1, 2 and 3 stay open.
* Pairs that repeat after 36 ticks or more are not classified. In a separate computer search the column next to a constant wall never repeated after 37 to 63 ticks. This search is not part of the Lean source.
* The patterns are not new. The columns of the tile read the words of period 14 that Mateus Vieira found beside an endless white diagonal. Far from the wall, the rows with period 36 are Vieira's tile of that period.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Some modules that we use are newer than that kit. The source carries the declarations that we need from them, unchanged and under their modules' names. The parts `Rule30LaneSearch`, `Rule30BlackDiagonal` and `Rule30ShortPairs` are new.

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

* Erica Jen, Global properties of cellular automata, *Journal of Statistical Physics* 43 (1986), 219–242, in the kit as [Rule30Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Jen.lean). [Rule30DrivenLeft](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DrivenLeft.lean) has the theorem beside a driven column.
* Mateus Felipe da Silveira Vieira with Claude, [Rule30WhiteDiagonalSearch](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WhiteDiagonalSearch.lean), [R30-20261229-aba7a7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-aba7a7) and [R30-20261229-a7e582](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-a7e582): a single repeating column beside an endless white diagonal, with the words of period 14. [R30-20261229-ee909c](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-ee909c): the tile of period 36.
* Mateo Molina with Claude and GPT, [Rule30ConstantWallComplexity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30ConstantWallComplexity.lean), [R30-20261208-5aedab](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-5aedab): the column beside a constant wall, for rows with a white outside.
* G.P.J.W. Quint with Gemini, [Rule30DistinctionHorizons](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30DistinctionHorizons.lean), [R30-20261205-83505b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261205-83505b): how agreement on two columns passes to the west.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/growing-ring/hearing/s74) with the first proof and the programs.
