---
Template: ComputationalEssay
Name: The checkerboard of Rule 30 advances four cells a tick, or at most two on average
Author: {AUTHORS}
Date: 2027-01-01
Description: Where a row of Rule 30 is a checkerboard to the left, the checkerboard grows to the right. It gains four cells at every tick, or from some tick on at most two on average.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, checkerboard, front speed, periodic background]
Sources: ["[Rule30CheckerboardLock in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)", "[Rule30CheckerboardDynamics in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardDynamics.lean)", "[Rule30CheckerboardPerturbationCones in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardPerturbationCones.lean)"]
---

## A row that stays, and its front

Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$. Besides the white row, only one row stays as it is, up to a shift by one cell. It repeats white, black for ever. We call it the **checkerboard** and put its black cells at the odd positions.

Now take a row that is the checkerboard to the left, with anything to the right. Read it in pairs of cells, each starting at an even position. The **front** is the first pair that is not white, black.
Everything to the left of the front stays as it is. So a front only moves to the right, and in one tick it moves 0, 2 or 4 cells.

The pictures show three such rows for 46 ticks, with time running down. The checkerboard behind the front is drawn in blue.

```wl
board[a_, b_] := Mod[Range[a, b], 2];
front[y_] := 2 LengthWhile[Partition[y, 2], # === {0, 1} &];
run[row_, t_, {a_, b_}] := CellularAutomaton[30, {row, {0, 1}}, {t, {a, b}}];
(* {a, y}: the cells y from the even position a on, and the checkerboard on both sides of them *)
change[p_] := With[{b = 2 Quotient[Max[p], 2] + 1}, {0, BitXor[board[0, b], Boole[MemberQ[p, #]] & /@ Range[0, b]]}];
past[{a_, y_}] := {a - 4, Reverse[First /@ FoldList[{BitXor[#2, BitOr @@ #1], First[#1]} &, {1, 0}, Reverse[Join[{1, 0, 1}, y]]]]};
atBound = IntegerDigits[FromDigits["1000111011010000111111101110010010000110011000110001100100111101100101100101000111111010100001000011010101010111", 2], 2, 112];
SeedRandom[30];
samples = {"starts locked" -> Last[Nest[past, change[{0}], 24]], "starts unlocked, at the bound" -> atBound, "random cells to the right" -> RandomInteger[1, 200]};
panel[name_ -> row_] := With[{o = front[row]}, ArrayPlot[
   With[{f = front[#]}, Join[2 Take[#, f], Drop[#, f]]] & /@ run[row, 46, {o - 8, o + 121}], PlotLabel -> name, Mesh -> False,
   ColorRules -> {0 -> White, 1 -> GrayLevel[0.25], 2 -> RGBColor["#8bbcf0"]}, Background -> White, ImageSize -> 370]];
GraphicsRow[panel /@ samples, ImageSize -> 1140]
```

`Rule30CheckerboardLock` by Trevor Cappallo with Claude explains the first picture. A front is **locked** if the ten cells from the front on read 1000111100 or 1000111010. A locked front was locked at every earlier tick, and it moved four cells at each of them.
A lock can end, as it does here after 15 ticks. Once a front is unlocked, it stays unlocked.

How fast can an unlocked front move? `Rule30CheckerboardDynamics` by G.P.J.W. Quint with Gemini shows that three moves of four cells in a row need a lock. So an unlocked front moves at most ten cells in any three ticks. In the long run it is slower than that.

## Four cells a tick, or at most two on average

**A front that starts unlocked moves at most $2t+4$ cells in $t$ ticks**, for every $t$ and whatever stands to its right (`unlocked_front`).

This leaves two ways for a front to move (`two_speeds`). It can be locked for ever and move four cells at every tick. Or it is locked for $s$ ticks, where $s$ may be 0, and then moves at most $2t+4$ cells in any $t$ ticks. No average speed between two and four can last.

The same bound is a test for the lock. If a front has moved $2t+6$ cells or more after $t$ ticks, it was locked at the start (`lock_of_cleared`). So it was locked at every earlier tick as well, and moved four cells at each. For $t=3$ this is Quint's theorem.

For short times we can test all rows. Only the first $3t+6$ cells from the front matter to this question, and for $t=1$ the first ten, since a lock has ten cells. The next cell stores each of them as a truth table over all rows of this length, runs the rule on the tables, and finds the farthest that an unlocked front gets.

```wl
locks = {{1, 0, 0, 0, 1, 1, 1, 1, 0, 0}, {1, 0, 0, 0, 1, 1, 1, 0, 1, 0}};
farthest[t_] := Module[{n = Max[3 t + 6, 10], all, x, no, ok, d = 0},
   all = 2^2^n - 1; no[u_] := all - u;
   x = Table[all 2^2^i/(2^2^i + 1), {i, 0, n - 1}];
   ok = BitAnd[no[BitAnd[no[x[[1]]], x[[2]]]],
     no[BitOr @@ Table[BitAnd @@ MapThread[If[#2 == 1, #1, no[#1]] &, {x[[;; 10]], w}], {w, locks}]]];
   Do[x = Table[BitXor[If[i == 1, all, x[[i - 1]]], BitOr[x[[i]], x[[i + 1]]]], {i, Length[x] - 1}], {t}];
   While[2 d + 2 <= Length[x] && (ok = BitAnd[ok, no[x[[2 d + 1]]], x[[2 d + 2]]]) != 0, d++]; 2 d];
TableForm[Table[{t, farthest[t], 2 t + 4, 4 t}, {t, 6}], TableHeadings -> {None, {"ticks", "farthest", "2t + 4", "4t"}}]
```

## A row that keeps reaching the bound

The row in the middle picture is a finite change of the checkerboard. It was found with a SAT solver. Its front is $2t+4$ cells from the start at $t = 2, 6, 10, \dots, 42$ (`attained`).

```wl
TableForm[Transpose[Table[{t, front[Last[run[atBound, t, {0, 199}]]], 2 t + 4}, {t, 2, 46, 4}]], TableHeadings -> {{"ticks", "cells moved", "2t + 4"}, None}]
```

## Why it is true

A front moves four cells exactly when its row begins 10001. Two such moves in a row need a lock or the word 1000111011. A front that rests and then shows 1000111011 stood on 0000010001.

So we give a front a credit that depends on its first ten cells. It is 4 for 1000111011, 2 for every other word that begins 10001, 2 for 0000010001, and 0 for all other words. Then at every tick of an unlocked front, the cells moved plus the credit afterwards are at most 2 plus the credit before.
Added up over $t$ ticks, the front moves at most $2t$ cells plus its credit at the start, which is at most 4.

One tick depends on the first 15 cells from the front. There are 24,512 words of 15 cells that do not begin with white, black or with a lock. The next cell checks them all. It returns their number, the least that is left over, and how often nothing is left. In Lean the check is split into three smaller tables.

```wl
credit[w_] := Which[Take[w, 10] === {1, 0, 0, 0, 1, 1, 1, 0, 1, 1}, 4, Take[w, 5] === {1, 0, 0, 0, 1}, 2, Take[w, 10] === {0, 0, 0, 0, 0, 1, 0, 0, 0, 1}, 2, True, 0];
next[w_] := With[{v = Prepend[w, 1]}, BitXor[v[[;; -3]], BitOr[v[[2 ;; -2]], v[[3 ;;]]]]];
words = Select[Tuples[{0, 1}, 15], Take[#, 2] =!= {0, 1} && ! MemberQ[locks, Take[#, 10]] &];
left = With[{z = next[#]}, With[{j = Min[4, front[z]]}, 2 + credit[#] - j - credit[Drop[z, j]]]] & /@ words;
{Length[words], Min[left], Count[left, 0]}
```

## Beside a black column

The argument uses only one cell to the left of the front, and that cell is black. So the bound holds beside every column for as long as the column stays black (`beside_black`). Here we count the cells in the pairs white, black that follow the column to the right.

This applies to the pattern of a single black cell. The next cell takes its rows from tick 0 to tick 600, and every column, starting tick $s$ and number of ticks $t$ such that the column is black from tick $s$ to tick $s+t-1$, where $s+t$ is at most 600. It counts these cases, and those in which the pairs gain more than $2t+4$ cells from tick $s$ to tick $s+t$. In each of these few cases a locked word stood at the front when the count began. The last number is 0. It says that no column in these rows stays black for more than 40 ticks.

```wl
cells = Transpose[CellularAutomaton[30, {{1}, 0}, 600]];
pairs = ConstantArray[0, Dimensions[cells] + {2, 0}];
Do[pairs[[c]] = (1 - cells[[c + 1]]) cells[[c + 2]] (2 + pairs[[c + 2]]), {c, Length[cells] - 2, 1, -1}];
pairs = Drop[pairs, -2];
{black, cases, above} = {cells, 0, {}};
Do[black = black[[All, ;; -2]]; cases += Total[black, 2];
   above = Join[above, Position[black (pairs[[All, t + 1 ;;]] - pairs[[All, ;; -t - 1]] - 2 t - 4), _?Positive]];
   black = black cells[[All, t + 1 ;;]], {t, 40}];
{cases, Length[above], Tally[cells[[#1 + pairs[[#1, #2]] + Range[10], #2]] & @@@ above], Total[black, 2]}
```

## Looking back

Now change some cells of the checkerboard, at least one and finitely many. Cappallo proved that this row has exactly one past, and that every row of the past is again a finite change of the checkerboard.
In every known case some row of the past is locked, and then so is every row before it. We say that the past **enters the lock**. Cappallo also checked this for all changes up to 37 cells wide. Whether it always happens is open.

The speed bound gives a test. Let the front of the changed row be at $p$. Its past enters the lock exactly when, at some tick $t$ back, it is off the checkerboard more than $2t+4$ cells to the left of $p$ (`enters_iff_outruns`).
An unlocked front would be too slow to come from there. A locked front gains four cells on each tick back, so it does get that far.

In the picture the cells 1 and 13 are changed. Time runs upwards into the past, and dark cells are off the checkerboard. The orange line is $2t+4$ cells to the left of the front. The past is locked from 19 ticks back, and beyond the line from 22 ticks back.

```wl
chain = NestList[past, change[{1, 13}], 40];
off[{a_, y_}] := BitXor[Take[Join[board[-136, a - 1], y, board[a + Length[y], 40]], 157], board[-136, 20]];
ArrayPlot[off /@ Reverse[chain], ColorRules -> {0 -> White, 1 -> GrayLevel[0.25]}, Mesh -> False, Background -> White, LabelStyle -> GrayLevel[0.2],
 FrameLabel -> {"ticks back", "cell"}, FrameTicks -> {{{41 - #, #} & /@ {0, 10, 19, 30, 40}, None}, {{# + 137, #} & /@ {-120, -80, -40, 0}, None}},
 Epilog -> {RGBColor["#f47230"], AbsoluteThickness[2], Line[Table[{132 - 2 t, t + 1/2}, {t, 0, 40}]]}, ImageSize -> 760]
```

## One time for both directions

Fix a number $k$. Suppose that every change of at most $k$ cells is locked by $T$ ticks back. Then look forward, at any row that starts without a lock. From tick $T$ on, more than $k$ of the first $k(3T+2)+2$ cells from its front are off the checkerboard, whatever stands beyond them (`growth_of_deadline`). The converse holds with the same $T$ and for a window of any size (`deadline_of_growth`).

If every change of at most $k$ cells enters the lock, then one $T$ serves them all (`exists_deadline`). So the open question can be asked forwards (`all_enter_iff`). **Every finite change of the checkerboard enters the lock if and only if, for every $k$, there are a time and a window such that a front that has been unlocked for this time has more than $k$ cells off the checkerboard in this window.**

For two cells the least $T$ is 19. This is a theorem of Krzysztof Woś in the kit's `Rule30CheckerboardPerturbationCones`, and the cells 1 and 13 need all 19 ticks. It follows that from tick 19 on, a front that starts unlocked at $p$ has at least three cells off the checkerboard among the first $2t+124$ from $p$ (`three_off`).

The plot shows when two changed cells lock, for every distance up to 40. From distance 13 on, or 16 if the first cell is odd, the second cell no longer matters. Woś proved this in `Rule30CheckerboardSeparatedLists`.

```wl
lockedQ[{_, y_}] := With[{q = front[y]}, MemberQ[locks, Take[Join[y, board[0, 11]], {q + 1, q + 10}]]];
entry[p_] := LengthWhile[NestList[past, change[p], 100], ! lockedQ[#] &];
ListPlot[Table[{d, entry[{s, s + d}]}, {s, 0, 1}, {d, 40}], PlotMarkers -> {"\[FilledCircle]", "\[FilledDiamond]"}, PlotStyle -> {RGBColor["#257de0"], RGBColor["#f47230"]},
 PlotRange -> {{0, 41}, {0, 20}}, Axes -> False, Frame -> {{True, False}, {True, False}}, FrameLabel -> {"distance between the two cells", "ticks back to the lock"},
 PlotLegends -> {"first cell even", "first cell odd"}, ImageSize -> 520]
```

For at most 1, 2, 3, 4 and 5 changed cells the least times are 11, 19, 38, 66 and 93. The last three come from an exhaustive search, done by two programs, and are not proved in Lean. The next cell replays one worst case for each.

```wl
entry /@ {{1}, {1, 13}, {1, 3, 8}, {1, 10, 39, 61}, {1, 8, 17, 54, 135}}
```

## Rows that return

Could a row between two checkerboards, in equal or in opposite phase, come back to itself after some ticks, perhaps moved sideways? The kit's `Rule30SuperluminalWaves` and `Rule30WallLocking` leave one possibility. Such a row would have to move right by one cell a tick.

It could not be locked at any time, because a lock asks for four cells a tick. So if every finite change enters the lock, then no such row exists except the checkerboard itself (`no_return`). For opposite phases the proof places two copies of the row side by side. Together they are a finite change.

Without that assumption we only have a computation. Take a row that agrees with a checkerboard far to the right but differs from it somewhere, with anything to the left. Suppose that after $P$ ticks, with $P \ge 1$, it is the same row moved $P$ cells to the right. Then 256 divides $P$. The checkerboard itself is no such row. It returns like this for $P=2$. We searched for the powers of two up to 128, as in the kit's `Rule30EtherExpansion`, which also proves that odd factors can be dropped from $P$.

## How sharp the bound is

We do not know the largest speed that an unlocked front can keep up. A SAT solver gave the farthest that a front can get from an unlocked start. The plot shows it with $2t$ subtracted, and the orange line is the bound.

```wl
most = Join[Transpose[{Range[50], {4, 8, 8, 10, 12, 16, 16, 18, 20, 24, 24, 26, 28, 32, 32, 34, 36, 40, 40, 42, 44, 48, 48, 50, 52,
      56, 56, 58, 60, 64, 64, 66, 68, 72, 72, 74, 76, 80, 80, 82, 84, 88, 88, 90, 92, 94, 94, 98, 100, 102}}],
   {{52, 104}, {56, 112}, {60, 118}, {64, 126}, {68, 134}, {72, 140}}];
ListPlot[{#1, #2 - 2 #1} & @@@ most, PlotStyle -> Directive[RGBColor["#257de0"], AbsolutePointSize[6]], PlotRange -> {{0, 74}, {-5, 5}}, Axes -> False,
 Frame -> {{True, False}, {True, False}}, FrameTicks -> {{{-4, -2, 0, 2, 4}, None}, {Range[0, 70, 10], None}}, FrameLabel -> {"ticks t", "most cells moved, minus 2t"},
 Prolog -> {RGBColor["#f47230"], AbsoluteThickness[2], Line[{{0, 4}, {74, 4}}]}, AspectRatio -> 1/3, ImageSize -> 620]
```

The bound is reached at every fourth tick from 2 to 42, and at no later tick that we computed. The following is computed too and not proved in Lean.

* In 72 ticks an unlocked front moves at most 140 cells.
* An unlocked front is at each tick again an unlocked start. So its speed in the long run is at most $140/72$, a little under 1.95.
* This loss shows late. Take a credit as above, with one inequality for each tick of an unlocked front. If it depends on the first 38 cells or fewer, it cannot prove a long-run speed below two. With 39 cells it can.

A right side that repeats allows at most one cell a tick in the long run. This has a short proof. Let the row repeat every $d$ cells from the position $a$ on. Then at tick $t$ it still repeats every $d$ cells from $a+t$ on, because what stands to the left of $a$ reaches only one cell further at each tick. Let $i$ be the first cell off the checkerboard at tick $t$. It is also the first cell that equals its left neighbour. If $i$ were greater than $a+t+d$, the cells $i-1-d$ and $i-d$ would be two equal neighbours as well, further to the left. So the front at tick $t$ is at most at $a+t+d$, locked or not. The row with white cells from 0 on attains one cell a tick, since every two ticks it moves two cells to the right. The research record has a Lean proof, which is not part of this submission. We know no right side of any kind that keeps up a greater speed without a lock.

On the slow side, the kit's `Rule30WallPotential` shows that every front moves at least $13/54$ of a cell a tick on average.

## What is not claimed

Nothing here concerns the centre column, and Problems 1, 2 and 3 stay open.

It is open whether the past of every finite change enters the lock. `all_enter_iff` restates this question, and `no_return` assumes the answer yes.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. The modules of Cappallo and Woś are newer than that kit. So the source carries the 122 declarations that we use from them, unchanged and under their authors' names. The parts `Rule30CheckerboardFronts` and `Rule30CheckerboardLockEntry` are new.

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

* Trevor Cappallo with Claude, [Rule30CheckerboardLock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean), [R30-20261130-e667e1](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-e667e1): locked fronts and unique pasts. One lemma comes from [Rule30TwoColumnNotRegular](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30TwoColumnNotRegular.lean), [R30-20261210-baa240](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261210-baa240).
* G.P.J.W. Quint with Gemini, [Rule30CheckerboardDynamics](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardDynamics.lean), [R30-20261202-9d12d9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-9d12d9): three moves of four cells need a lock, and no finite change is periodic in place.
* Krzysztof Woś with Gemini, [Rule30CheckerboardPerturbationCones](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardPerturbationCones.lean) and [Rule30CheckerboardSeparatedLists](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30CheckerboardSeparatedLists.lean): screening by a clean stretch, and the exact times for one cell, two cells and cells far apart.
* Trevor Cappallo with Claude, [Rule30SuperluminalWaves](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SuperluminalWaves.lean), and Mateo Molina with Gemini, Claude and GPT, [Rule30EtherExpansion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EtherExpansion.lean) and [Rule30WallLocking](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WallLocking.lean): rows that return.
* jangsa with Codex, and Harry Wade with Codex, [Rule30WallPotential](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean): the lower bound for the speed.
* M. Rasolonjanahary and B. Vasiev, [Formation of morphogenetic patterns in cellular automata](https://arxiv.org/abs/2002.06112), 2020: an informal argument that the checkerboard gains at least two cells in nine ticks, and examples of faster fronts.
* Gareth Herbert, GPT, Claude and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/growing-ring/fronts) with the programs behind the computed statements.
