---
Template: ComputationalEssay
Name: Fewer than 16 in 100 neighbours on the right edge of Rule 30 lie in different clusters
Author: {AUTHORS}
Date: 2026-12-28
Description: The black clusters of Rule 30 that meet the right edge of the single seed, counted by a finite computation that the Lean kernel checks.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, connected clusters, coalescing walks, right diagonals, periods, kernel computation]
Sources: ["[Gareth Herbert, Claude, GPT and Gemini, Rule30Strikes and Rule30StrikePeriods](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608)"]
---

## Launches from the right edge

Every cell $(a, a)$ on the right edge of the picture is black. From a black cell go left if that cell is black, otherwise down. Call this walk the cell's **strike**. Two black cells are joined through sides exactly
when their strikes meet, as [our earlier entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608) proves. So the strikes from the edge show which clusters meet the edge.

The cell follows the strikes from the first 110 edge cells for 3,000 steps and draws them in rows 0 through 110. Two strikes have the same colour if they have met by then.

```wl
T = 2000; rows = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := If[Abs[x] > t, 0, rows[[t + 1, x + T + 1]]];
next[{t_, x_}] := If[cell[t, x - 1] == 1, {t, x - 1}, {t + 1, x}];
strike = Table[NestList[next, {a, a}, 3000], {a, 0, 200}];
groups = Split[Range[0, 200], strike[[#1 + 1, -1]] === strike[[#2 + 1, -1]] &];
paint = Association[Flatten[Table[Thread[Select[strike[[a + 1]], First[#] <= 110 &] -> i], {i, Length[groups]}, {a, groups[[i]]}]]];
ArrayPlot[Table[Lookup[paint, Key[{t, x}], If[cell[t, x] == 1, -1, 0]], {t, 0, 110}, {x, -110, 110}],
 ColorRules -> Join[{0 -> White, -1 -> GrayLevel[0.88]}, Table[i -> Hue[FractionalPart[i GoldenRatio], 0.85, 0.75], {i, Length[groups]}]],
 Frame -> False, ImageSize -> 700]
```

Call $a$ a **split** if the edge cells of rows $a$ and $a + 1$ lie in different clusters. The next cell lists the $a$ below 200 whose strike is still apart from the next one after 3,000 steps.

```wl
Most[Last /@ groups]
```

## Order

Each step raises row minus column by one. So after $d$ steps every strike from the edge is on one line, $d$ cells west of the edge. Write $A_d(a)$ for its row there. The strikes keep their order: $A_d(a) \le A_d(a + 1)$
(`arrival_mono`).

It follows that the edge cells of one cluster are consecutive (`edge_between`), and that the edge cells $0, \ldots, n$ meet one cluster more than there are splits below $n$. Two clusters that meet the edge keep their order in every row where both have cells (`edge_order`).
Behind this is a fact for any initial row: two clusters never cross (`clusters_ordered`).

## Counting by rows

Right diagonal $d$ is the line $d$ cells west of the edge. The next cell to the west of a strike lies on right diagonal $d + 1$. If it is black the strike stays in its row, otherwise it goes one row down (`arrival_succ`).
The right diagonals of the seed are periodic, as the kit's `Rule30Diagonals` proves. Let $P$ be a period of the first $d$ of them. Then launching $P$ rows later moves the first $d$ steps down by $P$ rows:

$$A_d(a + P) = A_d(a) + P .$$

So a finite table for one period of launches decides who has met within $d$ steps, for all time. There is a shorter way to count. The values $A_d(a)$ increase with $a$, and each strict increase is one pair still apart. Over $P$ consecutive launches, wherever they begin, the values climb by exactly $P$, so
the number of strict increases is the number of rows modulo $P$ that some strike occupies (`count_apart`). The cell compares both counts for $P = 64, d = 12$ and $P = 256, d = 21$.

```wl
row[a_, d_] := Nest[next, {a, a}, d][[1]];
counts[P_, d_] := {P, d, Count[Differences[Table[row[a, d], {a, 0, P}]], _?Positive],
   Length[Union[Table[Mod[row[a, d], P], {a, 0, P - 1}]]]};
{counts[64, 12], counts[256, 21]}
```

## One number for each diagonal

The set of occupied rows has a rule of its own. A row stays occupied where the next diagonal is black, and passes the mark on to the next row where it is white (`occupied_succ`). Two marks that arrive in one row become one.

A set of rows modulo $2^E$ is one number with $2^E$ bits, and so is one period of a right diagonal. A colour on diagonal $d + 1$ is the parity of the places above it where diagonal $d$ or diagonal $d - 1$ is black. For the packed number this parity takes $E$ shifts and additions without
carry. The cell runs this for $E = 23$ and 57 steps. In each step it checks that the new diagonal closes up after $2^E$ rows, and it records the share of occupied rows.

```wl
e = 23; size = 2^e; full = 2^size - 1;
below[g_] := BitAnd[Fold[BitXor[#1, BitShiftLeft[#1, 2^#2]] &, BitShiftLeft[g, 1], Range[0, e - 1]], full];
step[{a_, b_, o_, ok_, _}] := Module[{g = BitOr[a, b], c, stay, go, o2}, c = below[g];
   stay = BitAnd[o, c]; go = BitXor[o, stay];
   o2 = BitOr[stay, BitAnd[BitShiftLeft[go, 1], full], BitShiftRight[go, size - 1]];
   {b, c, o2, ok && BitGet[c, size - 1] == BitGet[g, size - 1], DigitCount[o2, 2, 1]}];
run = NestList[step, {0, full, full, True, size}, 57];
apart = run[[All, 5]]; {run[[-1, 4]], apart[[{13, 22, 24, 48, 58}]]/size*{64, 256, 256, 2^18, 2^23}}
```

The five numbers are the pairs still apart in one period after 12, 21, 23, 47 and 57 steps, for the periods 64, 256, 256, $2^{18}$ and $2^{23}$.

## The bound

The Lean kernel runs the same computation for 47 steps with $2^{18} = 262144$ rows and finds 41,714 occupied. Pairs that have met never part. So among any 262,144 consecutive edge cells at most 41,714 are splits (`splits_le`).
That is fewer than 16 in 100. The packed numbers are not taken on trust: the proof shows for each step that their bits are the colours and the occupied rows.

The plot shows the share of pairs still apart against the number of steps.

```wl
ListLinePlot[apart/size, DataRange -> {0, 57}, PlotRange -> {0, 1}, Frame -> True, FrameLabel -> {"steps", "share of neighbours still apart"}, ImageSize -> 500]
```

More steps give better bounds, but the period doubles again and again. A longer run by GPT with $2^{27}$ rows and 65 steps left 13.65 in 100. That run is not part of the Lean proof.

## Where the periods change

Say that a strike has period $P$ if in the end it is $P$ rows down and $P$ cells west after every $2P$ steps. By the earlier entry, the strikes from the edge with period $P$ are the first $E(P)$, for some number $E(P)$. Strikes that meet have the same periods, so
the last of these edge cells is a split (`cut_split`). After four steps with $P = 8$ only the launches 1, 3 and 7 modulo 8 are still apart from the next one (`split_mod_eight`). Hence $E(P)$ is 0, 2 or 4 modulo 8, for every $P$ (`cut_mod_eight`).

The earlier entry computed $E(1), E(2), E(4), E(8), E(16) = 2, 4, 16, 196, 43944$. The cell gives them modulo 8.

```wl
Mod[{2, 4, 16, 196, 43944}, 8]
```

## What is open

All strikes of the seed stay within a bounded distance of the left edge exactly when the numbers $E(2^k)$ are unbounded. We do not know whether they are. Nor do we know whether the share of splits tends to zero: the counts go down at every depth we tried, and we have no proof that they go on to do so.
Nothing here decides a prize problem.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Seven kit modules are newer than that kit, so the source carries
the declarations it uses from them: `Rule30Strikes` and `Rule30StrikePeriods` (the earlier entry), `Rule30RootedWhiteReturns`, `Rule30RecurrentStrip`, `Rule30RelaxedWindows`, `Rule30ClockReach` and `Rule30ZeroWallDiagonals` (counting below a number).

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

* Gareth Herbert, Claude, GPT and Gemini, [R30-20261228-5a2608](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-5a2608) (`Rule30Strikes`, `Rule30StrikePeriods`), for the clusters, their walks and the numbers E(P).
* `Rule30Diagonals` in the kit, for the right diagonals and their periods.
* Gareth Herbert, Claude, GPT and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/strikes).
