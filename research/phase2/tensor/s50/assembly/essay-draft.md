---
Template: ComputationalEssay
Name: A centre word forces any row patch: vertical and horizontal universality coincide in Rule 30
Author: {AUTHORS}
Date: 2026-12-21
Description: A run of black readings at the centre, followed by the right bits, fixes a whole stretch of a later row, whatever the row started as. So the centre contains every word exactly when the rows contain every block.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, forcing words, universality, Lean 4]
Sources: ["[Rule 30 Prize Kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[Western words and the eight-tick shield](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-89a0f5)", "[The binary cube inside the cone](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261103-84a42c)", "[Inverse-tree synchronization](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-c14ca8)", "[Multi-strain healing and the speed 2/9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-907516)"]
---

## Reading down fixes a row

Start Rule 30 from any row of black (1) and white (0) cells. Each tick replaces a cell by its left neighbour XOR the OR of itself and its right neighbour. Call site 0 the centre, and its colours on successive ticks the readings.

Suppose we watch only the centre. Can a finite stretch of readings tell us a whole stretch of a later row, **whatever the row was**? It can. Fix a radius $j$ and put $K = 7\lceil j/2\rceil+2$. If the centre reads $K$ black ticks and then any $2j+1$ bits, the row $j$ ticks into those bits is fixed on the sites from $-j$ to $j$. Different bits give different patches, and every patch arises from some bits (`force`, `agree_iff`).

Both histories below read nine black ticks and then `01101` down the teal column. Their eastern halves were drawn at random, and their western halves are whatever produces those readings. The five cells in the orange frame agree. Around them the two histories differ.

```wl
pre[j_] := 7 Ceiling[j/2] + 2;
r30[l_, c_, r_] := BitXor[l, BitOr[c, r]];
(* the tick-0 row whose centre reads w and whose east starts with e; the west follows by left permutivity *)
row0[w_, e_] := Module[{n = Length[w], east, col = <|0 -> w|>},
  east = FoldList[Function[{s, t}, Table[r30[If[p == 1, w[[t + 1]], s[[p - 1]]], s[[p]], s[[p + 1]]],
       {p, Length[s] - 1}]], e, Range[0, n - 2]];
  Do[col[d] = Table[BitXor[col[d - 1][[t + 2]], BitOr[col[d - 1][[t + 1]],
       If[d == 1, east[[t + 1, 1]], col[d - 2][[t + 1]]]]], {t, 0, n - 1 - d}], {d, 1, n - 1}];
  Join[Reverse[Table[col[d][[1]], {d, 1, n - 1}]], {w[[1]]}, e]];
(* ticks 0 to n-1 on the sites -(n-1) to n-1, from a padded copy of that row *)
history[w_, e_] := Module[{n = Length[w], pad = 2 Length[w], ca},
  ca = CellularAutomaton[30, Join[RandomInteger[1, pad], row0[w, e], RandomInteger[1, pad]], n - 1];
  ca[[All, pad + 1 ;; pad + 2 n - 1]]];
patchPlot[h_, j_, k_] := With[{n = Length[h]}, ArrayPlot[h,
   ColorRules -> {1 -> GrayLevel[0.12], 0 -> White}, Mesh -> All, MeshStyle -> GrayLevel[0.82],
   Epilog -> {FaceForm[], EdgeForm[{AbsoluteThickness[2.5], RGBColor["#008B86"]}],
     Rectangle[{n - 1, 0}, {n, n - k}], EdgeForm[{AbsoluteThickness[3], RGBColor["#E98426"]}],
     Rectangle[{n - j - 1, n - k - j - 1}, {n + j, n - k - j}]}, ImageSize -> 300]];
SeedRandom[30];
j = 2; K = pre[j]; n = K + 2 j + 1;
w = Join[ConstantArray[1, K], {0, 1, 1, 0, 1}];
hs = Table[history[w, RandomInteger[1, n]], 2];
Column[{Row[patchPlot[#, j, K] & /@ hs, Spacer[24]],
  Map[#[[All, n]] == w &, hs], Map[#[[K + j + 1, n - j ;; n + j]] &, hs]}]
```

The first line under the pictures confirms that both centres read the word. The second gives the two patches.

## Thirty-two words, thirty-two patches

For radius 2 the black run has nine ticks and five free readings follow. The cell below tries all 32 choices of the five readings, each with forty random eastern halves. Every word gives a single patch, and the 32 patches are all different. This is a test of the theorem on samples. The proof is in Lean below.

```wl
SeedRandom[2];
blocks = Table[With[{ww = Join[ConstantArray[1, K], IntegerDigits[k, 2, 2 j + 1]]},
    Union[Table[history[ww, RandomInteger[1, n]][[K + j + 1, n - j ;; n + j]], 40]]],
   {k, 0, 2^(2 j + 1) - 1}];
{AllTrue[blocks, Length[#] == 1 &], Length[Union[Flatten[blocks, 1]]]}
```

## Why a black run helps

The rule is XOR on the left and OR on the right. A black cell therefore hides whatever lies to its right in the OR, and a run of black readings at the centre builds a wall east of it.

1. **The eight-tick shield.** If a site is black from tick $t$ to tick $t+7$, the site two east of it is black at tick $t+9$, and the site in between is the opposite of the ninth reading. This is a finite check on all rows of eleven cells. It is the shield of the kit's `Rule30WesternReferences`, and is the faster cousin of the nine-tick shield in `Rule30FiniteBlackRuns`.
2. **A moving edge** (`moving`). Apply the shield again and again. After $K$ black ticks at the centre, site $2q$ stays black from tick $9q$ until tick $K+2q-1$. The end of the black interval travels east one site per tick, at the speed of light.
3. **A fixed boundary** (`boundary`). For $K \ge 7m+2$ and $n < 2m$, the cell at site $n+1$ and tick $K+n$ is known, and its OR with the cell east of it is one. Just ahead of the light-speed diagonal from the end of the run, the OR term is therefore one, so the unknown cells beyond it no longer matter.

The cell below takes a black run of 16 ticks at the centre, with a random east and random readings after the run. It marks the cells that `moving` says are black, and checks them.

```wl
SeedRandom[16];
K16 = 16; n16 = K16 + 6;
h16 = history[Join[ConstantArray[1, K16], RandomInteger[1, n16 - K16]], RandomInteger[1, n16]];
edge = Select[Flatten[Table[{t, 2 q}, {q, 0, 4}, {t, 9 q, K16 + 2 q - 1}], 1], #[[1]] < n16 &];
{AllTrue[edge, h16[[#[[1]] + 1, n16 + #[[2]]]] == 1 &],
 ArrayPlot[h16, ColorRules -> {1 -> GrayLevel[0.12], 0 -> White}, Mesh -> All, MeshStyle -> GrayLevel[0.82],
  Epilog -> {RGBColor["#E98426"], Disk[{n16 + #[[2]] - 0.5, n16 - #[[1]] - 0.5}, 0.22] & /@ edge},
  ImageSize -> 360]}
```

## A triangle of fresh bits

Measure ticks from the end of the run and write $c(t)$ for the readings. East of the centre, inside the diagonal $0 \le i \le t$, the cell at site $i$ and tick $t$ is $c(t-i)$ XOR a function of earlier readings (`east`). The induction steps one tick at a time. The outermost new cell sees the boundary's OR, which is one. The next uses the boundary's known bit. The rest use cells already in the triangle.

West of the centre, left permutivity says $x(t,i) = x(t+1,i+1) \oplus \big(x(t,i+1) \lor x(t,i+2)\big)$. Filling column $-1$, then $-2$, and so on, the cell at site $-d$ and tick $t$ is $c(t+d)$ XOR a function of earlier readings (`west`).

So at tick $j$ the cell at site $p$ carries the fresh reading $c(j-p)$, for every $p$ from $-j$ to $j$. Read the row from right to left. Each cell reveals one new reading, given those before it. That is a triangular change of variables, and so a bijection between the $2j+1$ readings and the $2j+1$ cells (`cell_iff`, `agree_iff`). Choosing the readings one at a time, flipping a reading whenever its cell is wrong, gives the word for any target (`force`). The same triangular decoding appears in the kit's `Rule30ConeCube`, where fresh binary digits are read off staggered samples of the single-seed cone.

**How short can the run be?** For words of this shape, a computer search over all eastern halves gives the least black run for which the readings fix the patch. At radii 1 and 2 it is eight ticks, one fewer than $7\lceil j/2\rceil+2$. At radii 3 and 4 it is sixteen, exactly $7\lceil j/2\rceil+2$. With fifteen black ticks at radius 3, the readings no longer determine the patch. These figures come from a separate exhaustive program, not from Lean. An earlier version of the argument used the nine-tick shield to fix the eastern cells outright. It needed a word of $11j+1$ ticks. The word here has $7\lceil j/2\rceil+2j+3$.

## Vertical and horizontal universality

Call a history **vertically universal** if its centre contains every finite word. Call it **horizontally universal** if its rows contain every centred block. A word that forces a block shows that vertical implies horizontal. Conversely, the kit's `Rule30Realization` gives a row that produces any $n$ given readings, and those readings depend only on the cells within $n$ of the centre. A history whose rows contain that block of radius $n$ produces them too. So the two coincide for every history (`dense_iff`).

More follows. A forcing word can also prescribe the readings at any other site, for any number of ticks (`force_column`). So a centre containing every word gives every word at every site after every time (`late_word`), and every block in rows after every time (`late_patch`).

The comparison with the kit is close but different.

* `Rule30Realization` builds a row for each centre trace. Here one word acts on **all** rows that produce it.
* The `Genericity` module shows that rows with a disjunctive trace are generic, and that the trace carries the limit set of the single black cell onto the limit set of its centre. With `late_patch`, the single black cell's rows visit every block arbitrarily late exactly when its centre contains every word.
* `Rule30InverseTreeSync` finds horizontal words that synchronize earlier rows. The words here run down the centre and fix later rows.

## What is not claimed

We do not show that the centre of the single black cell contains every word. If it did, the centre would not be eventually periodic, and Problem 1 would follow. The theorem turns that open question into an equivalent one about rows. Nothing here bounds frequencies, and no period is excluded. The length $7\lceil j/2\rceil+2j+3$ is not claimed to be optimal over all words; the search above concerns black runs followed by free readings.

## The proof in Lean

The module imports `Rule30Prize` and `Rule30LightCone` and carries its own copy of the eight-tick shield, checked by `decide +kernel` on all rows of eleven cells. Its headline theorems use only `propext` and `Quot.sound`.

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
