---
Template: ComputationalEssay
Name: Rule 30 on a ring goes on losing states at the rate of the first tick
Author: {AUTHORS}
Date: 2027-01-02
Description: On a closed ring of cells Rule 30 loses states, because some rings are the successor of no ring. We count exactly how many the first tick loses, and prove that each later tick loses almost as many. This links two numbers that Wolfram published in 1986.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, rings, predecessors, Garden of Eden, loop lengths, random maps]
Sources: ["[Rule30PredecessorCounts in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30PredecessorCounts.lean)", "[Rule30SpatialPeriodLifting in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SpatialPeriodLifting.lean)", "[Wolfram 1986, Random Sequence Generation by Cellular Automata](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf)"]
---

## Two numbers from 1986

Close a row of $N$ cells into a ring. Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$, as on the line. A ring has only $2^N$ states, so from every start it runs into a loop. In 1986 Wolfram measured the longest loops and fitted $2^{0.61(N+1)}$ to them. The same paper counts predecessors, by a criterion of C. and R. Feynman. A ring with a run of 1, 4, 7, … black cells between two white ones has exactly one predecessor. The others have none or two, and there are about $\kappa^N$ of them, where $\kappa^3 = \kappa^2 + 2$. So $\kappa = 1.6956$ and $\kappa^N = 2^{0.762 N}$. The book *A New Kind of Science* has the two numbers side by side, with $2^{0.63 N}$ for the loops.

Do they belong together? A state without a predecessor is lost in the first tick, because the ring never comes back to it. For the loops it matters how many states are lost later. **We prove that the ring goes on losing states at the rate of the first tick.** With this rate, a simple model gives loops of about $2^{0.619 N}$ ticks, because $1 - 0.762/2 = 0.619$. That lies between the two fits.

The picture shows all rings of 11 cells. A ring and its rotations are one dot, and a line joins each dot to its successor. Blue dots are lost at some time, and the paler the blue, the earlier the tick. Orange dots lie on loops and are never lost.

```wl
step[n_, rule_ : 30][x_] := With[{m = 2^n - 1}, With[{w = BitAnd[BitOr[2 x, BitShiftRight[x, n - 1]], m], e = BitOr[BitShiftRight[x], BitAnd[2^(n - 1) x, m]]},
    BitXor[w, If[rule == 30, BitOr[x, e], e]]]];
turned[n_] := Module[{r = Range[0, 2^n - 1], c}, c = r; Do[r = BitXor[BitShiftRight[r], 2^(n - 1) BitAnd[r, 1]]; c = MapThread[Min, {c, r}], n - 1]; c];
{orange, blues} = {RGBColor["#f47230"], RGBColor /@ {"#b9d6f7", "#6fa8ea", "#257de0", "#0d57b0", "#06264d"}};
next = With[{c = turned[11]}, With[{v = Union[c]}, AssociationThread[v, c[[step[11][v] + 1]]]]];
there = NestWhileList[Union[Lookup[next, #]] &, Keys[next], UnsameQ, 2];
lostIn = Join @@ MapThread[AssociationThread[Complement[#1, #2], #3] &, {Most[there], Rest[there], Range[Length[there] - 1]}];
Graph[Keys[next], KeyValueMap[DirectedEdge, next], GraphLayout -> "SpringElectricalEmbedding", EdgeShapeFunction -> "Line", EdgeStyle -> GrayLevel[0.6],
 VertexSize -> {"Scaled", 0.008}, VertexStyle -> Join[Normal[Blend[blues, Min[1, (# - 1)/30]] & /@ lostIn], # -> orange & /@ Last[there]], ImageSize -> 900]
```

```wl
{Length[next], Take[Values[KeySort[Counts[Values[lostIn]]]], 8]}
```

There are 188 dots. The first tick loses 16 of them, the second 15 and the third 13.

## The first tick, exactly

Let $\mathrm{lost}(t, N)$ be the number of rings of $N$ cells that no ring of $N$ cells turns into in $t$ ticks. **The first tick loses exactly $(1 + p(N))/2$ rings, and one less if 3 divides $N$** (`lost_one`). Here $p(0), p(1), p(2) = 3, 1, 1$ and $p(N) = p(N-1) + 2\,p(N-3)$. So $p(N)$ is the sum of the $N$-th powers of the three roots of $x^3 = x^2 + 2$.

The catalogue had one relation. As many rings have no predecessor as have two, plus two if 3 divides $N$ (`Rule30PredecessorCounts`). What was missing is the number itself. To find it we count the ordered pairs of rings with the same successor. Go around both rings at once. Then such a pair is a closed walk of $N$ steps in a graph with 16 states, and the number of closed walks is the sum of the $N$-th powers of the eigenvalues.

```wl
f[a_, b_, c_] := BitXor[a, BitOr[b, c]]; s = Tuples[{0, 1}, 4];
pairs = Table[Boole[u[[{2, 4}]] == v[[{1, 3}]] && f[u[[1]], u[[2]], v[[2]]] == f[u[[3]], u[[4]], v[[4]]]], {u, s}, {v, s}];
Factor[CharacteristicPolynomial[pairs, x]]
```

The eigenvalue 2 counts the pairs of equal rings. The others give $1 + p(N)$ pairs of different rings, and with the relation above this is the number in the theorem. In Lean the recurrence is a finite check. The first row below is counted from the rule for $N = 1, \ldots, 18$, the second is the formula.

```wl
p[0] = 3; p[1] = p[2] = 1; p[n_] := p[n] = p[n - 1] + 2 p[n - 3];
after[n_, t_, rule_ : 30] := Length /@ NestList[Union[step[n, rule][#]] &, Range[0, 2^n - 1], t];
Grid[{Table[2^n - Last[after[n, 1]], {n, 18}], Table[(1 + p[n])/2 - Boole[Divisible[n, 3]], {n, 18}]}]
```

## Every tick

**No tick loses more rings than the first. For every $T$, each of the first $T + 1$ ticks loses at least the share $1 - (1 - 2^{-L})^{\lfloor N/L \rfloor}$ of what the first one loses, where $L = 2T + 9$** (`every_tick`).

So for a fixed tick this share tends to 1 exponentially fast when the ring grows. It still tends to 1 if $T = c \log_2 N$ with any fixed $c < 1/2$. In $t$ ticks a ring loses $t \cdot \mathrm{lost}(1, N)$ states, up to an error of the same kind (`total_loss`).

The next picture shows the true shares for the first 16 ticks, counted from the rule.

```wl
share[n_, rule_ : 30] := With[{d = -Differences[after[n, 16, rule]]}, N[d/First[d]]];
shares = {share[10], share[14], share[18], share[22], share[21, 90]};
ListLinePlot[shares, PlotStyle -> (Directive[AbsoluteThickness[2.2], #] & /@ Append[Take[blues, 4], orange]), PlotMarkers -> {"\[FilledCircle]", 9},
 PlotRange -> {{0.5, 19.5}, {-0.03, 1.05}}, Axes -> False, Frame -> {{True, False}, {True, False}}, FrameTicks -> {{{0, 0.25, 0.5, 0.75, 1}, None}, {Range[16], None}},
 FrameLabel -> {"tick", "rings lost in this tick / in the first tick"}, GridLines -> {None, {0.25, 0.5, 0.75, 1}}, GridLinesStyle -> GrayLevel[0.9],
 FrameStyle -> GrayLevel[0.35], LabelStyle -> Directive[FontFamily -> "Helvetica", FontSize -> 13, GrayLevel[0.2]], AspectRatio -> 0.5, ImageSize -> 820,
 Epilog -> MapThread[Text[Style[#2, 13, GrayLevel[0.2], FontFamily -> "Helvetica"], {16.3, Last[#1]}, {-1, 0}] &, {shares, {"10 cells", "14 cells", "18 cells", "22 cells", "Rule 90, 21 cells"}}]]
```

On a ring of 22 cells the second tick loses 99.7 percent of what the first one loses, and the sixteenth still 69 percent. The orange line shows that this is not so for every rule. On a ring of 21 cells Rule 90 loses half of its states in the first tick and none later.

## Why a later tick loses almost as many

**Not more.** Let a ring $z$ be lost in tick $t + 1$. Then some ring $w$ turns into $z$ in $t$ ticks. This $w$ has no predecessor, because otherwise $z$ would still be reached in $t + 1$ ticks. Different rings $z$ come from different rings $w$.

**Almost as many.** For this we need rings without a predecessor whose paths stay apart. Take the word of $2T - 2$ white cells, three black cells and five white cells, for some $T \geq 1$, and put it into a ring with any other cells. The picture has $T = 14$ and random cells around the word.

```wl
SeedRandom[1]; t = 14; w = 2 t - 2; row = Join[RandomInteger[1, 24], ConstantArray[0, w], {1, 1, 1, 0, 0, 0, 0, 0}, RandomInteger[1, 24]];
film = CellularAutomaton[30, row, t]; from = Join[{25}, Table[27 + w - i, {i, t}]]; to = 32 + w - Range[0, t];
ArrayPlot[film + 2 Table[Boole[from[[i]] <= j <= to[[i]]], {i, t + 1}, {j, Length[row]}], ColorRules -> {0 -> White, 1 -> GrayLevel[0.45], 2 -> RGBColor["#fde3d2"], 3 -> orange},
 Mesh -> True, MeshStyle -> Directive[GrayLevel[0.88], AbsoluteThickness[0.5]], PlotRangePadding -> None, Frame -> False, ImageSize -> 1000]
```

The first row has the whole word in orange. In each later row six cells are orange, and they are one of two words.

```wl
Union[Table[film[[i, from[[i]] ;; to[[i]]]], {i, 2, t + 1}]]
```

This holds whatever the other cells are. The random cells on the left need $T$ ticks to cross the white ones, and on the right the orange cells move away as fast as any influence can follow. Both words contain a run of the Feynmans, 010 or 011110. So after each of these $T$ ticks the ring has exactly one predecessor.

Now let $w$ be a ring without a predecessor that contains the word. Then no other ring joins its path during the next $T$ ticks. For every $t \leq T$ the ring that it becomes after $t$ ticks comes from $w$ alone, and $w$ comes from no ring. So it is lost in tick $t + 1$. Different rings $w$ cost different states.

**Few rings avoid the word.** Cut the ring into slots of $L = 2T + 9$ cells. Any slot of a ring without a predecessor can be overwritten so that it contains the word and the ring still has no predecessor. This needs one free cell before the word and two after it.

It is a finite check. Two neighbouring cells of a predecessor fix the next cell to the west. So a slot matters only through its map from the pair of cells at its eastern end to the pair at its western end. Troy Lowry with OpenAI Codex listed these maps in `Rule30SpatialPeriodLifting`, and there are only 41. The ring has as many predecessors as the map of a whole round has fixed points.

```wl
walk[word_][pair_] := Fold[{BitXor[#2, Max[#1]], First[#1]} &, pair, Reverse[word]];
map[word_] := FromDigits[#, 2] + 1 & /@ (walk[word] /@ Tuples[{0, 1}, 2]);
maps = FixedPoint[Union[#, Flatten[Table[map[{b}][[g]], {b, {0, 1}}, {g, #}], 1]] &, {Range[4]}];
none[g_] := FreeQ[g - Range[4], 0];
word[k_] := Join[ConstantArray[0, 2 k - 2], {1, 1, 1, 0, 0, 0, 0, 0}];
can[k_] := AllTrue[Select[Tuples[maps, 2], none[#[[1, #[[2]]]]] &], Function[g, AnyTrue[Tuples[{0, 1}, 3], none[map[Join[{First[#]}, word[k], Rest[#]]][[g[[2]]]]] &]]];
{Length[maps], can[1], can[2], Union[Table[map[word[k]], {k, 2, 20}]]}
```

The last entry shows that the word has the same map for all $T \geq 2$, so two checks suffice.

Now go through the slots one by one and keep the rings without a predecessor that have not had the word so far. Overwriting the next slot turns each of them into one that has the word there, and at most $2^L$ of them become the same. So at least the share $2^{-L}$ of them has the word in this slot. After all $\lfloor N/L \rfloor$ slots at most the share $(1 - 2^{-L})^{\lfloor N/L \rfloor}$ is left.

## How long the ring runs

This section is a model and no proof. Treat the ring as a random map that loses states at this rate. Take a random map of $n$ points in which $c$ ordered pairs of different points have the same image. Arney and Bender computed the lengths of its loops in 1982. On average a start runs for $\sqrt{\pi/2}\; n/\sqrt{c}$ ticks until a point comes back, and the loop takes half of them. We count a ring and its rotations as one point, because they run together. So $n = 2^N/N$ and $c = (1 + p(N))/N$, and the first return should come after

$$\sqrt{\frac{\pi}{2}} \; \frac{2^N}{\sqrt{N \, (1 + p(N))}}$$

ticks on average. Nothing in this formula is fitted. It grows like $2^{0.619 N}/\sqrt{N}$.

In the picture the orange line is this formula and the blue points are measured. Up to 18 cells each point is the mean over all rings, computed here. From 19 cells on the values come from our program, with up to 400 random rings for each size.

```wl
return[g_, weight_] := Module[{n = Length[g], len, in, x, tail}, len = tail = ConstantArray[0, n]; x = Range[n];
   Do[If[len[[i]] == 0, With[{o = NestWhileList[g[[#]] &, g[[i]], # != i &]}, len[[o]] = Length[o]]], {i, FixedPoint[Union[g[[#]]] &, x]}];
   in = Unitize[len]; While[Min[in[[x]]] == 0, tail += 1 - in[[x]]; x = g[[x]]]; N[(tail + len[[x]]).weight/Total[weight]]];
rings[n_] := With[{c = turned[n]}, With[{v = Union[c]}, return[Lookup[AssociationThread[v, Range[Length[v]]], c[[step[n][v] + 1]]], Values[KeySort[Counts[c]]]]]];
sample = {567.3, 1084, 2056, 2739, 4365, 9921, 25200, 19670, 18860, 48420, 43240, 70510, 142300, 148800, 180300, 332800, 617100, 603900,
   1394000, 3069000, 3382000, 6028000, 6638000, 6325000, 24600000, 14710000, 50100000, 55800000};
measured = Join[Table[{n, rings[n]}, {n, 5, 18}], Transpose[{Range[19, 46], sample}]];
model[n_] := N[Sqrt[Pi/2] 2^n/Sqrt[n (1 + p[n])]];
Show[ListLogPlot[Table[{n, model[n]}, {n, 5, 47}], Joined -> True, PlotStyle -> Directive[orange, AbsoluteThickness[2.2]]],
 ListLogPlot[measured, PlotStyle -> blues[[4]], PlotMarkers -> {"\[FilledCircle]", 10}], Axes -> False, Frame -> {{True, False}, {True, False}},
 FrameLabel -> {"cells", "ticks until the first return"}, GridLines -> Automatic, GridLinesStyle -> GrayLevel[0.92], FrameStyle -> GrayLevel[0.35],
 LabelStyle -> Directive[FontFamily -> "Helvetica", FontSize -> 13, GrayLevel[0.2]], AspectRatio -> 0.55, ImageSize -> 820, PlotRange -> {{4, 48}, All}]
```

```wl
large = Select[measured, First[#] >= 13 &];
slope = LinearModelFit[{#1, Log2[#2 Sqrt[#1]]} & @@@ large, n, n];
off = Log2[#2/model[#1]] & @@@ large; SeedRandom[1];
random = Table[Log2[return[RandomInteger[{1, 2^13}, 2^13], ConstantArray[1, 2^13]]/Sqrt[Pi/2 2^13]], 100];
Round[{{slope["BestFitParameters"][[2]], slope["ParameterErrors"][[2]]}, {Mean[off], StandardDeviation[off]}, {Mean[random], StandardDeviation[random]}}, 0.001]
```

From 13 cells on the points grow like $2^{aN}/\sqrt{N}$ with $a = 0.610 \pm 0.008$, and the formula has 0.619. The second pair is the mean and the spread of $\log_2$ of measured over predicted. The third pair is the same for 100 random maps. So the points scatter around the line as much as random maps do.

The theorem matters for this model. Rule 90 on a ring of 21 cells loses half of its states at once and then none, so there the first tick says nothing about the loops. For Rule 30 we now know that the loss goes on. But the theorem covers at most about $\frac{1}{2} \log_2 N$ ticks, and a loop takes about $2^{0.619 N}$.

## What is not claimed

Nothing about the loops is proved. The share in the theorem is far from sharp. For the second tick it exceeds 90 percent only from about 52,000 cells on, and the true share is above that at 14 cells already. Wan Jiawen with Gemini Helium and GPT 6.3 Astra bounded the number of words on the line that avoid the runs of the Feynmans now and again some ticks later. With their bound in place of our slots the error would fall faster.

The theorem is about rings. On the infinite line every row has a predecessor, and no state is lost. So it says nothing about the centre column, and Problems 1, 2 and 3 stay open.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Its first part extends the kit module `Rule30PredecessorCounts` by the exact number. The second part, `Rule30RingLoss`, is a new module.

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

* Stephen Wolfram, [Random Sequence Generation by Cellular Automata](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf), *Advances in Applied Mathematics* 7 (1986), 123–169: the criterion of C. and R. Feynman and the rate $\kappa$ on page 151, the measured loops on page 153. *A New Kind of Science*, [page 1087](https://wolframscience.com/nksonline/page-1087c/).
* [Rule30Predecessors](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Predecessors.lean) and [Rule30PredecessorCounts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30PredecessorCounts.lean) in the catalogue: the criterion in Lean, and the relation between the counts.
* Troy Lowry with OpenAI Codex, [Rule30SpatialPeriodLifting](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30SpatialPeriodLifting.lean): the 41 transfer maps.
* G.P.J.W. Quint with Gemini, [Rule30MooreMyhillRings](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30MooreMyhillRings.lean), [R30-20261204-fe1ac4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-fe1ac4): a ring without a predecessor for every number of cells. [Rule30IntegerFormImage](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30IntegerFormImage.lean), [R30-20261201-06800d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-06800d): the same recurrence for finite rows beside a white left side.
* Wan Jiawen with Gemini Helium and GPT 6.3 Astra, [R30-20261224-709648](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-709648): words on the line that avoid the runs of the Feynmans now and again some ticks later.
* James Arney and Edward A. Bender, [Random mappings with constraints on coalescence and number of origins](https://msp.org/pjm/1982/103-2/p03.xhtml), *Pacific Journal of Mathematics* 103 (1982), 269–294.
* [OEIS A334497](https://oeis.org/A334497): the longest loops up to 36 cells.
* Gareth Herbert and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/growing-ring/forgetting) with the programs behind the measured values.
