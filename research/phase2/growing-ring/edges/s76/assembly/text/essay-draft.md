---
Template: ComputationalEssay
Name: Words excluded by the right half of Rule 30 occur beside rows that repeat in space, and only there
Author: {AUTHORS}
Date: 2027-01-02
Description: Some repeating words are excluded as columns of Rule 30 by the right half alone, beside a white left side. They are excluded beside every left side that does not repeat in space. Each of them does occur beside some row that repeats in space, and the spatial periods of these rows have no bound.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodic columns, periodic background, excluded words]
Sources: ["[Rule30RightHalfReach in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30RightHalfReach.lean)", "[Rule30WestwardChains in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WestwardChains.lean)", "[Rule30Settling in the Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Settling.lean)"]
---

## What a column sees

Rule 30 turns each cell $x_i$ into $x_{i-1} \oplus (x_i \lor x_{i+1})$. Problem 1 asks whether the centre column of a single black cell ever becomes periodic. We say that a column **repeats** if it is periodic from some tick on. It ends in a word if from some tick on it reads this word again and again.

A black cell hides its right neighbour from the rule, because $x_i \lor x_{i+1}$ is then black in any case. So a column **sees** its right neighbour only at its own white ticks.

Let a column repeat the word 01111111, next to any right half. After some ticks what the column sees repeats as well, whatever the right half was. Now the column and what it sees fix the next column to the west, and this goes on, so all columns to the west repeat. In a row that is white far to the west, and not white everywhere, this is impossible by a form of Jen's theorem. So no column of such a row ends in 01111111, and the centre column of a single black cell does not either.

We call a word **excluded** if it has this property: every right half makes what the word sees repeat. The catalogue has many excluded words, and small13999 described in `Rule30RightHalfReach` how far this method reaches. The right half never contradicts the word. The contradiction comes from the west, and white is only one possible left side. **Which other left sides rule out an excluded word?**

The picture shows one that does not. Time runs down, and column 0 stands between the two orange lines.

```wl
next[r_, c_] := BitXor[Prepend[Drop[r, -2], c], BitOr[Most[r], Rest[r]]];
seen[c_, right_] := BitOr[c, First /@ FoldList[next, right, Most[c]]];
west[{a_, s_}] := With[{b = BitXor[RotateLeft[a], s]}, {b, BitOr[a, b]}];
ring[state_] := Module[{at = <||>, x = state, k = 0}, While[! KeyExistsQ[at, x], at[x] = k++; x = west[x]]; {at[x], k - at[x], First /@ Keys[at]}];
left[c_, s_, {lo_, hi_}] := Module[{p, n, cols}, {p, n, cols} = ring[{c, s}];
   {Table[cols[[p + Mod[-i - p, n] + 1, 1]], {i, lo, hi}], Table[cols[[If[-i < p, -i, p + Mod[-i - p, n]] + 1, 1]], {i, lo, 0}]}];
orange[lo_, t_] := {RGBColor["#f47230"], AbsoluteThickness[1.2], Line[{{-lo + #, 0}, {-lo + #, t + 1}}] & /@ {0, 1}};
SeedRandom[7]; c = {0, 1, 1, 1, 1, 1, 1, 1};
right = Fold[next, RandomInteger[1, 200], PadRight[{}, 48, c]];
{e, w} = left[c, seen[c, right], {-180, 180}];
y = Join[w, Take[right, 30], Drop[e, 211]];
{u, v} = CellularAutomaton[30, #, 90][[All, 91 ;; 271]] & /@ {e, y};
ArrayPlot[u + 2 BitXor[u, v], ColorRules -> {0 -> White, 1 -> GrayLevel[0.8], 2 -> RGBColor["#0d57b0"], 3 -> RGBColor["#b9d6f7"]},
 Mesh -> False, Background -> White, PlotRangePadding -> None, Epilog -> orange[-90, 90], ImageSize -> 760]
```

The undisturbed row repeats every 7 cells. We changed finitely many of its cells. White and grey cells are as they were without the change. Dark blue cells have become black, and light blue cells have become white. Column 0 reads 01111111 for ever. The change runs east by one cell a tick. But it never shows to the west of column −7.

This is the general picture. Call a row that repeats in space a **ring**. An excluded word can be a column only if the history is that of a ring far to the west. And every excluded word stands beside some ring in this way.

## Only beside a ring

**Let a column of any row end in an excluded word. Then west of some site the whole history repeats in space, from the first tick on** (`excluded_needs_ring`). That is, there are $n \geq 1$ and $r$ such that the cells $j-n$ and $j$ have the same colour at every tick, for every $j \leq r$.

So an exclusion by the right half alone holds beside every left side that does not repeat in space, for example beside one made by coin flips, with probability one. The theorem also contains the case that we started from. If a row is white far to the west and not white everywhere, then its leftmost black cell moves west for ever. So its history does not repeat in space there.

For the proof, let the column and what it sees have the common period $P$ from tick $T$ on. They fix all columns to the west, so these have the period $P$ from tick $T$ on as well. So to the west of the column every row of the history is one of its first $T+P$ rows. Now look at two neighbouring columns during these $T+P$ ticks. There are only $4^{T+P}$ ways to colour them. So two such pairs are equal, and then everything to the west of the one is equal to everything to the west of the other (`ring_to_the_west`). The same holds when two columns of a row repeat (`two_columns`).

The next picture shows this for the word 1111111110. It has 330 columns and three periods of the word. After 155 columns the word comes back, in orange, together with what it sees. This ring was known from our `Rule30NineTenthsRing`.

```wl
word[p_] := Append[ConstantArray[1, p - 1], 0];
film = Reverse[PadRight[{}, 330, ring[{word[10], seen[word[10], RandomInteger[1, 11]]}][[3]]]];
ArrayPlot[MapIndexed[If[Mod[330 - #2[[2]], 155] == 0, 2, 0] + #1 &, Transpose[Join[film, film, film, 2]], {2}],
 ColorRules -> {0 -> White, 1 -> GrayLevel[0.35], 2 -> RGBColor["#fde3d2"], 3 -> RGBColor["#f47230"]}, Mesh -> False, PlotRangePadding -> None, ImageSize -> 1100]
```

The table `Rule30StripCertificateTable` of the catalogue excludes thirty words of 8 to 13 ticks, one by one. We let each of them drive a random right half for 40 periods, check that what it sees repeats at the end, and count the cells of its ring.

```wl
table = {"01111111", "0000000011", "0011111111", "0111111111", "00000000001", "00000000011", "00111111111", "01011111111", "01111111111", "000000000001",
   "000000000011", "000111111111", "001111111111", "010111111111", "011111111111", "0000000000001", "0000000000011", "0000000000101", "0000000001011", "0000000010011",
   "0000000101111", "0000111111111", "0001011111111", "0001111111111", "0010111111111", "0011111111101", "0011111111111", "0101111111111", "0110111111111", "0111111111111"};
last[w_] := With[{c = PadRight[{}, 40 Length[w], w]}, Take[Partition[seen[c, RandomInteger[1, Length[c] + 1]], Length[w]], -2]];
size[w_] := With[{s = last[w]}, If[SameQ @@ s, ring[{w, Last[s]}][[2]], Missing[]]];
KeySort[Counts[size[ToExpression /@ Characters[#]] & /@ table]]
```

So the thirty words need only eight rings.

## Every excluded word has a ring

**For every excluded word there are a ring $e$ and a row $y$ with the following properties** (`excluded_at_edge`).

* $y$ differs from $e$ in finitely many cells, at least one,
* column 0 of $y$ is the word,
* the cells $1, \ldots, m$ of $y$ have any colours that we prescribe,
* west of some site $y$ and $e$ agree at every tick,
* from some tick on, $e$ and all columns of $y$ up to column 0 have a common period in time.

We then say that the word stands **at the edge** of the ring.

The proof uses a theorem of small13999 (`traps_dense`). Beside an excluded word every beginning of a right half can be continued to a **trap**. These are finitely many cells that force one period on what the word sees from some tick on, whatever lies beyond them. Enough further cells fix what it sees before that tick. So finitely many cells fix all that the word ever sees, and with it the whole left side. Far to the west this left side repeats in space. Continue the repetition to the east over the whole line, and call this row $e$. Now take the left side and these finitely many cells, which begin with the prescribed ones, and beyond them put the cells of $e$. Only finitely many cells differ from $e$.

One trap is enough (`trap_at_edge`), so some words that are not known to be excluded have an edge too. The alternating word is an example, with a ring of 7 cells. Renaud Bosdure found this left side for it, and also for 0001, 0011 and 0111 (`Rule30EtherWallWitness`).

So no exclusion by the right half alone extends to all rows that are rings far to the west. Such an extension would need to know which ring it is.

## How large is the ring?

The ring has at most $4^{T+P}$ cells, and it does not stand still unless the word is constant from some tick on (`AtEdge.moves`). There is no general bound. **For every $B$ some excluded word stands at the edge of a ring whose spatial periods are all larger than $B$** (`rings_unbounded`).

To see this, suppose that a ring has a spatial period of at most $B$. It has at most $2^B$ states, so once it repeats in time its least period is at most $2^B$. Let $L$ be a multiple of 10 and of all numbers up to $2^B$, and take the word of $L$ black ticks and one white tick. By the next section its ring returns after $L+1$ ticks. So the least period in time divides both $L$ and $L+1$, and the ring stands still. But then the column would become constant.

The sizes themselves follow no simple rule. Here they are for nine to fifteen black ticks and one white tick.

```wl
Table[{p - 1, ring[{word[p], seen[word[p], RandomInteger[1, p + 1]]}][[2]]}, {p, 10, 16}]
```

Small rings are impossible. Our entry R30-20270102-d6b850 changes finitely many cells of a ring of 1, 2, 3, 4, 5, 6, 8 or 10 cells. At most one column repeats afterwards, unless the ring runs into the checkerboard, and then every column becomes constant. At an edge all columns up to column 0 repeat. So the ring of an excluded word that does not become constant has 7 cells, 9, or at least 11. The row in the first picture has 7. For 9 cells we do not know. This paragraph combines two entries and is not part of the Lean source below.

## Long black runs: one left side for every right side

After nine black ticks in a row, what a column sees during its next white ticks no longer depends on the right half. The catalogue has this in `Rule30BlackRuns`. Mateus Felipe da Silveira Vieira followed the columns to the west of such words in `Rule30WestwardChains`, and Trevor Cappallo showed in `Rule30NineBlackWall`, without any period, that the right half drops out.

**Let a column start black, with at least nine cells in every black run that ends. Then exactly one left side fits it, and this one fits beside every right half** (`one_left_side`). If the column has the period $P$, its ring returns after $P$ ticks, from the first tick on (`long_runs_at_edge`).

The next picture shows eleven black ticks and one white tick beside two random right halves. To the west of column 0 the two histories are the same in every cell. They repeat every 138 cells, apart from the last few columns beside the word.

```wl
half[seed_] := Module[{r, s, w, v}, SeedRandom[seed]; r = RandomInteger[1, 150]; s = seen[word[12], r]; w = Last[left[word[12], s, {-240, 0}]];
   v = CellularAutomaton[30, Join[w, r], 80][[All, 81 ;; 311]];
   {v[[All, ;; 161]], ArrayPlot[MapIndexed[#1 (1 + Boole[#2[[2]] > 161]) &, v, {2}], ColorRules -> {0 -> White, 1 -> GrayLevel[0.45], 2 -> RGBColor["#257de0"]},
     Mesh -> False, PlotRangePadding -> None, Epilog -> orange[-160, 80], ImageSize -> 560]}];
{one, two} = half /@ {1, 2};
GraphicsRow[{Last[one], Last[two]}, ImageSize -> 1140]
```

```wl
{First[one] === First[two], Length[Union[Table[seen[word[12], RandomInteger[1, 13]], 1000]]]}
```

The second number counts the different things that the word sees beside 1,000 random right halves. It is one.

## Alone, or at an edge

small13999 proved that if a repeating column $c$ is not excluded, then some row has the column $c$ and no other repeating column (`reach`). Together with the theorem above this covers all cases. **Every repeating column is the only repeating column of some row, or it stands at the edge of a ring** (`alone_or_at_edge`).

For Problem 1 this separates two kinds of words. For an excluded word a white left side is enough, by the form of Jen's theorem that we used above. Something about the left side is needed, because a ring admits the word. For every other word Jen's theorem is not enough, because in the row of small13999 no two columns repeat. There a proof has to use that the row is white far to the east as well, or more about its white left side.

## What is not claimed

Nothing here excludes a new word, and Problems 1, 2 and 3 stay open. For no repeating column do we prove that it is the only one in some row. We also do not claim that every word with an edge is excluded. The alternating word has one, and beside it most random right halves did not settle in our runs.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the standard axioms only. Some modules that we use are newer than that kit. The source carries the declarations that we need from them, unchanged and under their modules' names. The part `Rule30RingEdges` is new.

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

* small13999 with Claude, [Rule30RightHalfReach](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30RightHalfReach.lean): which repeating columns the right half alone can exclude.
* Mateus Felipe da Silveira Vieira with Claude, [Rule30WestwardChains](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30WestwardChains.lean), [R30-20261227-31d63a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-31d63a): the columns to the west of a word with long black runs.
* Trevor Cappallo with Claude, [Rule30NineBlackWall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30NineBlackWall.lean), [R30-20261130-86e642](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-86e642): with black runs of at least nine the right half drops out.
* Renaud Bosdure, [Rule30EtherWallWitness](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30EtherWallWitness.lean), [R30-20261027-c137e0](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261027-c137e0): a left side with spatial period 7 beside four words.
* AIOvernight with Claude and OpenAI Codex, [Rule30PeriodTwoNoFloor](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30PeriodTwoNoFloor.lean), [R30-20261109-ec5566](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-ec5566): left sides with 9 and 14 cells beside their own columns.
* Gareth Herbert with Claude and GPT, [Rule30NineTenthsRing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30NineTenthsRing.lean), [R30-20261126-744811](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-744811): the ring of 155 cells. [Rule30Settling](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30Settling.lean), [R30-20261222-2b93fb](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-2b93fb): rows in which a column becomes constant. [R30-20270102-d6b850](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20270102-d6b850): finite changes of rings of 1 to 6, 8 and 10 cells.
* Erica Jen, Global properties of cellular automata, *Journal of Statistical Physics* 43 (1986), 219–242, in the kit as [Rule30FiniteConfigs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean) and [Rule30FiniteMaskedJen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30FiniteMaskedJen.lean).
* [Rule30StripCertificateTable](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30StripCertificateTable.lean) and [Rule30BlackRuns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/main/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean) in the catalogue: the thirty words, and nine black cells.
* Gareth Herbert and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/growing-ring/edges) with the programs behind the computed statements.
