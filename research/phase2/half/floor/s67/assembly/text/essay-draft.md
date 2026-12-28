---
Template: ComputationalEssay
Name: What white and black runs cost in the black density of Rule 30
Author: {AUTHORS}
Date: 2026-12-28
Description: Exact and sharp bounds on the black density of a large region of any Rule 30 evolution, in terms of how often the words 1001, 0000, 11100 and nine adjacent white cells occur there.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, density, word counts, white runs, periodic orbits]
Sources: ["[Gareth Herbert, Gemini, Claude and GPT, lower bounds for bulk density](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9)", "[Mateo Molina with GPT, the sharp three-fifths bulk density bound](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2)"]
---

## Counting words in a region

Take $K$ adjacent columns of a Rule 30 evolution over $N$ ticks, starting from any row and any tick. Let $B$ be the number of
black cells in this rectangle, and let $Z(w)$ be the number of places in it where the word $w$ begins, reading east.
The density is $B/(KN)$.

Mateo Molina and GPT proved that the density is at most $3/5$ in the limit where $K$ and $N$ both grow. Our earlier entry
gave lower bounds when long white runs are absent. Here we ask what a run costs when it is present. Each bound
below is an inequality for every finite $K$ and $N$, with the boundary terms written out in the Lean statements.

The cell defines one step of the rule on a ring, collects every periodic evolution on rings of 3 to 14 cells, except the white
one, and counts words in one full period of each. On a closed orbit there is no boundary, so the bounds must hold exactly.

```wl
step[n_][v_] := BitXor[BitShiftRight[v] + 2^(n - 1) BitAnd[v, 1],
   BitOr[v, BitAnd[2 v, 2^n - 1] + BitShiftRight[v, n - 1]]];
cycles[f_, states_] := Module[{s = states, p},
   While[p = DeleteCases[Union[f[s]], 0]; Length[p] < Length[s], s = p];
   Join[Map[s[[#]] &, FindPermutation[s, f[s]][[1]]], List /@ Pick[s, f[s] - s, 0]]];
count[w_][rows_] := Total[(1 - Unitize[Total[Abs[Table[RotateLeft[rows, {0, k - 1}] - w[[k]], {k, Length[w]}]]]]), 2];
orbits = Flatten[Table[IntegerDigits[c, 2, n], {n, 3, 14}, {c, cycles[step[n], Range[2^n - 1]]}], 1];
data = Table[<|"area" -> Times @@ Dimensions[o], "B" -> Total[o, 2], "0000" -> count[{0, 0, 0, 0}][o],
     "1001" -> count[{1, 0, 0, 1}][o], "111" -> count[{1, 1, 1}][o], "nine" -> count[ConstantArray[0, 9]][o],
     "11100" -> count[{1, 1, 1, 0, 0}][o]|>, {o, orbits}];
Length[data]
```

## An exact balance

The first result has no error inside the rectangle:

$$2B + Z(0000) = KN + Z(1001) \quad \text{up to } K + 2N$$

(`bulk_imbalance_exact`). A black cell has one of the parents $100$, $011$, $010$ and $001$. Counting them gives
$2B - KN \approx Z(100) - Z(000)$, the count behind our earlier lower bounds. Split $100$ by the next cell to the east, and $000$ by
the next cell to the west. Both contain the words $1000$, which cancel, and $1001$ and $0000$ are left. The Lean proof is an identity for
one row, checked on the 16 cases of four adjacent cells.

So the density exceeds one half only where $1001$ is more frequent than $0000$. It is at most $1/2$ in the limit where
$1001$ is rare. The word $1001$ becomes $111$ one tick later, so the same holds where $111$ is rare (`bulk_upper_three_blacks_price`).
The checkerboard has neither word and density $1/2$.

```wl
{AllTrue[data, 2 #B + #["0000"] == #area + #["1001"] &], AllTrue[data, 2 #B <= #area + #["111"] &]}
```

## The price of nine white cells

A sparse region needs long white runs. Counting the places where nine adjacent white cells begin is enough to pay for all of it:

$$13\,KN \le 28\,B + 36\,Z(0^9) + 63K + 82N$$

(`nine_window_balance`). Two quite different evolutions attain equality. One is the ether of Rule 30, with density
$13/28$ and no nine adjacent white cells. The other is a wave of 38 cells which moves 14 places west every two ticks. It has density
$17/38$ and exactly one run of nine white cells in each period.

```wl
ether = {1, 0, 0, 0, 0, 0, 0};
wave38 = {1,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,0,1,0,0,1,0,1};
wave17 = {0,0,0,1,1,0,1,1,0,0,1,0,1,1,1,0,1};
wave5 = {1, 1, 1, 0, 0};
period[c_] := Module[{t = 1, r = CellularAutomaton[30, c, {{1}}][[1]]}, While[r =!= c, r = CellularAutomaton[30, r, {{1}}][[1]]; t++]; t];
full[c_] := Most[CellularAutomaton[30, c, period[c]]];
summary[c_] := With[{r = full[If[Length[c] < 9, Join[c, c], c]]}, {Length[c], Mean[Flatten[r]], count[ConstantArray[0, 9]][r]/Length[Flatten[r]],
    28 Total[r, 2] + 36 count[ConstantArray[0, 9]][r] - 13 Length[Flatten[r]]}];
{TableForm[summary /@ {ether, wave38}, TableHeadings -> {{"ether", "wave of 38"}, {"width", "density", "frequency of nine whites", "excess"}}],
 Min[28 #B + 36 #nine - 13 #area & /@ data]}
```

If no nine adjacent white cells occur in a slightly wider rectangle, the last count is zero, so the lower limit of the density is at least $13/28$
(`bulk_lower_no_nine_whites`). Our earlier entry proved this for runs of at most seven, and left runs of eight and nine open.
Both cases are now settled. With runs of nine allowed, the bound $13/28$ fails, and the sharp value is $17/38$
(`bulk_lower_no_ten_whites`, `wave38_attains`).

The first of these also applies to periodic columns. If two adjacent columns have period five, and the left one is black at least
once, no nine adjacent white cells occur to their west. So the density there has lower limit at least $13/28$ (`paired_columns_period_five`).

```wl
GraphicsRow[ArrayPlot[CellularAutomaton[30, PadRight[{}, Length[#] Quotient[114, Length[#]], #], 45], ImageSize -> 210] & /@ {ether, wave38, wave17}]
```

## The price of three blacks and two whites

The ceiling $3/5$ is attained by the wave in which $11100$ repeats. That word is also what a dense region needs:

$$17\,B \le 9\,KN + 6\,Z(11100) + 11K + 10N$$

(`bulk_upper_11100_price`). In the wave itself $Z(11100)$ is $KN/5$, and the right side gives $3/5$ again. Without the word $11100$ the
density has upper limit at most $9/17$, and a row of period 17 attains it (`ring17_attains`).

```wl
priced[c_] := With[{r = full[c]}, {Length[c], Mean[Flatten[r]], count[{1, 1, 1, 0, 0}][r]/Length[Flatten[r]],
    9 Length[Flatten[r]] + 6 count[{1, 1, 1, 0, 0}][r] - 17 Total[r, 2]}];
{TableForm[priced /@ {wave5, wave17}, TableHeadings -> {{"wave of 5", "wave of 17"}, {"width", "density", "frequency of 11100", "excess"}}],
 Min[9 #area + 6 #["11100"] - 17 #B & /@ data]}
```

## How far below three fifths

A region close to density $3/5$ must look like the wave $11100$. Call a patch of two rows and five columns foreign if it does not occur in that wave,
and let $D$ be the number of foreign patches. Then

$$15\,B + D \le 9\,KN + 9K + 11N$$

(`three_fifths_stability`), so the ceiling drops by a fifteenth of the frequency of foreign patches.

This has a consequence for periodic strips. Where no patch is foreign, each column runs through the wave's cycle of five ticks. If the strip repeats every $P$ ticks and
5 does not divide $P$, every column must therefore meet a foreign patch within each $P$ ticks. The upper limit of the density is then at most

$$\frac35 - \frac1{15P}$$

(`three_fifths_strict_of_period`). A strip that repeats along a diagonal, each cell equal to the one $P$ ticks later and $P$ places west, has at most
$3/5 - 1/(30P)$ (`three_fifths_strict_of_diag_period`). Diagonals near the left edge of a finite row settle into periods in this way. But the settled strip has a bounded
width for each period, and the boundary term $23/(30K)$ outweighs the drop unless $K > 23P$, so there this is a finite estimate.

The cell follows every pair of adjacent periodic columns to the west until the pairs repeat, and compares the greatest density with the
bound. At $P = 5$ the wave itself appears. For other periods the bound holds with room to spare, and we do not claim that it is sharp.

```wl
west[P_][s_] := With[{u = BitShiftRight[s, P], v = BitAnd[s, 2^P - 1]},
   2^P BitXor[BitShiftRight[u] + 2^(P - 1) BitAnd[u, 1], BitOr[u, v]] + u];
most[P_] := Max[Mean[DigitCount[BitShiftRight[#, P], 2, 1]]/P & /@ cycles[west[P], Range[4^P - 1]]];
TableForm[Table[{P, N[most[P]], N[If[Divisible[P, 5], 3/5, 3/5 - 1/(15 P)]]}, {P, 1, 8}],
  TableHeadings -> {None, {"P", "greatest density", "bound"}}]
```

## Proof by patches

The bounds after the exact balance use one lemma, `patch_sum_bound`. A patch is a word of $w$ cells with the $w$ cells below it. Give an integer potential to each word of $w$ cells, and another to
each edge shared by two neighbouring patches. If every patch satisfies one inequality between its black cells, its words and the differences of these
potentials, the inequalities can be added over the rectangle. The potentials cancel except at the boundary.

The rule fixes all but the two outer cells of the lower row, so there are $2^{w+2}$ patches. The width is 5 for $3/5$ and for $11100$, and 12 for $17/38$. For nine white cells it is 16, with 262144
patches. The potentials were found by linear programming, and the kernel checks every patch. In our linear programs, two-row patches of width up to 14 do not reach the constant 13. We have not decided width 15.

The proof for nine white cells also counts the patches that occur in neither attaining wave (`nine_window_price`). So a region close to equality is, in most places, locally one of these two waves.

## What is not claimed

These are bounds for a rectangle that grows in both directions. They say nothing about the density of a single column, so nothing about the centre column of the single seed,
which is Problem 2. We do not know how often the words $1001$, $0000$, $11100$ or nine adjacent white cells occur inside the light cone of the single seed.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it
with the standard axioms only. Some kit declarations are newer than that kit, so the source carries the ones it uses.
They come from Mateo Molina's `Rule30BulkStationaryDensity`, AIOvernight's `Rule30PeriodTwoLadder` (finite sums), Krzysztof Woś's
`encAt_unique` in `Rule30PaddedWords`, and our `Rule30BulkLowerDensity`.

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

* Mateo Molina with GPT, [R30-20261202-fc86a2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2) (`Rule30BulkStationaryDensity`), for the ceiling $3/5$, its wave and the counts used here.
* Gareth Herbert, Gemini, Claude and GPT, [R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9) (`Rule30BulkLowerDensity`), for the earlier lower bounds and the potentials on patches.
* AIOvernight with Claude and Codex, `Rule30PeriodTwoLadder` in the kit, for finite sums.
* Krzysztof Woś with Gemini, `Rule30PaddedWords` in the kit ([PR #531](https://github.com/WolframInstitute/Rule30PrizeKit/pull/531)), for `encAt_unique`.
* Gareth Herbert, Claude and GPT, `Rule30PairedColumnRuns` in the kit, for the white runs beside periodic columns.
* Gareth Herbert, Gemini, GPT and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/floor).
