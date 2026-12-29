---
Template: ComputationalEssay
Name: The price of a white run of any length in Rule 30
Author: {AUTHORS}
Date: 2026-12-29
Description: One inequality bounds how often white runs of any length occur in a large region of Rule 30 by its black cells, and gives a lower bound on the density where long white runs are absent.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, density, white runs, periodic columns]
Sources: ["[Gareth Herbert, Gemini, Claude and GPT, lower bounds for bulk density](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9)", "[Gareth Herbert, Gemini, GPT and Claude, what white and black runs cost](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-17d445)"]
---

## White runs in a region

Take $K$ adjacent columns of a Rule 30 evolution over $N$ ticks, starting from any row and any tick. Let $B$ be the number of black
cells in this rectangle. Let $W_m$ be the number of places in it where $m$ adjacent white cells begin, reading east, and $R_m$ the
same for $m$ adjacent black cells. The density is $B/(KN)$.

A sparse region must contain long white runs. We ask what they cost: if white runs of a given length are rare or absent, how low can the density be?
Our earlier entries answered this with sharp constants for runs of up to eight cells and up to nine, and for longer runs with a weaker
general bound. Here one short argument covers every length. Each bound below is an inequality for every finite $K$ and $N$, with the
boundary terms written out in the Lean statements.

The cell defines one step of the rule on a ring, collects every periodic evolution on rings of 3 to 14 cells, except the white one, and counts
the runs in one full period of each. On a closed orbit there is no boundary, so the bounds must hold exactly.

```wl
step[n_][v_] := BitXor[BitShiftRight[v] + 2^(n - 1) BitAnd[v, 1],
   BitOr[v, BitAnd[2 v, 2^n - 1] + BitShiftRight[v, n - 1]]];
cycles[f_, states_] := Module[{s = states, p},
   While[p = DeleteCases[Union[f[s]], 0]; Length[p] < Length[s], s = p];
   Join[Map[s[[#]] &, FindPermutation[s, f[s]][[1]]], List /@ Pick[s, f[s] - s, 0]]];
runs[a_] := Total[#, 2] & /@ FoldList[#1 RotateLeft[a, {0, #2}] &, a, Range[24]];
orbits = Flatten[Table[IntegerDigits[c, 2, n], {n, 3, 14}, {c, cycles[step[n], Range[2^n - 1]]}], 1];
data = Table[<|"area" -> Times @@ Dimensions[o], "B" -> Total[o, 2], "W" -> runs[1 - o], "R" -> runs[o]|>, {o, orbits}];
Length[data]
```

## The row before a white run

A cell is white exactly when its western parent equals the "or" of the other two parents. So let $m$ adjacent cells be white, and read the row before
from east to west. If the two eastmost of the $m + 2$ parents are white, then so is every other one. If one of the two is black, then every other one is black. The row before $m$ white
cells therefore holds

* $m + 2$ white cells, or
* $m$ black cells, with a black cell among the next two.

Call the second case a black word of length $m$, and let $D_m$ be the number of places where one begins. Then $W_m = W_{m+2} + D_m$ up to $K + N$. White runs
that live on into shorter ones cost nothing new. New ones come from black runs of the same length.

The cell lists the possible rows before six white cells. There are four.

```wl
next[p_] := BitXor[p[[;; -3]], BitOr[p[[2 ;; -2]], p[[3 ;;]]]];
parents[m_] := Select[Tuples[{0, 1}, m + 2], Total[next[#]] == 0 &];
ArrayPlot[parents[6], Mesh -> True, ImageSize -> 220]
```

## One law for every length

A black run of length $L$ has $L - m + 1$ places where $m$ black cells begin, or none if $L < m$. As a function of $m$ this is convex, and so is the
count $D_m$ up to a boundary term. For a convex sequence, a sum along steps of two lies below the chord:

$$2\,(D_m + D_{m+2} + \dots + D_{m+2n-2}) \le (n + 1)\,D_m + (n - 1)\,D_{m+2n}.$$

The left side is $2(W_m - W_{m+2n})$. On the right, $D_m \le R_m$, and $D_{m+2n} \le W_{m+2n}$, since each black word makes a white run. So for all $m$ and all $n \ge 1$

$$2\,W_m \le (n + 1)\,(R_m + W_{m+2n}) + 3nK + (n^3 + 3n)N$$

(`white_run_law`). No finite table is used. For $n = 1$ some closed orbits attain equality.

```wl
{Min[Table[(n + 1) (#R[[m]] + #W[[m + 2 n]]) - 2 #W[[m]], {m, 1, 8}, {n, 1, 8}] & /@ data],
 Table[Count[data, d_ /; d["W"][[m]] > 0 && d["R"][[m]] + d["W"][[m + 2]] == d["W"][[m]]], {m, 1, 8}]}
```

## Three small tables

The law trades short white runs for black runs and longer white runs. Three more inequalities close the argument:

$$KN \le 2B + W_5 + K + 3N, \qquad 5R_5 \le B + 6K + 6N, \qquad 7R_7 \le B + 10K + 10N$$

(`five_white_price`, `black_five_price`, `black_seven_price`). Both coefficients of the first are best possible: the checkerboard has density $1/2$ and no
two adjacent white cells, and the white row has no black cell. The other two say that long black runs are expensive. The row before a
long black run is $100100\dots$, one third black, and the rows before that hold black cells too. We do not know the best constants there. An orbit on a ring of
12 cells has $B = 6R_5$, so the first cannot exceed 6.

```wl
{Min[2 #B + #W[[5]] - #area & /@ data], Min[#B - 5 #R[[5]] & /@ data], Min[#B - 7 #R[[7]] & /@ data],
 Min[#B/#R[[5]] & /@ Select[data, #R[[5]] > 0 &]]}
```

The proofs use a lemma of our earlier entry, `patch_sum_bound`. A patch is a word of cells with the cells below it. Give an integer potential to each word, and
another to each edge shared by two neighbouring patches. If every patch satisfies one inequality between its cells and the differences of these potentials, the
inequalities can be added over the rectangle, and the potentials cancel except at the boundary. The patches have 6, 8 and 9 columns, so there are 256, 1024 and 2048 of them.
The potentials were found by linear programming, and the kernel checks every patch.

## The price and the floor

Start from the first table. By the law with $n = 1$, $W_5 \le R_5 + W_7$, and by the law again $2W_7 \le (r - 2)(R_7 + W_{2r+1})$. The two black prices turn $R_5$ and $R_7$ into black cells. The
result, for every $r \ge 2$, is

$$14\,KN \le (r + 29)\,B + 7r\,W_{2r+1} + 31rK + (7r^3 + 31r)N$$

(`white_run_price`). Without $2r + 1$ adjacent white cells the last count is zero, so the lower limit of the density is at least

$$\frac{14}{r + 29}$$

(`bulk_lower_no_long_white_run`). The earlier general bound was $3/(r + 4)$, which is better only at $r = 2$. For runs of up to eight cells the sharp value is $13/28$, from the earlier entries, and that is
better than the new bound at $r = 3$ and $r = 4$. For very long runs, from about $1.4 \cdot 10^{11}$ cells on, another bound of ours, `bulk_lower_of_black_mass`, decreases more slowly than $1/r$ and is better.

The first cell gives the smallest value of the right side minus the left over all the closed orbits and $r$ from 2 to 11. The second draws the two floors.

```wl
Min[Table[(r + 29) #B + 7 r #W[[2 r + 1]] - 14 #area, {r, 2, 11}] & /@ data]
```

```wl
DiscretePlot[{14/(r + 29), 3/(r + 4)}, {r, 2, 60}, Filling -> None, Joined -> True, PlotRange -> {0, 0.55}, ImageSize -> 380,
  PlotLegends -> {"14/(r+29)", "3/(r+4)"}, AxesLabel -> {"r", "density"}]
```

## Beside periodic columns

If two adjacent columns have a common period $P \ge 3$ and the left one is black at least once, no $2P - 1$ adjacent white cells occur to their west. So the density there has lower limit
at least

$$\frac{14}{P + 28}$$

(`paired_columns_floor`). The earlier bound was $3/(P + 3)$, which is better only at $P = 3$. At $P = 5$ the value $13/28$ is known.

The cell follows every pair of adjacent periodic columns to the west until the pairs repeat, and compares the least density with the two
bounds. The true values stay near one half in this range, so the new bound is not sharp.

```wl
west[P_][s_] := With[{u = BitShiftRight[s, P], v = BitAnd[s, 2^P - 1]},
   2^P BitXor[BitShiftRight[u] + 2^(P - 1) BitAnd[u, 1], BitOr[u, v]] + u];
least[P_] := Min[Mean[DigitCount[BitShiftRight[#, P], 2, 1]]/P & /@ cycles[west[P], Range[4^P - 1]]];
TableForm[Table[{P, N[least[P]], N[14/(P + 28)], N[3/(P + 3)]}, {P, 3, 8}],
  TableHeadings -> {None, {"P", "least density", "14/(P+28)", "3/(P+3)"}}]
```

## What is not claimed

These are bounds for a rectangle that grows in both directions. They say nothing about the density of a single column, so nothing about the centre column of the single seed,
which is Problem 2. We do not know how often long white runs occur inside the light cone of the single seed.

The constant 14 comes from the price of seven black cells. By the law, a larger price for longer black runs would give a larger constant. If the price of $m$ black cells grew in proportion
to $m$, the floor would decrease only like $1/\log r$. We have not proved this.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it
with the standard axioms only. Some kit declarations are newer than that kit, so the source carries the ones it uses.
They come from Mateo Molina's `Rule30BulkStationaryDensity`, AIOvernight's `Rule30PeriodTwoLadder` (finite sums), Krzysztof Woś's
`encAt_unique` in `Rule30PaddedWords`, and our `Rule30BulkLowerDensity` and `Rule30BulkDensityPrices`.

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

* Gareth Herbert, Gemini, Claude and GPT, [R30-20261227-74ecb9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261227-74ecb9) (`Rule30BulkLowerDensity`), for the earlier lower bounds and the potentials on patches.
* Gareth Herbert, Gemini, GPT and Claude, [R30-20261228-17d445](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261228-17d445) (`Rule30BulkDensityPrices`), for the counts of words and the value $13/28$.
* Mateo Molina with GPT, [R30-20261202-fc86a2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2) (`Rule30BulkStationaryDensity`), for the count of black cells used here.
* AIOvernight with Claude and Codex, `Rule30PeriodTwoLadder` in the kit, for finite sums.
* Krzysztof Woś with Gemini, `Rule30PaddedWords` in the kit ([PR #531](https://github.com/WolframInstitute/Rule30PrizeKit/pull/531)), for `encAt_unique`.
* Gareth Herbert, Claude and GPT, `Rule30PairedColumnRuns` in the kit, for the white runs beside periodic columns. One direction of the row before a white run is also in bair82's `Rule30VacuumGapAncestry`.
* Gareth Herbert, Gemini, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/algebra).
