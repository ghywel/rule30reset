---
Template: ComputationalEssay
Name: Six 101 maps expose a changed Rule 30 cell and nine determine the row
Author: {AUTHORS}
Date: 2026-12-17
Description: Sharp counts of whole 101 maps for detecting one changed cell and for reading a row, and the signed base −2 difference that explains them.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, 101 map, damage spreading, base minus two, negabinary, observability, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[Rule 30 in base −2 is tripling corrected at isolated white cells](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261216-00a647)", "[S. Wolfram, Random sequence generation by cellular automata (1986)](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---

## Erase the colours, keep the dots

Rule 30 starts here with one black cell and white cells everywhere else. Write black as 1 and white as 0. Each cell takes the XOR of its western neighbour with the OR of itself and its eastern neighbour. The pictures show ticks 0 through 32. The orange lines bracket the centre column. The dots on the right mark the start of each `101` in the same rows.

```wl
sample = CellularAutomaton[30, {{1}, 0}, 32];
sampleDots = (PadRight[Boole[# == {1, 0, 1}] & /@ Partition[#, 3, 1], Length[#]] &) /@ sample;
GraphicsRow[{
  ArrayPlot[sample, ColorRules -> {0 -> White, 1 -> Black}, PlotLabel -> "Rule 30", Frame -> False,
    Epilog -> {Orange, AbsoluteThickness[1], Line[{{32, 0}, {32, 33}}], Line[{{33, 0}, {33, 33}}]}],
  ArrayPlot[sampleDots, ColorRules -> {0 -> White, 1 -> Darker[Blue]}, Frame -> False, PlotLabel -> "101 map"]
}, ImageSize -> 640]
```

Now start from any row of black and white cells, white beyond a chosen right boundary. Read the row from its right edge: the rightmost cell has depth 0, the next depth 1, and so on to the west, as far as the row goes. Each tick the frame's right edge moves one site east, as fast as anything can spread, so everything beyond it stays white and a fixed site gains one in depth.

On each row put a dot at the western cell of every black–white–black triple, then erase all the colours. What is left is the row's 101 map. How many consecutive maps are needed before the row can be read back? And how long can a single changed cell go unnoticed?

The two rows below differ only at depth 0. Their maps agree on ticks 0 to 4 and first differ at tick 5. The last column is explained in the third section.

```wl
nextRow[r_] := Map[BitXor[#[[1]], BitOr[#[[2]], #[[3]]]] &, Partition[Join[{0, 0}, r, {0, 0}], 3, 1]];
marks[r_] := Table[Boole[Take[Join[r, {0, 0}], {j, j + 2}] == {1, 0, 1}], {j, Length[r]}];
rowValue[r_] := Fold[-2 #1 + #2 &, 0, r];
pairRun[a_, b_, n_] := Transpose[{NestList[nextRow, a, n], NestList[nextRow, b, n]}];
runs = pairRun[IntegerDigits[32, 2, 6], IntegerDigits[33, 2, 6], 6];
Grid[Prepend[Table[With[{x = runs[[t + 1, 1]], y = runs[[t + 1, 2]]},
  {t, Row[x], Row[y], Row[marks[x]], Row[marks[y]], marks[x] === marks[y], rowValue[y] - rowValue[x]}],
  {t, 0, 6}], {"tick", "row", "changed row", "101 map", "101 map", "same map", "D"}], Frame -> All]
```

Two rows of 31 cells that first differ at depth 13 keep identical maps for eight ticks.

```wl
runs8 = pairRun[IntegerDigits[1481606295, 2, 31], IntegerDigits[1481188503, 2, 31], 9];
Table[marks[runs8[[t + 1, 1]]] === marks[runs8[[t + 1, 2]]], {t, 0, 8}]
```

## Six maps for one change, nine for a row

These examples are the worst cases. If two rows differ in exactly one cell, their maps differ at one of ticks 0 to 5 (`six_maps_expose_a_flip`). If two rows differ anywhere, their maps differ at one of ticks 0 to 8 (`nine_maps_determine_a_row`). Neither statement restricts the western extension, which may be infinite. The two pairs above show that five and eight maps can fail (`five_maps_can_miss_a_flip`, `eight_maps_can_miss_a_difference`).

The proof reads the dots backwards, one depth at a time, from the right edge. The next value at depth j is the old value there XOR the OR of the two old values just east of it. So once the nine-tick histories of the two cells east of depth j are known, each choice of colour for the starting cell at j fixes its whole history, and with it the dots in its column. A finite table holds every pair of nine-tick histories that can occur next to each other: 1,466 pairs, starting from the two white histories beyond the right edge and closed under both choices of the next cell. Suppose two rows first differ at depth j while their dots agree. For every entry of the table and whatever the colours further west, the kernel checks that the dots cannot keep agreeing through depth j + 7. So the dots at depths below j + 8 fix the cell at depth j (`nine_maps_read_each_depth`). The reading goes from east to west with bounded lookahead and a fixed amount of work per site.

For a single change all later inputs are shared. Comparing only the first six ticks and branching over the shared colours through twelve more depths then suffices. Twelve depths is as far as a change can reach the dots in six ticks. An untrusted program proposed the table. The kernel checks every transition and every branch, and the proof shows that real Rule 30 histories use only those transitions.

## The signed difference

For the arithmetic, take two distinct rows that differ at only finitely many sites. Multiply each difference of cell values (second row minus first) at depth j by $(-2)^j$ and add the products to obtain D. This sum is finite even when the two rows share an infinite western tail. Do the same for the maps to obtain ΔB. On finite rows, padding both with two white cells to the west, the kit's `Rule30NegabinaryTripling` gives the following law by subtraction (`DamagePyramid.damage_tick`). On a common infinite tail the boundary contributions cancel (`DamagePyramid.Discount.Tracks.tick`).

$$D_{t+1}=3D_t-2\,\Delta B_t.$$

A nonzero difference of maps has a nonzero reading, because its deepest dot outweighs the rest. A tick on which the maps agree therefore triples D exactly. In the first table D runs 1, 3, 9, 27, 81, 243, then breaks. A single change can triple uncorrected at most five times from the start (`one_flip_triples_at_most_five_times`). No nonzero finite difference can triple on nine consecutive ticks, from any starting tick (`no_nine_triplings_in_a_row`). After the first tick a single change need not stay single, so the uniform bound is eight. Both bounds are attained by the two pairs above (`triplings_attained`). For the second, $D_t=-106496\cdot3^t$ through tick 8.

```wl
Table[(rowValue[runs8[[t + 1, 2]]] - rowValue[runs8[[t + 1, 1]]])/-106496, {t, 0, 9}]
```

## Which way the sign goes

Let K be the depth of the leftmost difference, the front. The terms below K add up to less than $2^K$ in absolute value, so D is never zero and has the sign of its deepest term $(-2)^K(b_K-a_K)$ (`DamagePyramid.sign_top`). The XOR motion of the front is classical: it advances one site west exactly when the cell just west of it is white. Here the base −2 reading also follows which copy is black at the front. Write c and u for the common cells one and two sites west of the front. An advance requires c to be white. The colour named in the table is that of u, the cell beyond c. The multipliers apply to the deepest term alone.

| Move | Condition | New depth | Deepest term | Sign |
|---|---|---|---|---|
| advance over white | c and u white | K + 2 | 4 × old | kept |
| advance over black | c white, u black | K + 2 | −4 × old | reversed |
| hold | c black, and the copy white at the front is white one site east | K + 1 | 2 × old | kept |
| one-site retreat | c black, the copy white at the front is black one site east, the other copy is black one or two sites east of the front | K | −1 × old | reversed |
| retreat of r ≥ 2 sites | otherwise | K + 1 − r | — | see below |

These are `DamagePyramid.advance`, `DamagePyramid.hold` and `DamagePyramid.retreat_one`. For longer retreats, name the copies by their colours at the old front. A retreat of r sites reverses the sign exactly when the new front's cell in the old black copy differs from r mod 2 (`DamagePyramid.retreat_sign`). No rule that reads only the input difference, or a bounded window around the front, can predict that colour. For every r ≥ 2 one shared cell r + 1 sites east of the front chooses either sign while the whole signed input difference stays fixed (`DamagePyramid.both_signs`).

Flip one cell of a random row and follow 300 ticks. Advances over white and holds never change the sign. Advances over black and one-site retreats always do. The picture shows the damaged cells from tick 0 through tick 120, coloured by the sign of D at that tick. Orange means positive and blue means negative.

```wl
SeedRandom[30];
row = RandomInteger[1, 401]; flipped = ReplacePart[row, 201 -> 1 - row[[201]]];
fr = pairRun[row, flipped, 300];
front[{x_, y_}] := Length[x] - First[FirstPosition[MapThread[Unequal, {x, y}], True]];
dval[{x_, y_}] := rowValue[y] - rowValue[x];
move[t_] := Module[{k = front[fr[[t + 1]]], k2 = front[fr[[t + 2]]], x = fr[[t + 1, 1]]},
  Which[k2 == k + 2, If[x[[Length[x] - k - 2]] == 0, "advance over white", "advance over black"],
   k2 == k + 1, "hold", k2 == k, "one-site retreat", True, "longer retreat"]];
cases = Table[{move[t], Sign[dval[fr[[t + 2]]]] != Sign[dval[fr[[t + 1]]]]}, {t, 0, 299}];
Grid[Prepend[Table[{c, Count[cases, {c, _}], Count[cases, {c, True}]},
  {c, {"advance over white", "hold", "advance over black", "one-site retreat", "longer retreat"}}],
  {"move", "ticks", "sign changed"}], Frame -> All]
```

```wl
ArrayPlot[Table[Sign[dval[fr[[t + 1]]]] ArrayPad[Abs[fr[[t + 1, 2]] - fr[[t + 1, 1]]], 120 - t][[261 ;; 451]],
  {t, 0, 120}], ColorRules -> {0 -> White, 1 -> Orange, -1 -> Blue}, Frame -> False, ImageSize -> 620]
```

## How large the difference grows

The deepest term also bounds the size: $|D_t|<2^{K_t+1}$, and $2^{K_t}$ is less than twice the larger of $|D_t|$ and $|D_{t+1}|$ (`DamagePyramid.two_row_bound`). Iterating the law gives, for every N,

$$D_t=3^{-N}D_{t+N}+\tfrac{2}{3}\sum_{n<N}\frac{\Delta B_{t+n}}{3^n}.$$

A separate 96-tick estimate bounds the magnitude of D by sixteen times the sum of the next 96 absolute map differences discounted by powers of three (`DamagePyramid.Discount.discount96`). It follows that the series of $\Delta B_t/3^t$ converges exactly when its terms tend to zero, and exactly when $2^{K_t}/3^t$ tends to zero. Two thirds of its sum is then $D_0$ (`DamagePyramid.Discount.convergence_iff`, `DamagePyramid.Discount.sum_recovers`). No assumption about the speed of the front enters.

There is a single-seed flip for which the series diverges. The first 400 left diagonals of the seed repeat with period 8 from tick 501, a return the kit's later `Rule30EdgeLocation` also uses, and diagonal 399 is white from tick 501 onwards. Flip the cell at site −400 of row 800, just inside that diagonal. The cell west of the front is then always white, so the front advances on every tick, and the next cell east stays black in both copies. Hence $2^{1199}4^n<|D_n|<2^{1201}4^n$ for every n (`Ride.growth`). By the table, its sign reverses exactly at the black cells of diagonal 398. Below, $\log_2|D_n|-2n$ for the first 200 ticks.

```wl
row800 = CellularAutomaton[30, {{1}, 0}, 800][[801]];
ride = pairRun[row800, ReplacePart[row800, 401 -> 1 - row800[[401]]], 200];
MinMax[Table[N[Log2[Abs[dval[ride[[n + 1]]]]] - 2 n], {n, 0, 200}]]
```

## Scope and credit

Wolfram's 1986 paper studied how differences spread in Rule 30. The kit's `Rule30ErrorEdge` and `Rule30RootedFront`, with portal entries R30-20261105-0c74ef, R30-20261112-bf2edf, R30-20261112-ba869b and R30-20261103-e660e4, give the XOR motion and healing of the leftmost difference. The sign, the copy that is black at the front and the counts of maps are new here, as far as we found. The base −2 law is the kit's `Rule30NegabinaryTripling` (R30-20261216-00a647). That entry's nine- and thirteen-site results concern spatial bands of marks at fixed sites and a decoder with a terminal state. Here nine counts whole maps over time, with a fixed right boundary and no terminal state. Condrey's `Rule30SourceObservables` recovers a four-cell band at time one from eight ticks of three adjacent `10` sources with the fifth-cell update retained; here whole rows are read from whole `101` maps. `Rule30Diagonals` supplies the left diagonals.

To read the centre on the single seed at tick t, our method uses the maps from tick t through tick t + 8, at depths below t + 8 from the moving right edge. These results give no conclusion about periodicity of the centre column. All three prize problems remain open.

**This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

**Search.** We searched the kit's catalogue at `ff51288`, the portal's 649 entries (17 December), the kit's five open pull requests and the rule30reset prior-art files for signed damage, leftmost difference, 101 map, mask injectivity, whole mask, uncorrected tripling, discounted marks, negabinary and base −2. We found the entries above. The closest are the XOR front laws and the band results of R30-20261216-00a647.

## The formal proof

The source imports the kit's official statements, `Rule30Prize`, with `Rule30Jen` and `Rule30Diagonals`, all at the verifier's revision. It carries the base −2 definitions of `Rule30NegabinaryTripling`, which is newer than that revision. It is core Lean throughout. The finite steps are kernel checks by `decide +kernel`: the table of 1,466 history pairs with its separations, the single-change search, and the eight-tick return of the seed's first 400 left diagonals from tick 501.

```wl
Needs["Wolfram`LeanLink`"];
$Rule30PrizeKit = Environment["RULE30PRIZE_KIT"];
DirectoryQ[$Rule30PrizeKit]
```

{LEAN_IMPORT_CELL}

The formal statements, their axioms and one module-wide kernel check follow. The kernel check comes last because it resets LeanLink's elaboration state.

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
