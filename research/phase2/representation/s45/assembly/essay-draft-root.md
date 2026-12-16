---
Template: ComputationalEssay
Name: Rule 30 in base −2 is tripling corrected at isolated white cells
Author: {AUTHORS}
Date: 2026-12-16
Description: An integer formula for one tick and for arbitrary jumps. Two results on where the corrections recur and what information they carry.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, base minus two, negabinary, isolated white cells, aperiodicity, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[KDRonald3 and Claude: windows that always return](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261115-2d4add)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---

## One tick in base −2

Start with one black cell on a white line. Write 1 for black, 0 for white. At every tick read the new row from its right edge with place values 1, −2, 4, −8, 16 and so on. This keeps every bit. To recover them, take the parity of the integer, subtract that bit and divide by −2. Repeat.

The first four integers are 1, 3, 9 and 27. Then the row `1101111` contains a white cell with black neighbours. Its left neighbour has weight −32. The next integer is three times 27 minus twice −32, giving 145.

```wl
nextRow[r_] := Module[{p = Join[{0, 0}, r, {0, 0}]},
  Map[BitXor[#[[1]], BitOr[#[[2]], #[[3]]]] &, Partition[p, 3, 1]]];
rowValue[r_] := Fold[-2 #1 + #2 &, 0, r];
marks[r_] := Table[Boole[Take[Join[r, {0, 0}], {j, j + 2}] == {1, 0, 1}], {j, Length[r]}];
rows = NestList[nextRow, {1}, 64];
Grid[Prepend[Table[With[{r = rows[[t + 1]]},
  {t, Row[r], rowValue[r], rowValue[marks[r]], rowValue[rows[[t + 2]]]}],
  {t, 0, 7}], {"tick", "row", "integer", "101 sum", "next integer"}], Frame -> All]
```

Here each orange cell is the white middle of a 101. Every orange cell contributes one correction at the black cell immediately to its left. Overlaps count. The vertical line passes through the starting site.

```wl
coloured[r_] := r + 2 RotateRight[marks[r]];
ArrayPlot[Table[ArrayPad[coloured[rows[[t + 1]]], 32 - t], {t, 0, 32}],
 ColorRules -> {0 -> White, 1 -> Black, 2 -> Orange}, Frame -> False,
 Epilog -> {Blue, Thin, Line[{{32.5, 0}, {32.5, 33}}]}, ImageSize -> 620]
```

## Why this base works

Let z be a place multiplier. Use X for the weighted row, A for the weighted positions of adjacent black pairs and B for the weighted positions of 101. In each case put the weight on the leftmost bit. The right edge moves one place right during the update. Expanding the eight possible neighbourhoods with ordinary integer arithmetic gives

$$X_{\mathrm{next}}=(1+z+z^2)X-(2+z)A-2B.$$

At z = −2 the coefficient of A vanishes. What remains is the exact formula $X_{t+1}=3X_t-2B_t$ (`negabinary_tick`). Summing the contributions at their proper ages gives `negabinary_jump`.

$$X_{t+h}=3^hX_t-2\sum_{s=0}^{h-1}3^{h-1-s}B_{t+s}.$$

The formal proof works directly at −2. It assigns a small term to each shared edge. The two copies of each shared edge cancel, and white padding removes the outside terms.

## How long does pure tripling agree?

Number places from zero at the right. Agreement on the first m places is congruence modulo $2^m$. For every positive jump h divisible by eight, let r count the trailing zeros in its binary expansion. For every starting time, the first wrong place is exactly r + 2 (`negabinary_first_miss`).

```wl
firstWrong[t_, h_] := IntegerExponent[Abs[rowValue[rows[[t+h+1]]] - 3^h rowValue[rows[[t+1]]]], 2];
Table[Table[firstWrong[t, h], {h, {8, 16, 24, 32}}], {t, 0, 4}]
```

Each row of that table is 5, 6, 5, 7. The first six diagonals from the right repeat after eight ticks. Each further place at most doubles the period by the kit's Rule30RightPeriods. Thus the actual row returns in the first r + 3 places. By successive squaring, the power of three minus one has exactly r + 2 factors of two. Multiplying by the old row, which is odd, preserves that count. This locates a discrepancy near the edge. It says nothing about whether the centre is right.

## Can a fixed region stop needing corrections?

In every nine consecutive fixed sites and after any starting time, some later or current row has a 101 centred at one of those sites (`hole_every_nine`). The site can vary. Examine eleven bits, allowing arbitrary colours outside them. For a step that avoids 101 on both rows, an integer rank decreases or stays constant. In the latter case the first ten bits alone determine their next ten values. The formal proof checks this finite statement. Permanent avoidance would eventually leave the rank constant. A finite deterministic sequence of ten-bit words must eventually repeat. This would make two adjacent columns periodic together, contrary to Jen's theorem.

## Reading the marks backwards

Consider fifteen consecutive cells, observed only at the thirteen interior sites. At each site record whether it is the white middle of a 101. Save a terminal state consisting of the first fourteen cells and the OR of the last two. Why use an OR? When the fourteenth cell is black, changing the last bit cannot change whether the last triple is 101.

Six consecutive records ending at tick t and the state at tick t + 1 determine the state at t. To see what the finite check must exclude, imagine two histories sharing those six records and the terminal state but disagreeing one step earlier. Starting at the terminal end, choose the easternmost parent in each window and the cell just beyond it. Each other parent follows in order because the left input to Rule 30 is invertible. Restrict the pairs at each age to those with matching records. No ambiguous pair survives all six.

The kernel checks 32,768 candidate terminal rows together. For each of the fifteen cell positions, one large integer has a bit for every possible terminal row. Each bitwise operation carries out the corresponding Boolean operation on all those rows. A proof that selecting any one bit gives the single-row circuit connects this parallel calculation to the individual histories. A separate argument identifies the words in the circuit with actual windows of Rule 30. No external solver supplies a premise.

If all thirteen indicator streams eventually repeated, take a common period P and sample terminal states every P ticks. Some state repeats. By finiteness, one positive separation in multiples of P occurs arbitrarily late. Run the backwards implication from each matching pair. That same separation must hold throughout the tail after the first five records. This again contradicts Jen. Hence one indicator in every thirteen consecutive sites fails to be eventually periodic (`aperiodic_101_in_thirteen`).

## Scope and credit

Molina's Rule30SignedClusterInverse evaluates an integer identity for the sum of a row and its image. Here the base cancels the adjacent-pair term in the difference from tripling. The finite avoidance argument follows KDRonald3 and Claude's earlier work on recurrent three-cell windows and the kit's band results. Molina's Rule30FourBondAperiodicity studies pairs of black neighbours. The backwards argument here uses the occurrences of a single isolated white between two black cells. The catalogue also uses parallel bit calculations in Cappallo's Rule30EvasivenessCertificate and Molina's Rule30JointCapacity.

The marks carry enough information to obstruct periodicity in each band. A particular site, including the centre, can still escape that conclusion. Summing corrections with their weights also leaves the problem of obtaining the needed information cheaply. All three prize problems remain open.

**This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

**Search.** We searched the kit's catalogue at `ea4a457`, the portal's 617 entries (16 December), the kit's 20 open pull requests and the rule30reset prior-art files for negabinary, base −2, tripling, isolated white, horizontal 101, 101 indicator and backwards decoder. We found the entries above; the closest are Molina's signed cluster identity and the band results.

## The formal proof

The source imports the kit root `Rule30PrizeKit`, which brings the official statements, with the catalogue modules `Rule30RightPeriods` and `Rule30Jen`, all at the verifier's revision. The root also brings Mathlib, through the kit's equivalent forms. The proof is written in core Lean, but with Mathlib in scope Lean elaborates powers, orders and some simplification steps through Mathlib's instances and lemmas; with `Rule30Prize` in place of the root, the proof compiles without Mathlib. The two finite steps are kernel checks by `decide +kernel`: the eleven-cell avoidance law, and one bit-sliced evaluation of the backward decoder on all 32,768 terminal rows.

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
