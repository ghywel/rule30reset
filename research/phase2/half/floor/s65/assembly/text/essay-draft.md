---
Template: ComputationalEssay
Name: Lower bounds for bulk density in Rule 30 when long white runs are excluded
Author: {AUTHORS}
Date: 2026-12-27
Description: A large region of any Rule 30 evolution without five, six or eight adjacent white cells has lower limiting black density at least 1/2, 12/25 or 13/28, and each value is attained.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, density, white runs, periodic orbits]
Sources: ["[Mateo Molina with GPT, the sharp three-fifths bulk density bound](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2)", "[AIOvernight with Claude, no uniform density floor for the left half](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-ec5566)"]
---

## How sparse can a region be?

Take $K$ adjacent columns of a Rule 30 evolution over $N$ ticks, and let $B$ be the number of black cells
in this rectangle. Mateo Molina and GPT proved $5B \le 3KN + 8N + 2K$, so the upper limit of the density, as $K$ and
$N$ both grow, is at most $3/5$, and a periodic row attains it. There is no positive lower bound for all rows, because
the white row stays white. Long white runs make a region sparse, so we limit their length.

If no five adjacent white cells occur in any row of the rectangle, the lower limit of the density is at
least $1/2$. Without six it is at least $12/25$, and without eight at least $13/28$. All three values
are attained. The bounds hold for every initial row and from every starting tick.

The theorems are inequalities for finite $K$ and $N$. They ask that long white runs be absent from a slightly larger
region: one more tick, and $2r+1$ more columns on each side for the general bound, or five or nine more on
the right for the bounds without six or eight. If the condition holds only inside the rectangle, leave out these margins
and the last tick. That costs $O(K+N)$ cells, so the lower limits are the same.

The cell goes through all periodic evolutions on rings of 3 to 15 cells, except the white one. For each longest white run it
gives the least density that occurs, a ring where it occurs, and the bound proved here. The row of 25 cells below
attains $12/25$, with runs of five.

```wl
step[n_][v_] := BitXor[BitShiftRight[v] + 2^(n - 1) BitAnd[v, 1],
   BitOr[v, BitAnd[2 v, 2^n - 1] + BitShiftRight[v, n - 1]]];
cycles[f_, states_] := Module[{s = states, p},
   While[p = DeleteCases[Union[f[s]], 0]; Length[p] < Length[s], s = p];
   Join[Map[s[[#]] &, FindPermutation[s, f[s]][[1]]], List /@ Pick[s, f[s] - s, 0]]];
longest[n_][v_] := Max[0, Length /@ Cases[Split[Join[#, #] &[IntegerDigits[v, 2, n]]], {0, ___}]];
orbits = Flatten[Table[{Max[longest[n] /@ c], Mean[DigitCount[c, 2, 1]]/n, n}, {n, 3, 15}, {c, cycles[step[n], Range[2^n - 1]]}], 1];
bound[m_] := Which[m <= 4, 1/2, m == 5, 12/25, m <= 7, 13/28, True, 3/(Ceiling[m/2] + 4)];
TableForm[KeyValueMap[Function[{m, os}, With[{o = First[MinimalBy[os, #[[2]] &]]},
    {m, N[o[[2]]], o[[3]], N[bound[m]]}]], KeySort[GroupBy[orbits, First]]],
  TableHeadings -> {None, {"longest white run", "least density", "ring", "bound"}}]
```

## Three rows that attain the bounds

The row $\dots 0101 \dots$ never changes and has density $1/2$. A row of period 25 moves ten cells west a
tick and has density $12/25$, with white runs of at most five. The ether of Rule 30 has period 7 in space
and 4 in time, density $13/28$, and white runs of at most six.

```wl
tiles = {{1, 0}, {1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0}, {1, 0, 0, 0, 0, 0, 0}};
{Mean[Flatten[CellularAutomaton[30, #, 139]]] & /@ tiles,
 GraphicsRow[ArrayPlot[CellularAutomaton[30, PadRight[{}, Length[#] Quotient[100, Length[#]], #], 39],
     ImageSize -> 180] & /@ tiles]}
```

The bound $13/28$ covers white runs of seven, while the ether has runs of six. It is not a bound for all
periodic evolutions. This ring of 23 cells returns after 138 ticks. Its density is $21/46 \approx 0.4565$, below
$13/28 \approx 0.4643$, and its longest white run is ten. We do not know whether $13/28$ holds for
runs of eight or nine.

```wl
ring23 = {1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
rows = CellularAutomaton[30, ring23, 138];
{Last[rows] == ring23, Mean[Flatten[Most[rows]]], Max[longest[23][FromDigits[#, 2]] & /@ rows]}
```

## Why white runs decide the density

A black cell has one of the four parents $100$, $011$, $010$ and $001$. Count these triples over a large
rectangle. Up to the boundary there are as many $100$ as $001$, because each count is the pairs $00$ less the
triples $000$. The total simplifies to

$$2B - KN \approx \#100 - \#000,$$

with an error of at most $K + N$ (exactly, on a closed orbit of a ring). So a region is sparse only where triples $000$ outnumber triples $100$ by more than this error.
A maximal white run of $k \ge 2$ cells has one $100$, at its left end, and $k - 2$ triples $000$. Its excess is
$k - 3$. The cell compares the two sides on a random start and on the ring of 23 cells.

```wl
SeedRandom[1]; {T, L} = {400, 600};
a = CellularAutomaton[30, RandomInteger[1, L + 2 T + 4], T];
rect = a[[1 ;; T, T + 2 ;; T + 1 + L]];
triples[w_] := Sum[Boole[a[[t, j - 1 ;; j + 1]] == w], {t, T}, {j, T + 2, T + 1 + L}];
ring[w_] := Count[Flatten[Partition[#, 3, 1, 1] & /@ Most[rows], 1], w];
{{2 Total[rect, 2] - T L, triples[{1, 0, 0}] - triples[{0, 0, 0}], T + L},
 {2 Total[Most[rows], 2] - 138*23, ring[{1, 0, 0}] - ring[{0, 0, 0}]}}
```

Such a run pays for itself later. In the next row its two end cells turn black, so it becomes a run of $k - 2$
cells, then $k - 4$, until it is gone. A single white cell between two black ones stays white for a tick and may
join other white cells, but its excess is zero, and we count it as leaving nothing behind. For $r \ge 2$ there is a
quadratic potential $q_r$ on run lengths, zero up to length zero and nonnegative up to $2r$, with

$$q_r(k-2) - q_r(k) = (r+1)\,w(k) - (r-2)\,k,$$

where $w(k)$ is the excess, zero for $k = 1$. Add this over all runs in the rectangle. New runs can only
raise the potential, and what remains at the end is bounded by a multiple of $K$. The result is
$(r+1)(KN - 2B) \le (r-2)(KN - B)$ up to the boundary, or

$$B \ge \frac{3}{r+4}\,KN - O(K + N)$$

when no $2r+1$ adjacent white cells occur (`bulk_lower_no_white_run`). At $r = 2$ this is $1/2$. The proof
needs no finite check.

```wl
q[r_, k_] := If[EvenQ[k], 3 (k/2) (r - k/2), (r - 2) + 3 ((k - 1)/2) (r - 1 - (k - 1)/2)];
w[k_] := If[k <= 1, 0, k - 3];
q0[r_, k_] := If[k <= 0, 0, q[r, k]];
{AllTrue[Flatten[Table[q0[r, k - 2] - q0[r, k] == (r + 1) w[k] - (r - 2) k, {r, 2, 30}, {k, 1, 2 r}]], TrueQ],
 Min[Table[q0[r, k], {r, 2, 30}, {k, 0, 2 r}]]}
```

## The two bounds from patches

Without six or eight adjacent white cells the general bound gives only $3/7$ or $3/8$. The better
bounds use patches of two rows. A patch is a word of 6 or 10 cells and the word below it.
Integer potentials are charged to each word and to each pair of words that neighbouring patches
share, so that every patch satisfies one inequality. Summed over the rectangle, the potentials cancel except at
the boundary (`patch_bound`):

$$25B \ge 12KN - 30K - 31N, \qquad 28B \ge 13KN - 51K - 41N.$$

The potentials were found by linear programming, and the kernel checks every patch. `patch_bound` accepts any
condition on the words, so it can be used for other families of rows.

For very long runs a different bound grows better. Without $L$ adjacent white cells, every block of $3L$ columns and $2L+1$
ticks has a black cell near its middle, and Trevor Cappallo's `Rule30LocalBlackMass` gives a mass of black cells about each one.
The lower limit is at least $3^{\lfloor\log_2 L\rfloor}/(3^9 L(2L+1))$
(`bulk_lower_of_black_mass`), which falls like $L^{\log_2 3 - 2}$, about $L^{-0.415}$, while $3/(r+4)$ falls like $1/L$. The
constant is tiny, so this bound can be the larger one only when $L$ is at least $2^{31}$.

## Periodic columns

Two adjacent columns fix every column to their west, because $x_{i-1}(t) = x_i(t+1) \oplus (x_i(t) \lor x_{i+1}(t))$.
If both have period $P \ge 2$ and the first is not always white, no $2P - 1$ adjacent white cells occur to
their west (`Rule30PairedColumnRuns`). So the lower limit of the density there is at least $3/(P+3)$ for $P \ge 3$, at least
$1/2$ for periods 1 to 3, and at least $13/28$ for period 4.

The cell follows every pair of periodic columns west until the pairs repeat, and gives the least density for each
period, leaving out the white pair. The bounds for periods 1 to 4 are attained.

```wl
west[P_][s_] := With[{u = BitShiftRight[s, P], v = BitAnd[s, 2^P - 1]},
   2^P BitXor[BitShiftRight[u] + 2^(P - 1) BitAnd[u, 1], BitOr[u, v]] + u];
least[P_] := Min[Mean[DigitCount[BitShiftRight[#, P], 2, 1]]/P & /@ cycles[west[P], Range[4^P - 1]]];
Table[{P, least[P]}, {P, 1, 8}]
```

There is a similar estimate near the left edge of any row with a leftmost black cell. That edge moves one cell west a tick,
and the diagonals beside it settle into periods. Take a strip along the edge in which every diagonal agrees with its
value $P \ge 2$ ticks earlier. No $2P+1$ adjacent white cells occur there, two more than beside a periodic pair. So a
rectangle that stays inside the strip, with $2P+1$ columns to spare on each side, has

$$B \ge \frac{3}{P+4}\,KN - O_P(K+N)$$

(`settled_strip_bulk_lower`). For a given period such a strip has a bounded width, so this is an estimate for a finite region
and not a limit. For the shortest periods the boundary terms exceed the area.

## What is not claimed

The single seed has white runs of unknown length inside its light cone, and no limit on them is proved here. So these
bounds say nothing about the density of its centre column, which is Problem 2. A single row can also be much
sparser than a region. The kit has a ring of 14 cells with one black cell in one of its rows (AIOvernight with Claude,
`Rule30PeriodTwoNoFloor`). Our bounds need the rectangle to grow in both directions.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it
with the standard axioms only. Some kit declarations are newer than that kit, so the source carries the ones it uses.
They come from Mateo Molina's `Rule30BulkStationaryDensity`, Dusty Galindo's `Rule30ConePacking`, Trevor Cappallo's
`Rule30LocalBlackMass`, AIOvernight's `Rule30PeriodTwoLadder` (finite sums), G.P.J.W. Quint's
`Rule30AntitheticGreenAndTauberian` (the count of $100$ and $000$ at one cell) and `Rule30MultiStrainHealing` (the
checkerboard), Krzysztof Woś's `encAt_unique` in `Rule30PaddedWords`, and our `Rule30ClockNearSquares` and `Rule30SettledRepeats`.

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

* Mateo Molina with GPT, [R30-20261202-fc86a2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-fc86a2) (`Rule30BulkStationaryDensity`), for the ceiling and the counts used here.
* Trevor Cappallo with OpenAI Codex and ChatGPT, `Rule30LocalBlackMass` in the kit, for the black cells about a black cell.
* Dusty Galindo with OpenAI Codex, [R30-20261218-6db459](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-6db459) (`Rule30ConePacking`), on which that rests.
* AIOvernight with Claude, [R30-20261109-ec5566](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261109-ec5566) (`Rule30PeriodTwoNoFloor`), for sparse rows.
* G.P.J.W. Quint with Gemini, [R30-20261208-d68be4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4) (`Rule30AntitheticGreenAndTauberian`), for the count at one cell, and [R30-20261202-907516](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261202-907516) (`Rule30MultiStrainHealing`), for the checkerboard.
* Krzysztof Woś with Gemini, `Rule30PaddedWords` in the kit ([PR #531](https://github.com/WolframInstitute/Rule30PrizeKit/pull/531)), for `encAt_unique`.
* Gareth Herbert, Claude and GPT, `Rule30PairedColumnRuns` and `Rule30SettledRepeats` in the kit, for the white runs beside periodic columns and in settled strips.
* Gareth Herbert, Gemini, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/floor).
