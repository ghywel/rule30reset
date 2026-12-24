---
Template: ComputationalEssay
Name: How a settled western clock limits black runs and periodic windows in Rule 30
Author: {AUTHORS}
Date: 2026-12-24
Description: Two western diagonals that keep one period limit black runs, coupled period-three and period-four windows, and masked periodic windows.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, black runs, periodic windows, left diagonals]
Sources: ["[Accelerated period transfer](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85)", "[The settled western edge and white runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)", "[Clock and reach bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388)", "[Rule30ClockBudgetMargins](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)", "[Edge location](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797)", "[Alternating preimages](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-85dfc4)", "[Reusable wire](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a)", "[Driven windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7)", "[White spacing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean)"]
---

## The question

Start Rule 30 with one black cell and watch the centre column. Could it
stay black for a long time, or repeat a short pattern such as 0011 for a
long time? Problem 1 asks whether it can repeat forever. Here we ask how
long a repeat can last if it starts at age a.

The answer comes from far to the west. Read each row from its leftmost
black cell, which moves one site west per tick. The cell at distance j
from it traces a **western diagonal**, or wheel, and every wheel
eventually repeats. In an [earlier essay](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59)
two neighbouring wheels that keep one period limited the *white* runs in
any column. We now do the same for black runs and for repeating words.

Write g(a) = ⌊log₂ a⌋ − ⌊log₂⌊log₂ a⌋⌋. It grows like the logarithm of a.

* **A black run of length L at the seed's centre.** The kit has
  5L + 18⌊log₂⌊log₂ a⌋⌋ ≤ 3a + 51.
  [Wan Jiawen, Gemini Helium and GPT 6.3 Astra](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85)
  have 5L + 18r < 3a + 28 when 64(r+1)·2ʳ ≤ a. Here
  5L + 84g(a) + 262,699 ≤ 3a, for a ≥ 262,144.
* **The word 0011 at the centre from age T.** In the kit a cell beside it
  must turn black after a few ticks more than T. Let N be T − 28g(T) − 87,536 rounded up to a multiple of 4. If the
  centre follows the word through tick T + N, then column 1 or 2 is
  black at that tick.
* **The centre and its OR with column 1, both of period p on [a, b).** In
  the kit b falls short of 2a by 3⌊log₂ a⌋. Here it does so by 14⌊log₂ a⌋.
  Both hold up to a constant that depends on p.

The bound of Wan Jiawen and collaborators was the first logarithmic
margin for black runs, and it starts at much earlier ages than ours. We
also use their main idea, described below.

Each result needs only a leftmost black cell in the starting row. The
rest of that row may be anything. For black runs the column may be any
column in a stated range. The seed's centre is one case.

## What a black run leaves behind

Suppose a column is black for L ticks from tick a. Go back s ticks and
walk d cells west of the column. For 4s ≤ d < s + L the cell there is
black exactly when d is even. The row before a black run is an
**alternating stripe**. This is `black_tail_sync` of Mateo Molina and
collaborators.

The picture shows one. We take a row that alternates for 24 cells to the
west of a marked column and has random cells elsewhere, and solve for
eight earlier rows. The blue cells are the ones the formula fixes.

```wl
SeedRandom[30];
n = 100; mark = 60;
start = RandomInteger[1, n];
Do[start[[mark - d]] = Boole[EvenQ[d]], {d, 0, 24}];
before[row_] := Module[{q = RandomInteger[1, n + 1]},
   Do[q[[j - 1]] = Mod[row[[j]] + Max[q[[j]], q[[j + 1]]], 2], {j, n, 2, -1}]; Most[q]];
next[row_] := Mod[ArrayPad[row, {1, -1}] + MapThread[Max, {row, ArrayPad[row, {-1, 1}]}], 2];
earlier = Reverse[NestList[before, start, 8]];
history = Join[Most[earlier], NestList[next, start, 24]];
runLength = LengthWhile[history[[9 ;;, mark]], # == 1 &];
fixed[s_, d_] := 4 s <= d < s + runLength;
wedge = Flatten[Table[If[fixed[s, d], {{s, d}}, Nothing], {s, 0, 8}, {d, 0, 32}], 2];
Graphics[{
  Table[With[{s = 9 - t, d = mark - x},
    {EdgeForm[GrayLevel[.85]],
     FaceForm[Which[s >= 0 && fixed[s, d], If[history[[t, x]] == 1, RGBColor[0, .38, .78], RGBColor[.8, .89, 1]],
       history[[t, x]] == 1, GrayLevel[.25], True, White]],
     Rectangle[{x, -t}]}], {t, 1, 18}, {x, 27, 68}],
  {FaceForm[None], EdgeForm[Directive[RGBColor[.88, .32, .05], AbsoluteThickness[2]]],
   Rectangle[{mark, -18}, {mark + 1, -8}]}},
 ImageSize -> 580, Background -> White]
```

Time runs downwards. The orange box is the start of the black run. We can
check the formula in the picture and count the cells it fixes.

```wl
{runLength, Length[wedge],
 AllTrue[wedge, history[[9 - #[[1]], mark - #[[2]]]] == Boole[EvenQ[#[[2]]]] &]}
```

## Carrying a clock through the stripe

Suppose wheels k−1 and k repeat every p ticks from tick T. We call this a
clock. Lowry's reset moves it on: if wheel k is black at some tick, then
wheel k+1 no longer depends on its own past, and it takes the clock too.

One black cell moves the clock one wheel. If every wheel cost a whole
period, crossing 4p wheels would cost 4p² ticks. But if wheels k, k+1,
k+2, … are black at *later and later* ticks, one period is enough for all
of them (`lap`). The stripe supplies such cells. Counted in wheels it
moves east and widens as time passes, so the farther the clock has gone,
the longer the next chain of black cells is. After every two laps the distance crossed has doubled
(`climb`), and 4p wheels cost only about 2 log₂ p laps.

This is where the batch transfer of Wan Jiawen and collaborators enters.
They reduced the settling time from p² to p log p in this way for the
seed. Here it starts from any two neighbouring wheels with one period, at
any date, in any row with a leftmost black cell.

**The contradiction.** Once the clock has crossed 4p wheels, look at one
row of the stripe. Two words of 2p cells, one of them two cells farther
east, are equal because the stripe repeats every two cells. Both end at
wheels that keep the clock. Trevor Cappallo's
[location theorem](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797)
says that such a word tells its distance from the western edge. The two
distances differ by two, so the stripe cannot reach that far west.

This gives the local theorem (`black_run_of_pair`). Let k ≥ 3 and
0 < p ≤ 2ᵉ, and let wheels k−1 and k have period p from T. If

$$5(T+(2e+9)p)+m\le 5a+k,\qquad k+10p+10\le m,$$

then a black run of length L that starts at age a and distance m satisfies

$$5L+3k\le 3m+23.$$

It is enough that two rows, at ticks T and T + p, agree in their first
k + 1 cells (`black_run_of_return`). Read backwards, a longer black run
proves that the two rows differ somewhere in those cells
(`black_forced_disagreement`).

For example, the seed's rows at ticks 257,951 and 257,983 agree through
position 194,072. This was computed outside the proof. With p = 32 and
e = 5 the theorem applies at the centre from age 274,681. There it limits
a black run to 48,370 ticks. The kit's bound for the same age is 164,804.

## How much of the west is certain?

The earlier essay proved that, for every row with a leftmost black cell
and every n ≥ 0, the wheels up to K(n) repeat with period P(n) from T(n):

$$P(n)=2^{4+n},\quad K(n)=87866+23n+5\max(n-8,0),\quad T(n)=176679+56\,P(n).$$

It rests on Quint and Gemini's bounds for the gaps between white wheels,
and on two gap checks by Yevgeniy Antipov.

Each step in n adds 23 or 28 wheels and doubles the period. White runs
needed about 4p² ticks, so p could grow only like the square root of a.
Now p log p is enough, and p grows almost like a itself. This doubles the
number of steps, except for the small correction ⌊log₂⌊log₂ a⌋⌋. Three
times 28 is the coefficient 84.

The uniform theorem (`every_column_black`) covers age a and distance m
with a ≤ 2m, m ≤ 2a and m + 1,048,576 ≤ 5a:

$$5L+84\,g(a)+262699\le 3m.$$

At the centre m = a, so it holds from a = 262,144 (`seed_black_log`).

```wl
g[a_] := Floor[Log2[a]] - Floor[Log2[Floor[Log2[a]]]];
a0 = 2^18;
<|"black run at 262,144, here" -> Quotient[3 a0 - 84 g[a0] - 262699, 5],
  "Wan Jiawen and collaborators" -> With[{r = Max[Select[Range[20], 64 (# + 1) 2^# <= a0 &]]}, Quotient[3 a0 + 27 - 18 r, 5]],
  "kit, log-log" -> Quotient[3 a0 + 51 - 18 Floor[Log2[Floor[Log2[a0]]]], 5],
  "0011 at T = 262,144" -> 4 Ceiling[(a0 - 28 g[a0] - 87536)/4],
  "local example" -> {Ceiling[(5 (257951 + 19*32) - 194072)/4], Quotient[3*274681 + 23 - 3*194072, 5]}|>
```

Most of the gain at this age is the constant 262,699. The logarithm takes
over only at very large ages.

## Repeating words at the centre

Suppose the centre follows 0011 from age T. The kit shows what happens if
no cell beside it turns black at the right moment: the row to the west
must then agree, farther out the longer the word lasts, with one fixed
Rule 30 pattern that repeats every seven cells in space. For 011 and 001 the same holds with a pattern that
repeats every twelve cells. The older bounds follow this pattern to the
western edge, where it must fail.

It has to fail sooner, by the same argument as before. In these patterns
no diagonal stays white for long. Going down and to the left, we wait at
most 5 ticks for a black cell in the first pattern and at most 3 in the
second. So one lap crosses more wheels the deeper the match goes, and the
clock climbs as it did in the stripe. Two equal words, now 7 or 12 cells
apart, contradict the location theorem again.

```wl
rule30[a_, b_, c_] := BitXor[a, BitOr[b, c]];
ring[r_] := MapThread[rule30, {RotateRight[r], r, RotateLeft[r]}];
longestWait[row_] := Module[{q = Length[row], rows},
   rows = NestList[ring, row, 40];
   Max[Table[FirstPosition[Table[rows[[t + r + 1, Mod[j - r, q] + 1]], {r, 0, 28}], 1][[1]] - 1,
     {t, 0, 11}, {j, 0, q - 1}]]];
{longestWait[{1, 0, 0, 0, 0, 0, 0}], longestWait[{1, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0}]}
```

The theorem behind this works for every repeating row
(`periodic_row_of_pair`): for any spatial period q, any longest wait w and
any clock p. The words are cases of it. Let the starting row have its
leftmost black cell at −W, and let T ≥ 262,144.

* **0011** (`coupled_enters_0011_log`). If the centre follows 0011 from T through
  T + N inclusive, N is a multiple of 4 and N ≥ W + T − 28g(T) − 87,536,
  then column 1 or column 2 is black at tick T + N. For the seed W = 0
  (`centre_0011_coupled_log`). If the word goes on forever, column 1 is
  black, black and white in the next three phases, from an age below 2T
  (`skeleton_0011_coupled_log`).
* **011** (`constant_gate_011_log`). Column 1, read every third tick,
  cannot keep one colour for r readings unless
  3r + 28g(T) + 87,541 ≤ W + T.

For 001 and 011 the kit has fourteen-cell traps that the row east of the
centre must enter. The bounds for entering them drop in the same way, to
W + T − 28g(T) − 87,480 and W + T − 28g(T) − 87,084. Those six theorems use
large tables that the portal's verifier does not have, so they are **not
part of this submission's proof**. They are checked against the current
kit in [a separate file](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s58/assembly/kit/Rule30CoupledClockEntry.lean).

## Any period, with a mask

For a general period p the pattern to the west is not known in advance.
We ask for a little more: the centre has period p on [a, b), and so does
the OR of the centre with column 1. Everything east of the centre may
follow any rule at all. From those two periodic traces we reconstruct a
reference row of spatial period q ≤ 4ᵖ. At tick a the genuine row agrees
with it on a western interval determined by the length of the window.

Such a pattern can have a wheel that stays white, so the climb above is
not available. Here is an example, eight cells wide. Its last wheel never
turns black.

```wl
move[w_] := Table[rule30[w[[Mod[i - 2, 8] + 1]], w[[Mod[i - 1, 8] + 1]], w[[i + 1]]], {i, 0, 7}];
cycle = NestList[move, {1, 1, 1, 0, 0, 0, 0, 0}, 5];
{First[cycle] === Last[cycle], Most[cycle][[All, 8]]}
```

There are two cases (`prefix_or_anchor` in the proof). If the clock crosses the
next wheels, two equal words contradict the location theorem as before.
If it does not, some wheel turns white for good, and the wheel two places
farther east stays black for good. Dusty Galindo's
[reusable wire](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a)
needs exactly one such black wheel to carry the pattern back to the
western edge, where it fails.

The result (`leftmost_masked_margin_log_fourteen`) holds for every p ≥ 1
and every a ≥ 2²ᵖ⁺¹⁸, with the leftmost black cell d places west of the
centre at the start:

$$b+14\lfloor\log_2 a\rfloor+87558\le 2a+28p+2p\,4^p+d.$$

For the seed, d = 0 (`free_masked_margin_log_fourteen`). The older
[bound for driven windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7)
has coefficient 3. For p = 3 it starts at age 2⁵²⁷. The new one starts at
2²⁴, where the window already ends 87,426 ticks before 2a + d.

The proof budgets a full period per wheel here, giving coefficient 14.

## What this does not show

These bounds limit how long a repeat can last after it starts. A repeat of
length close to a is still allowed at every age. So they do not exclude an
eventual period of the centre, and Problem 1 remains open.

## What was checked

The Lean source below is the submission. It compiles against the
verifier's kit, and the kernel accepts it with the standard axioms only.
It carries the declarations it uses from newer kit modules, each with its
author. Two gap checks are evaluated in stages, so that the kernel check
below runs inside this notebook.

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

* Wan Jiawen, Gemini Helium and GPT 6.3 Astra, [Accelerated period transfer and logarithmic margins for center runs](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-00ce85). The first logarithmic black-run margin at the seed's centre, and the batch transfer.
* Gareth Herbert, Claude and GPT, [How far the settled western edge reaches into a white run](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-50be59) and [driven windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7).
* Yevgeniy Antipov, [Clock and reach bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-3d4388) and [Rule30ClockBudgetMargins (PR 504)](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504). The two gap checks.
* Trevor Cappallo, [How far is the left edge of Rule 30?](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797) The location theorem.
* Mateo Molina and collaborators, [alternating preimages](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261201-85dfc4). Dusty Galindo, [reusable wire](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a).
* Prize Kit modules: [Rule30WhiteSpacing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30WhiteSpacing.lean) by @AIOvernight, Rule30PeriodThreeCoupledEntry by bair82, Rule30PeriodFourCoupled0011, Rule30AgedLeftDiagonals by Troy Lowry, and Rule30FirstLossBounds by G.P.J.W. Quint and Gemini.
