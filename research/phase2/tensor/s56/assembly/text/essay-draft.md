---
Template: ComputationalEssay
Name: Consecutive Rule 30 windows that rule out every short period
Author: {AUTHORS}
Date: 2026-12-27
Description: From every date on, a Rule 30 column soon shows several windows in a row that refuse every short period, even if the guessed period changes with each window.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodicity, repeats, overlapping windows]
Sources: ["[Trevor Cappallo, Rule30EdgeLocation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797)", "[Our earlier entry on driven columns](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-57f791)", "[Fine and Wilf, Uniqueness theorems for periodic functions](https://doi.org/10.1090/S0002-9939-1965-0174934-9)"]
---

## A guess that may change at every step

Problem 1 asks whether the centre column of Rule 30 ever becomes periodic. Suppose someone looks at the column through a small window and
names a period that fits what they see. When the window moves on, they may name another. Can they always find one?

Start with one black cell. Record 2 when the centre is black. When it is white, record 1 if the cell to its right is black
and 0 if it is white. This says the same as the centre together with the OR of the two cells. A window has period $p$ if any two of its readings $p$ apart
agree. The table gives the least period of a few windows of five readings.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 1500];
mid = Quotient[Length[First[rows]] + 1, 2];
record = MapThread[If[#1 == 1, 2, #2] &, {rows[[All, mid]], rows[[All, mid + 1]]}];
least[x_] := SelectFirst[Range[Length[x]], Drop[x, #] == Drop[x, -#] &];
Grid[Prepend[Table[{s, StringJoin[ToString /@ record[[s + 1 ;; s + 5]]], least[record[[s + 1 ;; s + 5]]]}, {s, 54, 59}],
  {"start", "record", "least period"}], Frame -> All]
```

The windows at 57, 58 and 59 refuse periods 1 and 2, three in a row.

## The main result

Take a column of any Rule 30 history whose leftmost black cell starts $d$ cells to the west. For the centre of the
single seed $d = 0$. The history has to follow the rule only in the columns west of the recorded one, and anything may happen further
east. For every date $a$, every $Q \ge 2$ and every $L \ge 1$ there is a start $s$ with

$$a \le s \le 2a + L + d$$

such that the $L$ windows of width $2Q-2+L$ starting at $s, s+1, \dots, s+L-1$ each refuse all periods from 1 to $Q$ (`run`).

The deadline does not depend on $Q$, and no assumption is made about the column. For example, take $a = 0$, $Q = 28$ and $L = 14$.
One of the first 15 starts begins 14 consecutive windows of 68 readings, and none of them has a period up to 28.

At the very beginning, the single seed uses up all the room. Its record starts 22022, which has period 3. Take $a = 0$, $Q = 3$ and $L = 1$. The theorem then allows the starts 0 and 1, and
width 5. The window at 0 has period 3, so an earlier deadline would be false. Both windows of width 4 have period 3 as well, so a smaller width would be false (`run_sharp`).

```wl
fits[s_, w_, p_] := With[{x = record[[s + 1 ;; s + w]]}, Drop[x, p] == Drop[x, -p]];
{record[[1 ;; 6]], fits[0, 5, 3], fits[0, 4, 3], fits[1, 4, 3], Table[fits[1, 5, p], {p, 1, 3}]}
```

In practice the seed does far better than the theorem. The next table takes every date $a$ below 1000 and gives the longest wait $s - a$.

```wl
wait[q_, l_] := Module[{w = 2 q - 2 + l, bad, runs},
   bad = Table[NoneTrue[Range[q], fits[s, w, #] &], {s, 0, 1100}];
   runs = Select[Range[0, 1100 - l], And @@ bad[[# + 1 ;; # + l]] &];
   Max[Table[SelectFirst[runs, # >= a &] - a, {a, 0, 999}]]];
Grid[Prepend[Table[{q, l, 2 q - 2 + l, wait[q, l]}, {q, {2, 3, 5, 10}}, {l, {1, 4}}] // Flatten[#, 1] &, {"Q", "L", "width", "longest wait"}], Frame -> All]
```

## How long can a block repeat?

The proof starts from repeats. Let the block of $n$ readings from $s$ also occur from an earlier date $u$. The readings of a column and its
mask determine the columns to the west, one tick shorter each time. So a repeat of the record is also a repeat of a
triangle to the west. If it reached the left edge of the later row, that black cell would also stand in the earlier row, outside its edge. This is Jen's argument, and it gives
$n \le s + d$.

We save more by looking behind the edge. There the first 87,866 diagonals have period 16 from date 177,575 on, whatever the initial row
(`Rule30FourFronts`). Trevor Cappallo showed that a short word of such a settled region tells how far from the edge it stands (`locate`). So the copies of it in two
rows cannot stand at the same sites, and the repeat has to stop before it reaches them. This gives

$$n + D \le s + d$$

for all $D \le 87835$ from date 265,441 on, whatever the earlier date $u$ is. For larger $D$ there are two cases. A small lag $s-u$ is a period
of bounded size, and our [earlier entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-57f791) limits how long the record can keep it. With a large lag, the later row has a black cell at a depth
between $D$ and $s-u$, where the earlier row is still white. So every $D$ has an explicit date that serves all $u$ (`repeat_deficit`), though a very large one beyond 87,835.

For the single seed, the kit had $n + 384 \le s$ from date 900 (`Rule30EdgeLocation.singleton_deficit`), and BigOtis had shown that some date exists for each $D$ (`joint_early` in `Rule30Orbit`).

```wl
longest[s_] := Max[Table[Module[{n = 0}, While[record[[s + n + 1]] == record[[u + n + 1]], n++]; n], {u, 0, s - 1}]];
ListPlot[Table[{s, longest[s]}, {s, 1, 400}], AxesLabel -> {"s", "longest repeat"}, ImageSize -> 450]
```

The longest repeats actually seen in the seed grow very slowly, like those of a random sequence. The bound is a line of slope 1.

## From one disagreement to whole windows

So every period $p$ fails somewhere, in the sense that two readings $p$ apart differ, and the bound says by when. These failures may lie at different places for different
periods. We want whole windows that refuse all periods together.

Suppose instead that among any $L$ consecutive starts there is a window that accepts some period up to $Q$. Take the first such window, with
period $p$. The next one overlaps it in at least $2Q-2$ readings, and has some period $q$. If $q = p$ then the period continues.
If not, the overlap has both periods and its length is at least $p + q - \gcd(p, q)$. By the Fine–Wilf theorem it has period $\gcd(p,q)$ (`fine_wilf`), and then
$p$ continues across the second window too. So $p$ continues to the end. But there was a failure of $p$ on the way.

This works for any sequence, and for any set of periods in which distinct $p$ and $q$ satisfy $p + q - \gcd(p,q) \le M$. The width is then $M + L$
(`moving_periods`). For even periods up to $Q$, for example, two readings fewer are enough. For all periods up to $Q$ the width $2Q - 2 + L$ cannot be lowered in this general step (`moving_periods_sharp`). Put
black cells $Q$ apart, and then $Q-1$ apart.

```wl
pulse[q_, l_] := Table[Boole[(n < l + q && Mod[l + q - 1 - n, q] == 0) || (n >= l + q - 1 && Mod[n - l - q + 1, q - 1] == 0)], {n, 0, 6 q + 6 l}];
accepts[x_, s_, w_, q_] := AnyTrue[Range[q], Drop[x[[s + 1 ;; s + w]], #] == Drop[x[[s + 1 ;; s + w]], -#] &];
Table[{q, l, And @@ Table[Or @@ Table[accepts[pulse[q, l], j, 2 q - 3 + l, q], {j, s, s + l - 1}], {s, 0, 3 q}]}, {q, 2, 6}, {l, 1, 4}] // Flatten[#, 1] &
```

## Later runs come sooner

Feeding the repeat bound into this step gives $s + D \le 2a + L + d + 1$ as soon as $a + L$ passes the date for $D$ (`run_late`). So from $a + L = 265441$ on, the
run starts 87,834 ticks before the general deadline, and any fixed saving comes in the end. The date does not depend on $Q$ or $L$. If it may depend on $Q$, the saving grows like
$14 \lfloor \log_2 (a+L-1) \rfloor$ (`run_log`). This is the logarithm of the same earlier
entry, which rests on Dusty Galindo's reusable diagonals and on the reset bounds of G.P.J.W. Quint.

## The neighbour alone

For Problem 1 we would assume that the centre has some period $r$. Then a disagreement in the record cannot come from the centre. It
has to be in the next column, at a white date of the centre. Group those readings by cycles of length $r$. The $L$ windows then refuse every
period of up to $Q$ cycles, and the last of them begins by date $2u + d + 2r - D$, where $u = T + r(a+L-1)$ (`eastern_run`, `eastern_run_log`). The centre needs this period only on
the finite stretch that is read. The history can be driven from the east in any way.

So a periodic centre would need a neighbour that keeps refusing every short period, in long runs of windows, at dates we can name. That is no
contradiction yet. We have not shown that the neighbour must keep any period.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the
standard axioms only. Many kit modules are newer than that kit, so the source carries the declarations it uses from
them. They come from Trevor Cappallo's `Rule30EdgeLocation` and `Rule30ForcingSets`, G.P.J.W. Quint's `Rule30DoublingLanes` and `Rule30FirstLossBounds`, Dusty Galindo's `Rule30ReusableWire`,
Mateo Molina's `Rule30EffectiveCyclicStrips`, and our modules on driven columns and on the clock behind the edge. Two long finite checks in `Rule30FirstLossBounds` are evaluated in stages to fit the
verifier's stack.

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

* Trevor Cappallo with OpenAI Codex, [R30-20261215-493797](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797) (`Rule30EdgeLocation`), for the settled region behind every left edge and the first repeat deficit.
* BigOtis with OpenAI Codex, `joint_early` in the kit's `Rule30Orbit`, for a deficit of any size at the single seed.
* George Mamaladze, [R30-20261215-7c3456](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-7c3456), and Mateo Molina, [R30-20261215-ffb4cc](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-ffb4cc), for sharp repeat bounds at particular lags.
* Dusty Galindo with OpenAI Codex, [R30-20261206-b5fe6a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a), and G.P.J.W. Quint with Gemini, [R30-20261124-8815ca](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-8815ca), for the clocks.
* Erica Jen, [Aperiodicity in one-dimensional cellular automata](https://www.osti.gov/biblio/7230855).
* N. J. Fine and H. S. Wilf, [Uniqueness theorems for periodic functions](https://doi.org/10.1090/S0002-9939-1965-0174934-9).
* Gareth Herbert, GPT, Gemini and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/s56).
