---
Template: ComputationalEssay
Name: Sparse Rule 30 periods and the one phase where the west can change
Author: {AUTHORS}
Date: 2026-12-19
Description: A count of white ticks bounds the period of a Rule 30 column. Two changes in different phases would split the same cycle into two intervals that must each fit a shorter bound.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, periodicity, white phases, cellular automata, Lean 4]
Sources: ["[Rule 30 Prize Kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[Antipov on sparse white periods](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-5a1e53)", "[Five-pair relay](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30FivePairRelay.lean)", "[Moving wall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean)", "[Exit phase](https://github.com/WolframInstitute/Rule30PrizeKit/blob/336d661/lean/Ruliology/CellularAutomata/Rule30ExitPhase.lean)"]
---

## Where could a change hide?

Imagine a column that repeats every 20 ticks. It is white at ticks 0 and 7 of each cycle, and black at all other ticks. Compare its western neighbour with itself 20 ticks later. At how many places in that cycle can the two recordings differ?

```wl
p = 20;
whiteDates = {0, 7};
clockPicture = Graphics[Table[{
    EdgeForm[Directive[Black, AbsoluteThickness[1]]],
    If[MemberQ[whiteDates, i], White, GrayLevel[.13]],
    Rectangle[{i, 0}, {i + .92, .92}],
    Black, Text[Style[i, 11], {i + .46, -.47}]},
   {i, 0, p - 1}], ImageSize -> 590, PlotRangePadding -> .25];
clockPicture
```

Only tick 7 can carry the change, once we are one full period into the repeating tail. The gap leading into tick 0 is too long. If the column actually repeated like this, tick 7 would have to carry changes arbitrarily late, even if we compared recordings 40 or 60 ticks apart. This is a hypothetical clock. We do not assume it occurs.

## What the column can see

Call the column Y and its immediate neighbours W and E, west and east. Rule 30 gives

    W(t) = Y(t+1) XOR (Y(t) OR E(t)).

Suppose Y has positive period p from tick T. A phase is the remainder of t−T upon division by p. Compare dates one or more periods apart. On black dates two copies of W agree. On white dates they differ exactly when the two copies of E differ. We place no restriction here on E at black dates.

Take any starting row with a leftmost black cell. The masked version of Jen's theorem guarantees a disagreement on some white date after every cutoff, for any positive period lag we request. We ask where it can occur.

## Count back from one disagreement

Choose a white date v where E differs between v and v+p. Count the white ticks in any interval starting at or after T and ending at v, including v. Its length is at most B(k) when it has k whites. The interval need not start on a period boundary. This local form, called `segmentLimit`, needs only the disagreement and the repeating column.

```wl
step[b_] := b + Quotient[13 (Quotient[b, 4] + 1) + 10, 2];
bounds = Join[{0, 9, 23, 48}, NestList[step, 82, 2]];
periodCaps = ReplacePart[bounds, 4 -> 47];
Grid[Prepend[Table[{k, bounds[[k + 1]], periodCaps[[k + 1]],
    If[k == 1, "all", 10 + bounds[[k]]]}, {k, 1, 6}],
   {"Whites", "Interval bound", "Period bound", "One phase from p"}],
 Frame -> All]
```

An interval with only its final white has length at most nine. Nine consecutive preceding blacks already force the eastern neighbour to a single value, regardless of the earlier row. This explains the example. The 13-tick gap ending at tick 0 contains twelve blacks and then one white. A change there is impossible. The seven-tick gap ending at tick 7 survives this test.

For longer intervals write r for the number of initial black ticks, followed by one white and d remaining ticks through v. Put j = floor(d/4)+1. The moving-wall estimate of `Rule30WallPotential` would force agreement for the first 4j ticks starting at that first white if 2r were at least 13j+9. That would include v. Hence 2r < 13j+9, and the interval has length r+1+d. Substituting the previous interval bound for d gives the recurrence in the code. It applies after the first four white counts.

## Two finite checks that change the bounds

The kit already forces agreement after 23 ticks with at most one white or 48 ticks with at most two. These statements concern ticks strictly before v. Thus B(2) = 23 and B(3) = 48 are valid bounds.

For four whites suppose the interval had length at least 83. After the first white there are at most 48 ticks. There must be at least 28, since d ≤ 27 in the moving-wall inequality would give r ≤ 49. Two of those remaining whites must lie among the 23 ticks immediately before v. The third is v itself. The last 82 ticks before v must therefore look like this, in time order.

    58−q blacks | white | q blacks | 23 ticks containing two whites

Here q = d−24 ranges from 4 to 24. In a strip of 15 cells east of the column, allow every initial row and a fresh input bit at the far edge on each tick. For each allowed history the nearest eastern bit at v is determined. The two copies therefore agree, a contradiction. Lean checks the possible prefixes in nine groups. It can skip a branch with only black ticks remaining and at least nine of them, by the one-white bound.

For a whole period with three whites, we can do better than the interval bound. Suppose p = 48 and read backwards from v. Let a and b be the first two black run lengths. Then a ≤ 8 and a+b ≤ 21. The third length is 45−a−b.

```wl
runs = Flatten[Table[{a, b, 45 - a - b}, {a, 0, 8}, {b, 0, 21 - a}], 1];
{Length[runs], Union[Total /@ runs]}
```

Each of the 162 triples contains 45 blacks. Driving an open strip of width 13 with two turns of the same word forces the nearest eastern bit. The Lean theorem `period47` checks all cases. The second turn is essential to this proof. We keep 48 in the interval argument.

## Cut the circle twice

Suppose that changes one period apart can occur at two different phases after T+p. They need not occur in the same turn. Cut the cycle at the two phases, assigning each endpoint to the arc that ends there. Each arc has positive length and ends in a white. We can read each arc ending at its own actual change because the column repeats.

If the two arcs contain i and k−i white ticks, then

    p ≤ B(i) + B(k−i) ≤ 9 + B(k−1).

The increments of B are nondecreasing. Moving one white from the smaller count to the larger can only increase the sum, up to the split 1 and k−1. With just one white the split is impossible from the start.

Above this threshold only one white phase can carry change. The western neighbour is fixed separately on every other phase from T+p onwards. A disagreement after several turns requires one in at least one of the intervening turns at the same phase. The masked Jen theorem gives a disagreement for every prescribed positive multiple of p. They must all use the same exceptional phase. At the single-seed centre, for lag h and S ≥ T+p, a witness occurs at some starting date t with S ≤ t < 2S+h.

The same inequality rules out a shorter eventual period q, even one starting much later. Beyond both onsets, p−q is also a period. Split a p-tick interval into lengths q and p−q. Each part is a whole period, so each length is bounded by B of its own white count. This gives the forbidden split again. Hence p is least.

## Where the exit phase sits

`Rule30ExitPhase` reduces Problem 1 to a signal on a refined white phase of an eventually periodic centre. The centre is white at every return, and the cell at site −1 one tick after a return is the same on every turn. The exit signal is the cell at site +1 at the returns. For an eventual period p that module finds such a phase only for some multiple of p.

Under the condition above with p > 1, the period itself suffices. Take the single seed's centre and the exceptional phase r. Every return to r is white. The phase after r is a different phase, so the western neighbour is fixed there. Hence r is a refined white phase at stride p. Its exit signal changes arbitrarily late at every multiple of p, so it is not eventually periodic. The phase therefore lies in one of the two cases that `Rule30ExitPhase` leaves open: a black tick after the return, or a white tick after it at which site −1 differs from the next centre. On every other white phase the eastern neighbour repeats with period p from T+p. The Lean theorem `exitAtSparse` states this.

## Scope and credit

This result applies at every column when the initial row has a leftmost black cell. It gives necessary conditions on an eventual period. Proving that the single-seed centre never repeats remains open.

The backwards count builds on Yevgeniy Antipov's `Rule30SparseWhitePeriods`. We use the five-pair relay and moving-wall potential contributed by jangsa with Codex, Gareth Herbert's pulse relay, Renaud Bosdure's moving wall, Lowry's finite strip results, AIOvernight's fast images and the finite masked and window forms of Jen's theorem. The refined white phase is Tigran Nersissian's `Rule30ExitPhase`. The earlier five-pair recurrence gave 139 at four whites. The new interval argument gives 82, feeds all subsequent counts and limits which phases can change.

## The formal proof

The short computations illustrate the statement. The Lean proof checks the open strips and all inequalities, including the two-turn enumeration.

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
