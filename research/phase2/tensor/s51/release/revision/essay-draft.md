---
Template: ComputationalEssay
Name: Three cells beside the centre detect the exact transition into any Rule 30 period
Author: {AUTHORS}
Date: 2026-12-21
Description: Three sites beside the centre detect the onset of every odd period. For even periods the test works unless the centre is eventually white.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, eventual periodicity, onset, local test, Lean 4]
Sources: ["[Rule 30 Prize Kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[When can the western neighbor of a Rule 30 clock make its last error?](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-28e511)", "[One column shows when a right half of Rule 30 has entered the gate trap](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261124-4eb126)", "[Five columns suffice for all four temporal pairs in Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-9dff17)"]
---

## A test that never reads the centre

Start Rule 30 from any row of black (1) and white (0) cells. Each tick replaces a cell by its left neighbour XOR the OR of itself and its right neighbour. Call site 0 the centre $C$, and read three cells beside it: $L$ at $-2$, $W$ at $-1$ and $E$ at $+1$.

Each tick gives a **report**, a parity of two centre colours, without looking at the centre (`read`).

* If $E(t)$ is white, then $C(t+1) = W(t) \oplus C(t)$, so $W(t)$ is the parity of $C(t)$ and $C(t+1)$.
* If $E(t)$ is black, then $C(t+1) = \lnot W(t)$, and one more step gives $L(t) \oplus \lnot W(t)$ as the parity of $C(t)$ and $C(t+2)$.

The east cell chooses how far a report reaches before either centre colour is known.

## Each window chooses its own trial

To test a positive period $p$, take a window of $n$ consecutive reports from tick $s$. It **fits** if some $p$-periodic trial sequence passes all of them. Put the $p$ phases on a circle and join the two phases of each report. The window fits unless some loop asks for an odd number of colour changes. A window may use either colour orientation, and different windows may use unrelated trials.

For odd $p$, every window of $p+1$ reports from $s$ on fits **exactly** when the centre has period $p$ from $s$. This holds for every initial row (`odd_iff`), and for $p = 1$ a single report suffices (`one_iff`). For every $p$, windows of $p+2$ reports suffice when the centre is not eventually white (`local_iff`). Under these conditions, if the centre has period $p$ from a first tick $T > 0$, the window starting at $T-1$ fails and every later one fits. The last failure locates the onset. A single successful window gives no guarantee about the rest of the history.

The cell below reads the single seed for 300 ticks and tests the windows of $p+2$ reports starting at ticks 0 to 199, for $p$ from 1 to 8. Orange marks a failing window. The first output checks the report identity against the centre itself. The second is the fraction of windows that fail.

```wl
r30[l_, c_, r_] := BitXor[l, BitOr[c, r]];
(* the report at t: its destination and its parity, read from L, W and E only *)
reports[d_] := Table[If[d["E"][[t + 1]] == 1, {t + 2, BitXor[d["L"][[t + 1]], 1 - d["W"][[t + 1]]]},
    {t + 1, d["W"][[t + 1]]}], {t, 0, Length[d["L"]] - 1}];
fits[rep_, n_, s_, p_] := AnyTrue[Tuples[{0, 1}, p], Function[a, AllTrue[Range[s, s + n - 1],
     BitXor[a[[Mod[#, p] + 1]], a[[Mod[rep[[# + 1, 1]], p] + 1]]] == rep[[# + 1, 2]] &]]];
T = 300;
ca = CellularAutomaton[30, {{1}, 0}, T];
seed = <|"L" -> ca[[All, T - 1]], "W" -> ca[[All, T]], "C" -> ca[[All, T + 1]], "E" -> ca[[All, T + 2]]|>;
rep = reports[seed];
fail = Table[Boole[! fits[rep, p + 2, s, p]], {p, 1, 8}, {s, 0, 199}];
{AllTrue[Range[0, T - 2], rep[[# + 1, 2]] == BitXor[seed["C"][[# + 1]], seed["C"][[rep[[# + 1, 1]] + 1]]] &],
 N[Mean[Flatten[fail]], 3],
 ArrayPlot[fail, ColorRules -> {1 -> RGBColor["#E98426"], 0 -> GrayLevel[0.93]}, AspectRatio -> 1/5,
  FrameTicks -> {{Table[{p, p}, {p, 1, 8}], None}, {Table[{s + 1, s}, {s, {0, 50, 100, 150, 199}}], None}},
  FrameLabel -> {"p", "window start"}, ImageSize -> 600]}
```

Most windows fail at once. A period of the seed's centre would need every window from some tick on to fit, for one $p$.

## Why fitting windows force a period

Compare a trial $a$ with the centre through the error $d = C \oplus a$. A report passes exactly when $d$ agrees at its two ends (`transfer`). If two consecutive errors differ, a passing report cannot reach one tick ahead, so $E$ must be black and the next two errors differ too (`split`, `stretch`). Two consecutive black east cells force a white centre cell (`fall`).

Now suppose a window of $p+2$ reports from $s$ fits, but $C(s+p) \ne C(s)$. The errors at $s$ and $s+p$ then differ, so somewhere between them two consecutive errors differ. From there to the end of the window $E$ is black, which makes $C(s+p)$ white. A fitting window can hide a **lost** black cell at lag $p$, but never a **gained** one (`onlyLoss`). So if every window from $s$ fits, the number of black cells in a moving window of length $p$ never increases. Each disagreement lowers it, so the centre settles into period $p$ (`settle`).

To find the exact start, take a last wrong tick $s$, with period $p$ from $s+1$. Suppose the window of $p+2$ reports at $s$ fits. The errors at $s+1$ and $s+2$ must differ, or the reports at $s$ and $s+p$ would repair the disagreement. Then $E$ is black from $s+1$ to $s+p+1$, and the centre is white for a whole period and so forever (`last`). Unless the centre is eventually white, the window at $s$ cannot fit.

For odd $p$ the window can be one report shorter. If a fitting window hides a disagreement at lag $p$, the last two east readings in that window are black. If the next two lag comparisons agree, the errors alternate around the cycle and return after $p$ ticks, which needs $p$ even (`exception`). So for odd $p$ at least one of the next two comparisons also fails. Its fitting window supplies one more black east reading, at $s+p+1$. This gives the same decrease in the count and rules out a last disagreement. For $p = 1$ the trial is constant, so a single report per window already forces $E$ black from the first disagreement on. Two consecutive black east cells then make both centre cells of that disagreement white, a contradiction.

## The lengths cannot be shortened

Each bound is attained (`white_needed`, `sharp_even`, `sharp_odd`). The witnesses are full Rule 30 histories, built by the kit's `Rule30Realization` from a prescribed centre and initial east.

* **Even $p$, a white tail.** Start the centre `1000…` with a white east. Every window of every length fits from tick 0, although the period starts at tick 1. So `local_iff` needs its condition on even $p$.
* **Even $p \ge 2$, $p+1$ reports.** Let the centre be white at 0 and then repeat $p-1$ whites and one black, with only $+2$ black in the initial east. The east is black from tick 1 to tick $p$. The trial that flips the true colour on even ticks after 0 passes the first $p+1$ reports.
* **Odd $p \ge 3$, $p$ reports.** Let the centre be white at 0 and then repeat a block of length $p$, black only at $p-2$ and $p$, with a white east. The trial makes tick $p$ and its repeats white, so it is wrong only there. The east stays white until tick $p-2$, so each report up to $p-2$ reaches one tick ahead, and the report at $p-1$ jumps to $p+1$. No report in the window ends at $p$.

The cell below builds these rows for $p$ from 2 to 9 and gives, for each, the window length $n$ that fits early. The columns check that every window of $n$ reports from 0 to $3p$ fits, that the window of $n+1$ reports at 0 fails, that $C(p) \ne C(0)$, and that the period holds from tick 1. The last line is the white-tail row for $p = 2$: every window of 4, and of 12, reports from ticks 0 to 10 fits.

```wl
(* sites -2, -1, 0 and +1 of the history with centre c and initial strict east e;
   the west follows by left permutivity *)
cols[c_, e_] := Module[{n = Length[c], east, w},
  east = FoldList[Function[{s, t}, Table[r30[If[q == 1, c[[t + 1]], s[[q - 1]]], s[[q]], s[[q + 1]]],
       {q, Length[s] - 1}]], e, Range[0, n - 2]];
  w = Table[BitXor[c[[t + 2]], BitOr[c[[t + 1]], east[[t + 1, 1]]]], {t, 0, n - 2}];
  <|"L" -> Table[BitXor[w[[t + 2]], BitOr[w[[t + 1]], c[[t + 1]]]], {t, 0, n - 3}], "W" -> w, "C" -> c,
    "E" -> east[[All, 1]]|>];
witness[p_] := Module[{m = 8 p + 8, c, e, rep, n},
  If[EvenQ[p],
   c = Table[Boole[t > 0 && Mod[t, p] == 0], {t, 0, m}]; e = Table[Boole[i == 2], {i, 1, m + 2}]; n = p + 1,
   c = Table[Boole[(t > 0 && Mod[t, p] == 0) || Mod[t, p] == p - 2], {t, 0, m}]; e = ConstantArray[0, m + 2];
   n = p];
  rep = reports[cols[c, e]];
  {p, n, AllTrue[Range[0, 3 p], fits[rep, n, #, p] &], fits[rep, n + 1, 0, p], c[[p + 1]] != c[[1]],
   AllTrue[Range[1, 3 p], c[[# + p + 1]] == c[[# + 1]] &]}];
white = reports[cols[Table[Boole[t == 0], {t, 0, 40}], ConstantArray[0, 42]]];
Column[{Grid[Prepend[witness /@ Range[2, 9],
     {"p", "n", "every window fits", "n + 1 at 0 fits", "C(p) ≠ C(0)", "period from 1"}],
    Frame -> All, FrameStyle -> GrayLevel[0.8]],
  Table[AllTrue[Range[0, 10], fits[white, n, #, 2] &], {n, {4, 12}}]}]
```

## What the last bad window loses

Suppose the centre is not eventually white and $s$ is the last wrong tick. Consider the failed window of $p+2$ reports beginning there. Fix any positive shift $r$ of the phases. Some report of the window never comes back with the same east colour and parity at $t + r + kp$, for any $k \ge 0$, even when each report may use its own $k$ (`missing`). Otherwise the shifted centre itself would be a fitting trial.

## For the single seed

The seed's centre is not eventually white, and its column $+1$ is not eventually black, by the kit's theorem that no column of the seed is eventually constant (`seed_white`, `seed_east`). So `local_iff` applies to every $p$. Problem 1 holds exactly when, for every $p > 0$, a window of $p+2$ reports fails arbitrarily late (`criterion`). Under the second condition the only trials that pass a whole tail are the centre and its colour complement on that tail (`two`). For a given $p$, one failed window rules out every start up to and including its first tick. No choice of a repeating pattern is needed.

**What is not claimed.** We do not show that windows keep failing for any $p$, and no period is excluded. The criterion is equivalent to Problem 1, not a proof of it. The witnesses for sharpness use general initial rows, not the seed.

## Related work

* `Rule30ClockEntry` asks the companion question for the western neighbour of the seed's centre, under an assumed period. Arbitrarily long runs of successful lag comparisons occur late exactly when a two-sided limit of late windows has a last error (`returns_iff_last_error`). Here no period is assumed, and the conclusion is the exact onset of the centre's own period. In the kit form, `seed_clock_iff` identifies our `Clock` at the seed with its `Center`.
* The one-column gate-trap observer (R30-20261124-4eb126) decides entry into a closed set of windows from a block of readings, and also proves least lengths. That test concerns an alternating drive and a fixed trap, not a proposed period of the centre.
* Jen's theorem in the kit (`Rule30Jen.jen`) shows that no two columns of the seed are both eventually periodic. The reports read three columns beside the centre but ask only for a period of the centre.
* `Rule30Realization` builds every witness from a prescribed centre and initial east.

## The proof in Lean

The portal proof imports `Rule30Prize` and `Rule30Realization` only. The headline theorems use the standard axioms `propext`, `Quot.sound` and `Classical.choice`.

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
