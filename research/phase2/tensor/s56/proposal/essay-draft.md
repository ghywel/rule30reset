---
Template: ComputationalEssay
Name: Consecutive Rule 30 windows that rule out every short period
Author: {AUTHORS}
Date: 2026-12-22
Description: The same run of consecutive windows defeats a different period guess at every start.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodicity, overlapping windows]
Sources: ["[Russell Foltz-Smith, Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall)", "[David L. Condrey, The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)", "[Herbert, Claude and GPT, Quiet stretches](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9)", "[Trevor Cappallo, Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)", "[Fine and Wilf, Uniqueness theorems for periodic functions](https://doi.org/10.1090/S0002-9939-1965-0174934-9)", "[Time-Optimal Construction of String Synchronizing Sets, Fact 4.1](https://doi.org/10.4230/LIPIcs.STACS.2026.36)", "[George Mamaladze, Rule30MaskedRepeatLags](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30MaskedRepeatLags.lean)", "[BigOtis, Rule30Orbit returns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30Orbit/Returns.lean)", "[Additional proof against the current kit](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s56/proposal/Uniform.lean)"]
---

## Let the guessed period change every time

Imagine someone looking at a five-tick window and claiming the record is constant or alternating. They may switch guesses whenever the window moves. Can several consecutive windows defeat both guesses?

Start Rule 30 with one black cell. Record 2 for a black centre. When the centre is white, record 1 if its eastern neighbour is black and 0 if it is white. This is an encoding of the kit’s pair of centre and OR mask. The next table compares that record with the centre alone. A window has period p when any two readings p apart inside it agree. The least period is the smallest such p, possibly the full length.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 63];
mid = Quotient[Length[First[rows]] + 1, 2];
centre = rows[[All, mid]];
joint = MapThread[If[#1 == 1, 2, #2] &, {centre, rows[[All, mid + 1]]}];
least[x_] := SelectFirst[Range[Length[x]], Drop[x, #] == Drop[x, -#] &];
Grid[Prepend[Table[{t, StringJoin[ToString /@ joint[[t + 1 ;; t + 5]]], least[joint[[t + 1 ;; t + 5]]], least[centre[[t + 1 ;; t + 5]]]}, {t, 54, 59}], {"Start", "Record", "Least period", "Centre alone"}], Frame -> All]
```

Start 56 still fits period two. At 57, 58 and 59 the joint record has least periods 5, 4 and 5. The centre alone has periods 2, 2 and 5. The extra information matters.

## One block defeats all the guesses

Take **any** first allowed tick a, cap Q ≥ 2 and length L ≥ 1. At some s from a through 2a+L, each start s through s+L−1 gives a window of width 2Q−2+L rejecting every p from 1 through Q. The deadline concerns the first start. Reading to the end takes longer as Q grows. The chosen s can depend on Q.

For example, take a = 0, Q = 28 and L = 14. One of the first fifteen starts begins fourteen consecutive 68-tick windows. None accepts any period through 28. No hypothesis on the centre is needed. A bound one tick earlier for all parameters would fail. At a = 0, Q = 3 and L = 1 the first five symbols 22022 fit period three. A tick earlier would force start zero. A letter shorter would leave 2202 and 2022 at the only two allowed starts, and both still fit period three. So the same example rules out either uniform improvement on the single seed.

## Why one bad comparison per period suffices

Consider any stream and a last available index B with a+L+2Q ≤ B+3. For each p from 1 to Q require one mismatch at distance p within the inclusive interval from a+L−1 to B. The mismatches can be anywhere in it. Then there is a run as above starting no later than B+3−L−2Q. The conclusion even holds if each tested window is clipped at B.

Suppose every L consecutive starts offered a success. Take a successful window in the first L, with period p. Extend its period one letter at a time. Whenever the next letter lies beyond that window, another successful window reaches it with at least 2Q−2 old letters in common. Its period q is free to change. Equal periods give the extension directly. For distinct periods, the Fine–Wilf overlap threshold p+q−gcd(p,q) is at most 2Q−2. The overlap therefore fixes the next letter. The Lean proof uses the elementary comparisons directly, treating Q and Q−1 separately. This would extend p through B, contradicting its mismatch.

Both constants are sharp for this inference on binary streams. For the deadline put a single black pulse at B. Every earlier candidate sees only white in its first window. For width, put a pulse at L+Q−1 with pulses spaced Q apart before it and Q−1 apart afterwards. With a = 0 and B = L+2Q−2 every period has a mismatch. Reduce the width by one and every L starts contain a successful window. The actual orbit also supplies an example with two consecutive starts. At a = 12, Q = 3, L = 2 and B = 18 the record through B is 1202201. Its final six letters reject all three periods. Either candidate start, 12 or 13, must include the window starting at 13. Reducing the width from six to five leaves 20220 there, which has period three. This shows sharpness for the local deadline B+3−L−2Q. The later deadline 2a+L allows more choices. Whether that extra time permits narrower windows for all L ≥ 2 remains open.

## Where the deadline comes from

The moving-edge bound of Trevor Cappallo limits how long two copies of the joint record can agree. A settled strip of width K and period P from age S gives s+K ≤ 2a+L+2P once a+L ≥ max(K,S). The terms involving Q cancel. Width 399, period 8 and age 900 save 383 ticks. A two-site certificate and a direct check of the earliest dates establish the bound from genesis. George Mamaladze’s masked repeat bound gives another route.

A separate proof against a later kit uses BigOtis’s joint early repeat result. For any fixed saving D there is one threshold on a+L beyond which s+D ≤ 2a+L for every Q and L. That proof, including its version for the eastern neighbour, is linked below. The portal verifier predates the imported theorem.

## When the eastern neighbour alone suffices

Suppose the centre is white every r ticks and black otherwise on the specified finite interval. Two readings compared p samples apart are rp physical ticks apart. The centre already agrees, so a difference in the joint record must occur on a white date. This gives the same consecutive rejection test on the eastern samples alone. No infinite continuation is assumed.

For a concrete instance write u = T+4a and suppose u+4L ≥ 900. From u through 2u+12L+8Q−396 inclusive, require the centre to be white exactly on dates T+4k. The last of the L starting dates is at most 2u+8L−385. Each window still contains 2Q−2+L samples. This tests every short period. Our earlier work on the 0111 wall could use shorter windows because it tested only 29 specified patterns.

## Checked statements

The embedded proof covers the finite inference and its two sharpness examples, the unconditional deadline including genesis, settling bounds and the finite eastern projection. The three numerical applications stay in this essay.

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

* [Russell Foltz-Smith, Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall)
* [David L. Condrey, The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)
* [Herbert, Claude and GPT, Quiet stretches](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9)
* [Trevor Cappallo, Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)
* [Fine and Wilf, Uniqueness theorems for periodic functions](https://doi.org/10.1090/S0002-9939-1965-0174934-9)
* [Time-Optimal Construction of String Synchronizing Sets, Fact 4.1](https://doi.org/10.4230/LIPIcs.STACS.2026.36)
* [George Mamaladze, Rule30MaskedRepeatLags](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30MaskedRepeatLags.lean)
* [BigOtis, Rule30Orbit returns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30Orbit/Returns.lean)
* [Additional proof against the current kit](https://github.com/ghywel/rule30reset/blob/main/research/phase2/tensor/s56/proposal/Uniform.lean)
