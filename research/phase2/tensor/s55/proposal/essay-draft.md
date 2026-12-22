---
Template: ComputationalEssay
Name: How long must a break in a periodic pattern last in Rule 30?
Author: {AUTHORS}
Date: 2026-12-22
Description: A shortest break identifies the change of pattern and every internal disagreement.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodicity, overlapping windows]
Sources: ["[Russell Foltz-Smith, Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall)", "[David L. Condrey, The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)", "[Herbert, Claude and GPT, Quiet stretches](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9)", "[Trevor Cappallo, Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)", "[Guibas and Odlyzko, String overlaps, pattern matching, and nontransitive games](https://doi.org/10.1016/0097-3165(81)90005-4)", "[Tigran Nersissian, Rule30GateTrapBranching](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean)", "[Rule30Quiet, recognition and the two shortest switches](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788)", "[Cone checks and positive controls](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/s55/proposal/physical)"]
---

## A pattern changes hands

Write 100100100 repeatedly and allow any of its three starting phases. Every two successive digits tell us the phase. Now read 100101001. Its first five digits match. So do its last five, on a different phase. Slide the five-digit window one place at a time. The middle three windows, 00101, 01010 and 10100, all fail. The two matches share just one digit. That single 0 is ambiguous.

A calendar is a reference sequence on an absolute clock. Include each allowed phase separately. A hit at start u means that the next w readings agree with one calendar at those same dates. A slip at k means the readings at k and k+p differ. The case of interest has a common period p, a recognition length d and a width w with 1 ≤ d ≤ p ≤ w. Any d consecutive readings starting anywhere must distinguish the calendars.

## Exactly how long a break buys

Put L = w−d. A slip with k+1 ≥ L forces L consecutive failed starts beginning at some s with k+1 ≤ s+L and s+w ≤ k+p+1. To see why, take the last hit through k. If none lies in the last L starts, those starts already fail. Otherwise the hit must end before the second reading of the slip. Another hit close enough to overlap it in d letters would have to continue the same calendar. The two readings would agree.

For k ≥ L there are L+1 failed starts nearby or there is a shortest switch. In the latter case hits at u and u+L+1 surround the L failures. They share d−1 readings. If f and g are their calendars, **all** internal slips occur where f and g disagree in the inclusive interval from u+w−p to u+w−d. Both endpoints must slip. Agreement at either endpoint would provide a full identifying block.

Conversely, glue any two distinct calendars that agree for d−1 readings. Repeating the chosen location by multiples of p places the switch arbitrarily late with exactly L failed starts in the whole stream. Thus the bound is sharp when d is minimal. Pairwise overlaps are classical. The useful additional information is the entire slip pattern and a way to reuse an exclusion. Keep the last b letters of the left hit and the first b letters of the right hit, for p ≤ b ≤ w. This preserves a shortest switch. Ruling it out at b gains one failed start at every larger width.

## What the single seed must do

At a black centre record black. At a white centre record the colour of the cell to its right as well. The kit stores this as the pair consisting of the centre and the OR of the two cells. A repeat bound from the moving left edge supplies a slip at every positive lag p. The same slip tests every eligible calendar family with that period. For any a and d < w there are w−d failed starts beginning at some s ≥ a with s+d ≤ 2a+(w−d)+2p. A family of allowed calendars can therefore be tested without choosing its eventual phase. A change in the eastern reading can supply the entire discrepancy.

## Which switches can an actual eastern row make?

Supply the centre externally with 0111 repeatedly. Read its eastern neighbour on the white dates, every four ticks. Test white forever and all rotations of Condrey’s 28-sample word with black positions 0, 3, 6, 16 and 18. Our previous quiet-window result gives d = 14 and two possible shortest joins. In local phase notation these are 18 to 17 and 2 to 5, measured at the two 28-window starts. Each has slips at offsets 0, 1, 4, 10, 13 and 14 from the left start.

Here is a row for the second join. Bit zero represents site +1. A match at width 31 automatically gives four consecutive matching starts at width 28. The table counts starts from zero. Its second row has exactly seventeen failures.

```wl
seed = 3831238852164722145895867567868019119164153429088206808;
tick[x_, c_] := BitXor[2 x + c, BitOr[x, Quotient[x, 2]]];
east = Mod[NestList[Fold[tick, #, {0, 1, 1, 1}] &, seed, 48], 2];
motif = IntegerDigits[FromDigits["1001001000000000101000000000", 2], 2, 28];
tests[w_] := Append[Table[Take[RotateLeft[Join[motif, motif], h], w], {h, 0, 27}], ConstantArray[0, w]];
hits[w_] := Flatten[Position[MemberQ[tests[w], #] & /@ Partition[east, w, 1], True]] - 1;
Grid[Prepend[Table[{w, hits[w], Length[east] - w + 1 - Length[hits[w]]}, {w, {28, 31}}], {"Width", "Matching starts", "Failed starts"}], Frame -> All]
```

The Lean theorem driven31 verifies the width-31 switch using the bit update in the kit. For each additional sample of width, the 43-sample overlap record needs one more matching reading before it and one after it. The joins 18 to 17 and 2 to 5 admit respectively two and three such extensions on each side. Even just one further reading on the left is impossible. Hence width 32 and above forces at least w−13 consecutive failed starts for a slip at k ≥ w−14. At width 32 this gives nineteen.

If the sampled 20-site prefixes must stay inside the strongly connected component A containing prefix 825650, the maxima drop to zero and one. The same improvement then begins at width 30. These limits apply to driven rows. They say nothing about which initial eastern rows can arise from a single seed.

## Verification boundary

The two maxima and their exclusions use separate computations linked below. Each reading is fixed in a finite dependency cone. For each impossible extension the clauses enforce all eight entries of the Rule 30 table. Two proof checkers independently verify the resulting unsatisfiability certificate. The cone translation and component test lie outside the Lean proof. The kit proposal contains the general detection, optimality, trimming and single-seed results. The specific dictionary and driven example are included here.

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
* [Guibas and Odlyzko, String overlaps, pattern matching, and nontransitive games](https://doi.org/10.1016/0097-3165(81)90005-4)
* [Tigran Nersissian, Rule30GateTrapBranching](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean)
* [Rule30Quiet, recognition and the two shortest switches](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788)
* [Cone checks and positive controls](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/s55/proposal/physical)
