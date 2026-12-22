---
Template: ComputationalEssay
Name: Quiet stretches and compulsory disturbances beside a repeating 0111 in Rule 30
Author: {AUTHORS}
Date: 2026-12-22
Description: Two patterns describe quiet intervals. Counting departures gives new requirements for a proposed repeating centre.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, period four, eastern neighbour]
Sources: ["[Russell Foltz-Smith (un1crom), Rule 30 research map, question 1](https://un1crom.github.io/rule30/rule30-research-map.html#wall)", "[Russell Foltz-Smith, How long can two Rule 30 observations agree?](https://un1crom.github.io/rule30/rule30-repeat-deadline.html)", "[David L. Condrey, The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)", "[David L. Condrey, Safe invariants for the 0111-driven right half-line](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md)", "[David L. Condrey, Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431)", "[Trevor Cappallo, moving edge](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean)", "[G.P.J.W. Quint, settled left side](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30SeedLeftSide.lean)", "[Four settling fronts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30FourFronts.lean)", "[Tigran Nersissian, right-half update](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean)", "[Mateo Molina, lag discrepancy](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30LagDiscrepancy.lean)", "[Marcelo Amaral, period-four ether tower](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodFourLockTower.lean)"]
---

## Watch one cell on white dates

Suppose the centre eventually repeats `0111`. Can its eastern neighbour keep changing on schedule? That is the first question of the [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall) by Russell Foltz-Smith (un1crom), which pairs Foltz-Smith’s results with David L. Condrey’s [Proof Atlas](https://dcondrey.github.io/rule30/). This essay builds on both. The section *Whose results these are* says which parts come from where.

At a white centre the two neighbours must disagree for the centre to turn black. At a black centre the eastern neighbour has no say in the next centre colour. So read the site immediately to the right only on the white dates. Starting at the first white tick $T$ of the proposed tail, call the reading at $T+4k$ sample $b(k)$.

Condrey [found a recurring pattern](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md) with five black samples in 28 positions. Here we reproduce it on Condrey’s finite eastern row 12002928, supplying the centre from outside. The low bit is the site next to the centre. We use Nersissian’s right-half update from the kit. Each line of the picture shows 28 readings beginning at sample 15, 43, 71 or 99. The check also includes the last 22 samples through 148.

```wl
eastStep[x_, c_] := BitXor[2 x + c, BitOr[x, Quotient[x, 2]]];
block[x_] := Fold[eastStep, x, {0, 1, 1, 1}];
readEast[x_, n_] := Mod[NestList[block, x, n - 1], 2];
motif = Table[Boole[MemberQ[{0, 3, 6, 16, 18}, i]], {i, 0, 27}];
example = Drop[readEast[12002928, 149], 15];
If[example =!= Take[Flatten[ConstantArray[RotateLeft[motif, 7], 5]], 134], $Failed,
 ArrayPlot[Partition[example, 28], Mesh -> All, MeshStyle -> LightGray,
  ColorRules -> {0 -> White, 1 -> Black}, ImageSize -> 520,
  Frame -> True, FrameTicks -> {{Transpose[{Range[4], {15, 43, 71, 99}}], None}, {None, None}},
  PlotLabel -> "Four successive 28-sample blocks"]]
```

Compare $b(k)$ with $b(k+28)$, 112 ticks later. Condrey calls a disagreement a phase slip. We say there is a **slip** at $k$. A quiet comparison means equality, even if the intervening colours vary. Condrey lists eleven slips for this row, none of them from 15 through 135. How many slips does it take to interrupt the pattern? Can a single seed let it continue undisturbed?

## A visible consequence of just one slip

Slide a window of 28 samples one place at a time. A start matches when its window is white throughout or is a rotation of the five-hit pattern. There are 29 possibilities. The first fourteen samples distinguish all of them. Thirteen can coincide. For example, left rotations 5 and 17 have the same first thirteen samples (`ambiguous`).

The following is a second genuine finite eastern row driven by 0111. The top line gives 43 consecutive samples. Each following line tests a different starting position. Green labels indicate a match and red labels a failure. Grey cells lie outside the window.

```wl
patterns = Prepend[Table[RotateLeft[motif, j], {j, 0, 27}], ConstantArray[0, 28]];
bits = readEast[4376908629123008917481190333061586491749648110879221399, 43];
windows = Partition[bits, 28, 1];
hits = MemberQ[patterns, #] & /@ windows;
labels = Prepend[MapIndexed[Style[First[#2] - 1, Bold, If[#1, Darker[Green], Red]] &, hits], "all"];
rows = Prepend[Table[Join[ConstantArray[2, j], windows[[j+1]], ConstantArray[2, 15-j]], {j, 0, 15}], bits];
If[Length[DeleteDuplicates[Take[#, 14] & /@ patterns]] != 29 ||
  Length[DeleteDuplicates[Take[#, 13] & /@ patterns]] == 29 ||
  Flatten[Position[hits, True]] =!= {1, 16} || bits[[15]] == bits[[43]], $Failed,
 ArrayPlot[rows, ColorRules -> {0 -> White, 1 -> Black, 2 -> LightGray},
  Mesh -> All, MeshStyle -> GrayLevel[.86], ImageSize -> 570, Frame -> True,
  FrameTicks -> {{Transpose[{Range[17], labels}], None}, {None, None}},
  PlotLabel -> "Starts 0 and 15 match. Every start between them fails."]]
```

The slip at 14 compares samples 14 and 42. Windows 0 and 15 match in different phases. Their overlap has length 13. That is exactly short enough to allow the change.

In general, compare phases on the same absolute calendar. Two matches with starts at most 14 apart share at least 14 samples, hence one phase. No slip can start from the earlier start up to but excluding the later one. Now take any slip at $k$ with $k$ at least 13. Either all fourteen starts from $k-13$ through $k$ fail or the last match among them must be followed by at least fourteen failures. Thus **fourteen consecutive starts fail** somewhere among the starts from $k-13$ through $k+14$.

Lean proves this for every bit sequence (`identify`, `off14`) and verifies the driven example (`physical_splice`). The example makes the local constant sharp. Neither example is claimed to descend from the single seed.

**What if the break stops at fourteen?** Start with a slip at index 14 or later. Extend the fourteen failures by one on either side if possible. Otherwise there is a match on each side, say at $j$ and $j+15$. The two windows then overlap in thirteen places. Check all 29 choices at each start, numbering each rotation from the start of its own window. Only two pairs agree on the overlap and allow a slip in the intervening comparisons. They are (18, 17) and (2, 5). Either pair determines all 43 samples, with slips at exactly offsets 0, 1, 4, 10, 13 and 14 from $j$ among the fifteen comparisons. Lean proves this alternative in `splice` and `off15_or_splice`. The first pair gives the picture above.

## Why just these two patterns?

The preceding argument uses an explicit list. What makes the list relevant to Rule 30 is a separate finite calculation. Take a real evolving east, finite or infinite, driven by 0111. Assume the first 20 bits stay in Condrey's component A throughout the 128 samples being tested. If **100 successive comparisons agree**, the 128 samples all follow one calendar, either all white or the five-hit pattern in one of its 28 phases.

Here are the finite inputs to `classify`. Form the graph of 20-bit prefixes. At each vertex append any four bits, apply the four steps above and retain the low 20 bits. A contains the 14179 vertices mutually reachable with 825650. Paths confined to A give 3253 distinct 28-sample words. In a stretch with 100 agreements every rotation of the first word appears. Keeping only words with all rotations present leaves white and 21 nonwhite rotation classes.

For each of the other 20 classes choose the phase listed in `rejected`. Its first occurrence begins at offset at most 27, leaving at least 101 samples. Test that prescribed repetition. Give every sample date its set of compatible prefixes in A. Widen a prefix by appending both possible next bits. Four ticks fix the first $w-4$ output bits of a width $w$ prefix. Compare on all known shared sites and delete prefixes with no partner at the neighbouring date, in both directions. A genuine row supplies its own partners, so an empty layer rules out the entire word. All 20 tests exclude their repetition. A surviving layer alone would give no witness.

Thus a failed start also predicts a slip within the next 100 comparisons, counting the start itself (`off_forces_slip`). The number 100 is sufficient. Its optimality is unknown.

## How expensive is a departure?

Take any nonempty group from its first slip $i$ to its last $j$, with 100 quiet comparisons immediately on each side, inside A throughout. The group may have any duration. Compare the two patterns on the original calendar. The left pattern runs through sample $i+27$. The right begins at $j+1$.

* White to white costs an even number of slips, at least four.
* White to the five-hit pattern or back costs an odd number, at least five.
* Five-hit to five-hit costs an even number, at least six, including a return to the same phase.

To see this, count disagreements of the current window against the old calendar. Sliding by one removes an old sample and adds a new one on the same residue modulo 28. A slip changes the count by one. An agreement leaves it unchanged. Hence the total cost is at least the final distance, with the same parity. White and any five-hit phase differ in five places. Different five-hit phases differ in at least six (`distances`).

A return to the same phase costs at least twice the largest distance reached. Suppose it costs at most four. The first 28 outputs beginning with the first changed sample differ at that sample and at most one other. This makes 29 old calendars times 28 choices. Using 84 preceding samples of the old pattern, the finite calculation excludes 810 of the 812 possibilities. Only departures from white with two black readings, at offsets 0 and 2 or 0 and 3, remain. Most of the 810 need only the graph itself. In 805 of them some short stretch of readings can be read along no path inside A, most often two black samples in a row, which Condrey showed never happens beside this centre. Returning from distance two already costs four (`groupCost`).

At equality each of those two residue classes goes black and later white exactly once. Unequal durations would leave a last black with at least 24 whites before it and 28 after it. The finite calculation excludes this. For equal durations of at least two rounds, write Q for a 28-sample block containing the pair and W for white. Following 56 whites the first three blocks would be QQW or QQQ. All four choices of spacing and third block are excluded. This leaves a single pair, either 101 or 1001. Now use the full quiet intervals. Each provides 128 white samples beside the pair. The same calculation already excludes 101 between 84 whites on each side, even though all of its 28-sample factors occur in the graph. Thus **four slips require exactly one 1001 between white stretches** (`equality`). With the first slip at $i$, the black readings are at $i+28$ and $i+31$. The complete list of slip indices is $i$, $i+3$, $i+28$ and $i+31$.

## Four is attained

Supply 0111 at the boundary, starting white. Write 972642040210275136858283123289591812653362 in binary, placing its low bit at site 1 and filling the east beyond its last digit with zeros. The samples are 128 whites, then 1001, then white forever. Here are the only four disagreements. Each row compares two samples 112 ticks apart.

```wl
seedEast = 972642040210275136858283123289591812653362;
trial = readEast[seedEast, 260];
changes = Select[Range[0, 231], trial[[# + 1]] != trial[[# + 29]] &];
If[Flatten[Position[trial, 1]] - 1 =!= {128, 131} ||
  changes =!= {100, 103, 128, 131} ||
  Mod[Nest[block, seedEast, 138], 2^27] =!= 107551026, $Failed,
 Grid[Prepend[({#, trial[[# + 1]], # + 28, trial[[# + 29]]} & /@ changes),
   {"Sample k", "Reading", "Sample k+28", "Reading"}],
   Frame -> All, Background -> {None, {LightGray, None}}, Spacings -> {2, 1}]]
```

Why does the white part last forever? At sample 138 the first 27 bits form the integer 107551026. Allow all sixteen possible choices for the next four bits before each block of four ticks. The resulting graph closes on 27 prefixes. Every one has low bit zero. The argument comes from Condrey’s [safe invariants](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md): a closed set of white prefixes keeps any row that enters it white for good. The set is described there too. After one block the prefix lies among the 26 members of $C_2$, two copies of 0100110 followed by one of 26 endings. The kit holds the same trap in `Rule30Ether` and, at every depth, in Marcelo Amaral’s [period-four ether tower](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodFourLockTower.lean). We check the 27 prefixes directly. Four ticks can use at most four more sites, so no continuation farther east can break the conclusion.

Condrey also noted that a row can stay in A and stay white. What is new here is a row that does so after 100 quiet comparisons and exactly four slips. There is a short proof of membership in A. From 825650 a path reaches the initial 20-bit prefix 721202. The actual row then supplies a forward path to every later prefix. From any date follow the row until at least sample 138. Every prefix in the closed set projects to 596274 or 694578 on 20 bits, and both have paths back to 825650. This proves reachability in both directions without requiring a list of all vertices in A.

In fact only the first $27+4\times138=579$ initial sites matter for the proof. Lean verifies `four_attained` for every finite row agreeing on those sites, including all the zero padding there. No finite-test hypothesis enters this construction. It gives 100 quiet comparisons before the first slip and unending quiet after the last. This externally driven east cannot be the continuation of a single seed maintaining 0111 forever, as the next argument shows.

## What the single seed must do

Under such a tail, Foltz-Smith’s [fixed-lag deadline](https://un1crom.github.io/rule30/rule30-repeat-deadline.html#bound) already forces the single seed to slip in every sufficiently late window, with a saving that grows like the logarithm of the starting tick. So does [an earlier bound of ours](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7), for any row with a leftmost black cell, using Dusty Galindo’s reusable diagonal. Here a constant saving is enough, but it needs an explicit start. The kit supplies one. The single seed's first 87867 moving diagonals have period 16 by the staggered ages required at tick 176968. Apply the moving-edge witness to two matching centre tails starting at ticks $u$ and $u+112$. Their eastern neighbours must disagree on some white date. If $u$ is at least $T$ and $u+112$ is at least 176968, the first tick of such a comparison lies from $u$ through $2u-87724$ (`one`).

**Finite stretches suffice.** For any positive lag $p$ with $u+p$ at least 176968, compare the centre at $t$ and $t+p$ from $u$ through $2u+p-87835$. If the comparisons agree throughout, then by $2u+p-87836$ one comparison is white at both dates and both neighbours change between the dates (`finite_lag`). This applies the kit’s moving-edge witness with the settled front. See also Molina’s [`Rule30LagDiscrepancy.Window.singleton_window`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30LagDiscrepancy.lean) for the general discrepancy argument. On a finite 0111 stretch we can therefore force a slip at any specified positive sample lag given enough ticks (`sampled_lag`).

For $a$ at least both $T$ and 176804, require the centre to be white exactly on the dates $T+4k$ within the interval from $a$ through $2a-87456$. Use $u=a+52$ and lag 112. Fourteen consecutive failed starts have starting ticks between $a$ and $2a-87564$ inclusive (`finite_off`, hence also `off_deadline` on an infinite tail).

For $a$ at least both $T$ and 176800, take the same centre condition through $2a-87444$. Use $u=a+56$. By $2a-87552$ we have fifteen consecutive failures or the exact fourteen-failure interruption described above, including its two flanking matches. All those windows start at or after $a$ (`finite_alternative`). The last window needs another 27 readings, which accounts for the 108 ticks between its latest start and the end of the hypothesis.

**Four slips.** The first result forces infinitely many slips, hence infinitely many black readings. Condrey proved that a row has at most 19 black samples outside A and enters A at most once, so this east must settle in A. The research map bounds that date in terms of $T$. Our bound is sample 31 for every $T$. In the graph, let P contain every vertex reaching 825650. Outside P, the vertices still able to reach a black reading empty in 18 rounds of deleting sinks. A genuine orbit with infinitely many black readings must stay in P. Write D for the vertices in P but outside A. Every predecessor of a vertex in D belongs to D, since it can reach the pivot but the pivot cannot reach it. Applying the same widening test to 32 successive layers in D empties a layer. Thus the orbit stays in A from sample 31.

Take a slip at $k$ at least 331. Extend the group while consecutive slips are at most 100 apart. If there are at least four, four of them lie within 300 samples of $k$, even for an infinite group. Otherwise the flanks of 100 quiet comparisons begin no earlier than sample 31 and the group is too small. Use $u=a+1200$ to allow those 300 sample intervals on either side. For every $a$ at least both $T+124$ and 175656, **at least four distinct first ticks** of slips lie from $a$ through $2a-84124$. Their second ticks are 112 later.

## Whose results these are

**Foltz-Smith.** The question, and the pairing behind it: a deadline that forces slips on the single seed, set against Condrey’s graph, with a bound on when its east settles in A. The map also proposes the test used here, to keep one eastern row across successive blocks.

**Condrey.** The four-tick graph on the first 20 eastern cells, its component A and the bound of 19 black samples outside it. The five-hit pattern and the row 12002928. The phase slip, and the observation that finitely many slips for every finite east would rule out 0111. The rule that two samples in a row are never both black. Closed sets of prefixes that keep a row white for good, including the 26 used above. Condrey’s files credit the slip target and that set to external notes of October 2026, and check both independently.

**The Prize Kit.** The deadline uses Trevor Cappallo’s moving edge, G.P.J.W. Quint’s settled left side and our four fronts. The right-half update is Tigran Nersissian’s. Mateo Molina’s lag discrepancy and Marcelo Amaral’s ether tower are the nearest earlier results in the catalogue.

**New here.** Fourteen readings identify a pattern and thirteen do not. A slip forces fourteen failed starts, with just two ways to stop there, and the single seed must show this on finite stretches. Given the finite tests, white and the five-hit pattern are the only quiet patterns, leaving one costs at least four slips, and four slips have one possible shape. An actual row attains it.

## What was checked

The moving-edge and single-seed results used for the clock come from the Prize Kit. The first two examples and the window argument require no graph. The four-slip construction includes its own path and closure checks. The rotation list, the exclusions at departures and returns, and the entry bound were computed separately. The programs and their logs are [public](https://github.com/ghywel/rule30reset/tree/254c1f6f00c1f7cbf372644d8c6325264cd89ee3/research/phase2/tensor/schedule). See also the [full flank test](https://github.com/ghywel/rule30reset/blob/5e2190e437e7b7c2dff42cb86a258f321819b0ce/research/phase2/tensor/s54/proposal/brackets.py) and [independent finite checks](https://github.com/ghywel/rule30reset/tree/5e2190e437e7b7c2dff42cb86a258f321819b0ce/research/phase2/tensor/s54/review). A [short program](https://github.com/ghywel/rule30reset/blob/7de57239bb7656a3b25614fb661fae14e9fcbb9d/research/phase2/tensor/s54/release/advance/verify.py) replays the four-slip row cell by cell. The Lean statements expose the needed assumptions as `QuietTest`, `Tests` and `Ends`. In particular `four` takes `Tests` from sample 31. It does not require the equality tests. Whether the single seed can sustain all these disturbances forever remains open.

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

* Russell Foltz-Smith (un1crom), [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall), question 1, 22 December 2026.
* Russell Foltz-Smith, [How long can two Rule 30 observations agree?](https://un1crom.github.io/rule30/rule30-repeat-deadline.html), 9 December 2026.
* David L. Condrey, [The bare wall at 0111](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md), 3 October 2026. Records `r30-bw-trigger-first-return`, `r30-bw-component-reduction`, `r30-bw-a-stay-lemma-open` and `r30-bw-phase-slip-target` at commit 3bf7ccfb, CC BY 4.0.
* David L. Condrey, [Safe invariants for the 0111-driven right half-line](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/safe-invariant/RESULTS.md), 2 October 2026. Records `r30-si-entry-safety-split` and `r30-si-0111-pumped-family-closed-all-m` at commit 3bf7ccfb, CC BY 4.0.
* David L. Condrey, [Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431), Journal of Cellular Automata, in press. Data archive [10.5281/zenodo.24989894](https://doi.org/10.5281/zenodo.24989894).
* Trevor Cappallo with OpenAI Codex, [Rule30EdgeLocation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30EdgeLocation.lean), [R30-20261215-493797](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797).
* G.P.J.W. Quint with Gemini, [Rule30SeedLeftSide](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30SeedLeftSide.lean), [R30-20261112-346be8](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261112-346be8).
* Tigran Nersissian with ChatGPT and Claude, [Rule30GateTrapBranching](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30GateTrapBranching.lean), [R30-20261217-38a161](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-38a161).
* Mateo Molina with GPT, Gemini and Claude, [Rule30LagDiscrepancy](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30LagDiscrepancy.lean), [R30-20261215-bc433f](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-bc433f).
* Marcelo Amaral with Claude, Codex and Gemini, [Rule30PeriodFourLockTower](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodFourLockTower.lean).
* Dusty Galindo with OpenAI Codex, reusable black diagonal, [R30-20261206-b5fe6a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-b5fe6a).
* Gareth Herbert with Claude and GPT, [Rule30FourFronts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30FourFronts.lean) and the logarithmic bound [R30-20261206-71f4c7](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-71f4c7).
