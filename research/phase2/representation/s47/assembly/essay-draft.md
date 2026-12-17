---
Template: ComputationalEssay
Name: Lowry’s marks for arbitrary western words in Rule 30
Author: {AUTHORS}
Date: 2026-12-17
Description: Lowry's marks work against any fixed western word, with an exact test for white arrivals, one recurring reference on the single seed in every residue class of ages, an alternating west that writes the centre whatever the east, and a four-row test for period two.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, centre column, Problem 1, first difference, visibility, limit words, Jen's theorem, alternating stripe, gate clock, period two, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[J. Kopra, Rapid left expansivity, a commonality between Wolfram's Rule 30 and powers of p/q](https://www.utupub.fi/server/api/core/bitstreams/eeb04919-9fa7-443b-998f-032fab664a41/content)", "[Söderman's departure clock, formalised (R30-20261217-34ff5e)](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-34ff5e)", "[Recurrent western words (R30-20261128-c0e466)](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-c0e466)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---

## Read the west from the centre outwards

Rule 30 starts here with one black cell and white cells everywhere else. Write black as 1 and white as 0. Each cell takes the XOR of its western neighbour with the OR of itself and its eastern neighbour. The centre is site 0. Read the western half of a row outwards, from site −1, so that depth j is site −(j+1).

A reference is any fixed infinite binary word. A row departs from it at depth d when its first d western cells agree with the reference and the next cell differs. To compare two such western halves, drive both with the same centre readings. The XOR in the western input moves their first difference one site east per tick. It reaches site −1 at tick d, the arrival, and can first change the centre at tick d+1. If two actual rows already differ at the centre before then, their futures are already distinguished.

| | Depths 0 to 6 | |
|---|---|---|
| all-white reference | 0 0 0 0 0 0 0 | |
| departure at depth 4 | 0 0 0 0 1 · · | a black centre at the arrival is Lowry's mark |
| another reference | 1 0 1 0 1 0 1 | |
| departure at depth 4 | 1 0 1 0 0 · · | the differing cell can also be white |

Lowry's `Rule30MarkedGaps.problem1_of_marks` in the kit uses the all-white reference and asks for a black centre at the arrival: marks of unbounded length give Problem 1. Here is one such mark in the single seed. Time runs downwards from tick 0 to tick 58. Orange lines bracket the centre. At tick 46 the blue outline spans a black cell at site −11 and ten white cells up to site −1. Ten ticks later the centre is black in the green square. This mark has depth 10.

```wl
seedWindow = CellularAutomaton[30, {{1}, 0}, {{0, 58}, {-30, 30}}];
ArrayPlot[seedWindow, ColorRules -> {0 -> White, 1 -> Black}, Frame -> False, ImageSize -> 500,
  Epilog -> {Orange, AbsoluteThickness[1.1], Line[{{30, 0}, {30, 59}}], Line[{{31, 0}, {31, 59}}],
    FaceForm[None], EdgeForm[Directive[RGBColor[0.1, 0.44, 1], AbsoluteThickness[2]]],
    Rectangle[{19, 12}, {30, 13}], EdgeForm[Directive[RGBColor[0, 0.65, 0.35], AbsoluteThickness[2]]],
    Rectangle[{30, 2}, {31, 3}]}]
```

Now change the reference. The seed's rows at ages 11, 10, 9, 119, … depart from `1010100110010000` at depths 1, 2, 3, 4, …, and every one of these arrivals is white.

```wl
westOf[t_, n_] := Reverse[CellularAutomaton[30, {{1}, 0}, {{{t}}, {-n, -1}}]];
centre = Flatten[CellularAutomaton[30, {{1}, 0}, {{0, 27200}, {0, 0}}]];
departure[w_, r_] := FirstPosition[MapThread[Equal, {w, r}], False][[1]] - 1;
reference = ToExpression /@ Characters["1010100110010000"];
ages = {11, 10, 9, 119, 118, 294, 5382, 5960, 4373, 3622, 17088, 27180, 16097, 17327, 13711};
Grid[Prepend[Table[With[{d = departure[westOf[t, 16], reference]}, {t, d, centre[[t + d + 1]]}], {t, ages}],
  {"seed age", "first difference at depth", "centre at the arrival"}], Frame -> All]
```

## A black arrival counts against any reference

Fix any reference R. Suppose that for every n some row of the seed departs from R at a depth d ≥ n with a black centre at its arrival. Then the centre column is not eventually periodic (`problem1_of_black`). The ages need not be late or in any order.

The reason is a count of futures. If the centre had period P from age T, the seed's rows would have at most T+P different centre futures: T early starting points and P later phases. Two rows departing from R at different depths agree up to the shallower depth and differ there. If that departure is visible on either row, their centre readings differ by the tick after the arrival, and a departure that arrives black is always visible. So arbitrarily many departures at increasing depths would need arbitrarily many futures.

## When a white arrival counts

At tick i write c for the centre, L and E for its western and eastern neighbours, and g for the OR of c and E. The next centre is L XOR g. Two rows that agree on the first d western cells and on the centre through tick d have different values of L at tick d exactly when their next western cells differ. A black c fixes g at 1, so the next reading separates them. A white c leaves g equal to E, and the question is whether E is already known.

The test uses only the western prefix and the centre readings. From them compute L at ticks 0 to d−1. Each earlier g is then L XOR the next centre reading. Let every eastern half run against the same centre history and keep those that give the same earlier gates; only the first d+1 eastern cells matter. If all the survivors have the same gate at tick d, the departure is visible: the reading at tick d+1 decides the western cell at depth d. For example, if the centre was white at the previous tick and its gate was 1, its eastern neighbour was black, and it is still black, whatever lies beyond.

This test is exact among all Rule 30 rows (`visible_iff`). When it fails there is more (`forever`): an unrestricted row that differs first at depth d and has the same entire centre column. To build it, run the alternative eastern half against the common centre, recover column −1 by XOR, then solve for −2, −3 and so on. The resulting west may be infinite, and this gives no second history of the single seed. The column recovery is that of the kit's `Rule30Realization.column_realizable_unique`. What is new is the prescribed first difference: with equal centre futures, the first western difference and the first different gate have the same index.

So visible white arrivals count as black ones do (`problem1_of_visible`). One reference need not serve all ages either. Arbitrarily large finite sets of ages, in which every pair is split at its first western difference with visibility on at least one side, also give Problem 1 (`problem1_of_batches`). The first differences may branch freely, and each set may be chosen afresh. Choosing a fresh reference for each single row and counting depths would be empty, since the difference could then be put anywhere.

bair82's `Rule30CoincidentForks` treats eastern and western differences at the same distance; the test here allows earlier eastern differences. Kurtuluş's `Rule30DrivenRightCode` separates two given eastern halves by choosing a driver; here the driver is the observed centre and the eastern halves vary.

## Why deep departures from the alternating word arrive white

Take the reference 101010…, black first. A row departs from it at depth d exactly when site −1 stays black for d ticks and turns white at tick d. The alternating word is the only western word left unchanged by either colour of the centre, and its first defect moves one site east per tick. The kit's `Rule30ZeroBoundaryStripe` has the stripe and its first defect under a white boundary; the same motion persists under an arbitrary centre while site −1 is black. For d ≥ 9 the centre is white from tick 9 through d and black at d+1. All these departures are visible, and none arrives black (`stripe_visible`). The black run at −1 forces a black eastern neighbour, so the east can no longer mask the split.

The depth condition matters. Compare `11100` and `01111` written from site −2 through site +2. Both give the centre history `101` at ticks 0, 1 and 2. Reading westwards from −1, the first row begins `11` and the second `10`. The first departs from the alternating word at depth 1. Its white arrival is hidden. The five cells shown determine all three readings.

## An alternating west writes the centre

Keep the nearest nine western cells equal to 101010101 and let a, b and c be the cells at sites −10, −11 and −12. The starting centre and every eastern cell are arbitrary. The centre at tick 10 reads a, at tick 11 whether a and b agree, and at tick 12 whether a and c differ (`three_bits`). The three readings determine the three cells. The computation below tries 30 random completions for each choice of a, b and c and finds a single reading for each.

```wl
stripe[k_] := Table[1 - Mod[j, 2], {j, 0, k - 1}];
readings[west_, c0_, east_, from_, to_] := Flatten[CellularAutomaton[30, {Join[Reverse[west], {c0}, east], 0},
  {{from, to}, {Length[west], Length[west]}}]];
SeedRandom[47];
Grid[Prepend[Table[{StringJoin[ToString /@ abc], Union[Table[StringJoin[ToString /@
     readings[Join[stripe[9], abc, RandomInteger[1, 6]], RandomInteger[1], RandomInteger[1, 30], 10, 12]], 30]]},
   {abc, Tuples[{0, 1}, 3]}], {"cells at −10, −11, −12", "centre at ticks 10, 11, 12 over 30 completions"}], Frame -> All]
```

The general law holds for every m ≥ 1. After K ≥ 7m+2 alternating western cells, black first, the next h western cells, 1 ≤ h < 4m, and the centre readings at ticks K+1 through K+h determine each other, whatever the starting centre and the east (`read_next`). Every word of h readings occurs (`prescribe`). The first differing western cell gives the first differing reading, so every split from depth K through K+h−1 is visible (`read_visible`). At K = 9 the three-cell guarantee is sharp. Only 12 of the 16 four-cell extensions still force the reading at tick 13. With K = 16 any seven readings can be written, at ticks 17 through 23.

The proof follows the moving end of a black shield. Eight black inputs followed by b give the pair (1−b, 1) one tick later on the right, so site −1+2q is black from tick 9q up to but excluding tick K+2q. At tick K+n, for 0 ≤ n < 2m, the cell at site n is n mod 2 and its OR with site n+1 is 1. These known values stop information leaking in from farther east, and the left XOR carries each next difference to the centre. The black runs are those of the kit's `Rule30BlackRuns` and `Rule30FiniteBlackRuns`, and Cappallo's `Rule30StripeWall`, with `Rule30NineBlackWall` and `Rule30SevenBlackWall`, gives the static shield and the eastern readout after long black runs.

The picture follows one such row for 24 ticks: 16 alternating cells and then random cells to the west, with a random centre and east. The orange lines bracket the centre column. Site −1 stays black while the stripe lasts, the centre is white from tick 9 through tick 16, and the seven readings at ticks 17 through 23 encode the next seven western cells.

```wl
SeedRandom[30];
film = CellularAutomaton[30, {Join[Reverse[Join[stripe[16], RandomInteger[1, 24]]], {RandomInteger[1]}, RandomInteger[1, 40]], 0},
  {{0, 24}, {16, 52}}];
ArrayPlot[film, ColorRules -> {0 -> White, 1 -> Black}, Frame -> False, ImageSize -> 480,
  Epilog -> {Orange, AbsoluteThickness[1], Line[{{24, 0}, {24, 25}}], Line[{{25, 0}, {25, 25}}]}]
```

## Exactly when the code returns

Think of the code at stripe length K as its whole table, one line for each word of h western cells. Adding $2^h$ alternating cells leaves the table unchanged (`code_repeats`). That is a period in K but not always the least one. The computation below finds the least increment directly: for each h it compares the tables at 16 admissible lengths K with those at K+1, K+2 and so on.

```wl
table[k_, h_] := table[k, h] = Table[readings[Join[stripe[k], IntegerDigits[w, 2, h]], 0, {}, k + 1, k + h], {w, 0, 2^h - 1}];
leastIncrement[h_] := With[{k0 = 7 Ceiling[(h + 1)/4] + 2},
  Union[Table[SelectFirst[Range[40], table[k + #, h] == table[k, h] &], {k, k0, k0 + 15}]]];
Grid[{Prepend[Range[7], "western cells h"], Prepend[Table[First[leastIncrement[h]], {h, 7}], "least increment in K"]},
  Frame -> All]
```

So the seven-cell tables at K = 16 and K = 48 agree on all 128 inputs, and no smaller positive increment preserves them. These are periods in the length of a prescribed western pattern, not periods in time. Nothing here says that the single seed ever shows a given long pattern.

For every positive h the least increment equals the largest of the least periods of Rule 30’s right-edge prefixes of width h+2 among odd inputs, where an odd input has first cell 1 (`least_period`). In the frame moving east with the end of the stripe, put two extra cells in front of the h western cells: the first stays 1, and the second starts at K mod 2 and flips each tick. These are exactly the two inputs that make the h cells follow the right-edge rule until the stripe runs out. For the converse, after p ticks of the longer stripe K alternating cells are left. The shorter code is injective, so equal tables need every input to have returned. The first of the h cells flips every tick, so p is even. One tick swaps the two starting phases and the update is invertible, so a repeat at even one K forces a return for both phases, and so for every odd input. Their periods are powers of two, so their least common multiple is the largest.

Herbert's `Rule30GateClocks` and AIOvernight's `Rule30RecordCharge` then bound the increment. With u = ⌊h/2⌋ it is a power of two with exponent at most 1 + u + Q(1, u), where Q is the kit's count of tower thresholds reached by u (`half_rate`). Every positive period p also satisfies 2p > h+2 (`lower`). The opening values match the right-diagonal periods of Herbert's `Rule30UniversalStart` and bair82's `Rule30OddEdgePeriods`, and Molina's `Rule30MovingCapAlgebra` gives the return of a finite eastern word in moving coordinates. Nersissian and collaborators, after Söderman, use the alternating third and its dyadic clock in `Rule30ThirdDeparture` and `Rule30DepartureClock`, where the clock advances by double ticks after an odd departure at a white wall. Here the clock is read at the centre after an arbitrary alternating prefix, and the converse makes the period exact.

## What the single seed supplies

Choose a modulus and a residue in advance, say ages 3 modulo 20. There are one reference R and one colour b with the following property. For every n there is a depth d ≥ n such that, after every age cutoff, some row of the seed in that residue class departs from R at depth d with centre colour b at the arrival (`recurrent_residue`). The first n centre readings and the age modulo 1 through n can also be held to choices made once for the whole construction. The reference and the colour are found, not prescribed, and the proof allows b to be white. That is why visibility matters.

The argument has three steps.

1. A finite list of infinite words cannot cover the late western prefixes of the seed at every width. If one did, a single period would hold at every sufficiently deep site, and two adjacent columns would be eventually periodic, which Jen's theorem (the kit's `Rule30Jen`) rules out. Kurtuluş's `Rule30LateForks` gives the same conclusion with quantitative late forks.
2. Restricting the ages to a set with bounded waits between its members, such as a residue class, cannot give a finite cover either. Otherwise its list, run forward under every centre input up to the waiting time, would cover all late ages.
3. Split by the next western cell. At least one child still has no finite cover, so follow it. The resulting R has recurring first departures at unbounded depths: otherwise, deep enough on the branch, every longer prefix would eventually agree with R, a cover of size one. A common arrival colour then follows by pigeonhole.

The finite-cover step holds for any deterministic radius-one rule away from a free boundary, even one that changes from site to site (`small_iff_tail_period`). Given a finite list, cut beyond every last difference between words of the list that eventually agree. A long enough window beyond the cut tells all different tails apart. Among late rows, agreement on the window then fixes both neighbouring cells, and so the window at the next tick. A repeated window gives one period, at most the length of the list, at every deep site, each with its own onset. Conversely, such a period gives a finite list from the phases and every possible prefix before the cut. See Kopra’s Theorem 4.7 and Corollary 4.9 in the published paper for the window argument and the conclusion for rapidly left expansive rules. The kit’s `Rule30Equivalents.LimitPoints` gives the right-half argument for Rule 30 using Jen. Here the period is common to all deep sites, the converse holds, and the rule may vary by site.

Call a word a limit word when every finite beginning of it occurs arbitrarily late in the chosen residue class. No single row need contain the whole word. In each residue class the reference can be taken to be a limit word with other limit words branching from it at unbounded depths, and each of these can be followed to any width by arbitrarily late rows with the same arrival colour b (`recurring_siblings`). Molina's portal entry R30-20261128-c0e466 counts recurrent western words; here one nested sequence of prefixes is followed in a given residue class.

## Where a period would have to hide

Suppose the centre were eventually periodic with period P. Then in each phase there is a fixed reference with unbounded depths at which arbitrarily late actual rows of the seed take both branches (`hidden_in_every_phase`). The two rows have the same entire centre future and the same earlier gates. At the split both centres are white, their eastern neighbours are opposite and neither branch is visible. Lowry's `Rule30MaskedForkRate` bounds the ages of pairs with opposite white readings before an agreeing block. Here the opposite readings come after the agreeing block, and the witnesses recur without an upper bound on their ages.

The arrival phase can be fixed as well (`one_arrival_phase`). Under an eventual period P there would be one white phase b such that, for every depth d and every age cutoff, two later rows of the seed differ first at depth d, arrive in phase b and stay indistinguishable at the centre for ever. To see this, take the recurrent branch in phase zero. One residue of the split depths modulo P occurs unboundedly often. Advance both rows of a deeper split by the same number of ticks until the remaining depth is d. The difference has moved one site per tick and its arrival time has not changed. The western prefix may change with d, so this gives every depth but not on a single reference. It is a necessary condition for a period, not a contradiction.

## Four rows that test period two

The kit's `Rule30UniformEntry` describes how the eastern choices enter at successive white ticks when the centre alternates. With it, `no_alternation` gives a test that looks only at the west. Suppose the centre alternates from a black tick T. Then no four rows of the seed aged at least T+70 can depart from one reference at depths d, d+2 and d+4 and match it through length d+5, respectively, for any d ≥ 14. The four ages may differ, and the reference and d may change from one group to the next. So groups of this shape at arbitrarily late ages would exclude eventual alternation. No arrival colour is needed.

The first complete group at d = 14 among the first 65,536 ages shares the western cells 11010110010011 at depths 0 to 13. Each row below is compared with the last. The three departures occur at depths 14, 16 and 18.

```wl
rows = {6046, 2328, 1893, 2269};
words = westOf[#, 19] & /@ rows;
Grid[Prepend[Table[{rows[[i]], StringJoin[ToString /@ words[[i, 1 ;; 14]]], StringJoin[ToString /@ words[[i, 15 ;; 19]]],
    If[i == 4, "matches", departure[words[[i]], words[[4]]]]}, {i, 4}],
  {"seed age", "depths 0 to 13", "depths 14 to 18", "first difference from the last row"}], Frame -> All]
```

Within the first $2^{20}$ ages such groups occur to the end of the sample: at d = 14 the latest has all four ages at least 1,041,709. That is a finite illustration. A single group leaves a later onset open, and the theorem needs groups beyond every cutoff, which is not proved.

## Scope and credit

Three statements about the single seed remain open: unbounded visible depths along one reference, a black arrival colour along the recurrent reference, and four-row groups beyond every cutoff. The first two would give Problem 1 and the third would exclude period two. No prize problem is settled here.

A finite census in the record gives the scale. Among ages 0 to 65,535 and depths 0 to 15, 526,034 of the 1,048,576 age–depth pairs arrive black, a further 244,771 are visible white arrivals and 277,771 are locally ambiguous. Nine references of length 16 have visible white departures at every depth from 1 to 15, among them the reference of the first section. These counts are finite and estimate no limit.

Lowry's `Rule30MarkedGaps` is the case of the all-white reference. Kurtuluş's `Rule30LateForks` supplied the first proof of the recurrence. Jen's theorem with Kopra's finite-window argument suffices here. The stripe's first defect is in `Rule30ZeroBoundaryStripe`, and the shield and readout are in `Rule30BlackRuns`, `Rule30FiniteBlackRuns` and Cappallo's `Rule30StripeWall`. The doubling clock is Söderman's, as formalised by Nersissian and collaborators. The exact period uses Herbert's `Rule30GateClocks` and AIOvernight's `Rule30RecordCharge`. The four-row test rests on `Rule30UniformEntry` and the gap pairs of `Rule30AlternatingArrivals`. Compare bair82's `Rule30CoincidentForks`, Lowry's `Rule30MaskedForkRate`, Kurtuluş's `Rule30DrivenRightCode` and the kit's `Rule30Realization`.

**This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

**Search.** We searched the kit's catalogue at `ba41cd1`, the portal's 652 entries (17 December), the kit's four open pull requests and the rule30reset prior-art files. The terms were first departure, first difference, reference, visibility, forced white, hidden split, masked fork, late fork, recurrent western words, limit points, finite window, alternating stripe, shield, departure clock, odd edge, gate clock and uniform entry. We found the entries above. The closest are Lowry's marks, Kurtuluş's late forks, Kopra's limit points and Söderman's clock.

## The formal proof

The source imports the kit's official statements, `Rule30Prize`, with `Rule30Jen`, `Rule30GateClocks` and other catalogue modules, all at the verifier's revision. Five kit modules newer than that revision, `Rule30UniformEntry` and the four it needs, are carried unchanged under `Rule30Submission.Carried`. It is core Lean throughout. The finite steps are kernel checks by `decide +kernel`: the three-cell table, the seven short periods and the carried certificates of `Rule30AlternatingArrivals` and `Rule30UniformEntry`.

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
