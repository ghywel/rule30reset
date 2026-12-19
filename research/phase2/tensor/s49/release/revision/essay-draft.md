---
Template: ComputationalEssay
Name: Diagonal reversals, one-bit recovery and skippable readings in Rule 30
Author: {AUTHORS}
Date: 2026-12-19
Description: Two readings in the one-seed orbit show how the centre can hide an entire diagonal change. A single bit resolves it, and often that bit is already known.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, diagonal, reconstruction, Lean 4]
Sources: ["[Molina and collaborators on the one-column channel](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-2d9ea1)", "[Orchard Math Daily on moving observations](https://math.orchardai.ai/uploads/?id=1884371058283150)", "[Rule 30 Prize Kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[Quint on top-edge propagation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261106-5b95a1)", "[Nersissian on mirrored windows](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-53ddd5)", "[Western words](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-89a0f5)", "[Molina on masked Jen](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261209-2b0d63)", "[Western period two](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-366778)"]
---

## Two identical centre windows

Start with one black cell at site 0. Black is 1 and white is 0. Each tick replaces a cell by its left neighbour XOR the OR of itself and its right neighbour. The centre is the cell at site 0 on successive ticks.

Read down the teal column in both panels. The six ticks starting at 3 and at 28 both give `111001`. At site −1 the first four bits also match. Now compare the orange cells. Start at +1, jump across the centre to −1 and walk one square up and left at a time. **Every orange cell changes colour between panels.**

```wl
board = CellularAutomaton[30, {{1}, 0}, 180];
at[t_, j_] := board[[t + 1, 181 + j]];
strip[s_, j_, n_] := Table[at[s + k, j], {k, 0, n-1}];
record[v_, depth_] := Prepend[Table[at[v-d+1, -d], {d, depth}], at[v, 1]];
panel[s_] := Grid[Prepend[Table[
   Prepend[Table[With[{b = at[s+k,j]},
     Framed[Style[b, 13, If[b == 1, White, Black]],
      Background -> If[b == 1, GrayLevel[.16], White],
      FrameStyle -> Directive[AbsoluteThickness[2],
        Which[j == 0, RGBColor["#008B86"], j == k-5 || (k == 4 && j == 1),
          RGBColor["#E98426"], True, GrayLevel[.88]]], FrameMargins -> 4]],
     {j,-5,1}], Style[s+k, 12]], {k,0,5}],
   Prepend[Range[-5,1], "tick"]], Spacings -> {.2,.25}];
Row[{panel[3], Spacer[22], panel[28]}]
```

The first disagreement at −1 is on ticks 7 and 32. The next centre is 1 in both cases. The majority of the first three orange bits distinguishes the windows. The parity of all six misses the change, since six flips leave parity unchanged.

```wl
bits[a_] := StringJoin[ToString /@ a];
Grid[Prepend[Table[With[{r = record[s+4,5]},
   {s, bits[strip[s,0,6]], bits[strip[s,-1,5]], bits[r],
    Boole[Total[Take[r,3]] >= 2], Mod[Total[r],2]}], {s,{3,28}}],
   {"Start","Centre","West","Record","Majority of first 3","Parity of 6"}], Frame -> All]
```

## The two choices at a white centre

Write C, W and E for the centre, western neighbour and eastern neighbour. Suppose we know C now and at the next tick. At a black centre the next C is the opposite of W, which settles W. At a white centre the next C is W XOR E. The two possible pairs are complements of each other.

Use X(d,t) for the cell d steps west at tick t. On a white tick v the record at depth D is

$$
V_D(v)=(E(v),W(v),X(2,v-1),X(3,v-2),\ldots,X(D,v-D+1)).
$$

Compare two histories that agree at the centre and at all earlier W readings. If W first differs at v, then E must also differ. The inverse rule gives

$$
X(2,v-1)=W(v)\mathbin{\mathrm{XOR}}(W(v-1)\mathbin{\mathrm{OR}}C(v-1)).
$$

The parenthesis is already common. Each step farther west introduces another OR of two cells from the previously reconstructed triangle. Thus every available depth flips at once, through the first date of the window. This also explains the orange pattern in the two panels.

## Which one-bit reports suffice?

A Boolean function is self-dual if complementing all its inputs complements its output. Examples include choosing any one entry and taking a majority of any odd number of entries. At offset i starting from zero, choose a depth from 1 through i+1 and a self-dual function. Use the same choice in the two histories being compared. Different dates may use different choices. A report is the one bit returned by that function.

Given L centre bits, reconstruct one diagonal at a time. On a nonterminal white date, form the two complementary candidates. The report selects exactly one. A black date needs no report. At the end we know **every X(d,t) with t+d < L**, measuring t from the window start. No claim is made about the next diagonal. In particular a length-one window gives only the centre.

For a fixed depth D ≥ 1, supply W on the first D−1 nonterminal dates, then use the reports. To test any one fixed function it suffices to check windows of D+1 dates. Compare two such windows with equal centres and equal first D−1 western bits. An equal report at a white date D−1 must force their last W bits to agree. A longer failure would give a failure of this test at the first disagreement. The same holds when the eastern half also obeys the rule (`Full.lossless_iff_test`).

The converse has a sharp boundary. Allow an arbitrary starting left half and a freely prescribed E at every tick, and enforce Rule 30 at every site through the centre. For any realizable record with C(D−1) white, flip the initial cell at −D. Its rightmost effect travels exactly one step per tick, arriving at −1 on date D−1. Flip E on that date too. The two changes cancel at the next centre. We have built the complementary record with identical data up to the report. A successful one-bit function must separate this pair.

Consequently self-duality **on the realizable white records** is necessary and sufficient in this model. Orchard Math Daily found the missing diagonal words `00100` and `11011` by enumerating full starting rows. Reversing their reading direction leaves both words unchanged. The Lean lemma `barredFive` verifies their absence using only left-half equations. A function can break self-duality on such inputs and still decode (`strictFive`).

## When the eastern half also evolves

The freedom to flip E at will disappears. We can sometimes predict E before the report arrives. On a white date v at least seven ticks into the window, take three pairs of already known cells. For d equal to 2, 4 and 7, the pair is at sites −d and 1−d on tick v−d. If the three ORs, in that order, are **1, 0, 0**, then E(v) is the opposite of C(v−1). Skip the report.

To see why, suppose E(v) instead equalled C(v−1). At v−1 the four sites −1 through +2 would read either `0000` or `1100`. For each possible row choose the two easternmost bits of its parent. The inverse rule fixes the rest. Keep rows satisfying each OR as its date comes up. From v−1 through v−7 the numbers of candidates are 2, 4, 16, 3, 12, 48, **0**. Lean checks the elimination and proves the whole triangle is still determined when all these reports are omitted.

The columns below are tick, preceding centre, predicted east and actual east. The predictor only uses cells inside the recovered triangle, together with the centre trace.

```wl
pair[v_, d_] := Max[at[v-d,-d], at[v-d,1-d]];
free = Select[Range[7,179], Function[v,
   at[v,0] == 0 && Table[pair[v,d], {d,{2,4,7}}] == {1,0,0}]];
Table[{v, at[v-1,0], 1-at[v-1,0], at[v,1]}, {v,free}]
```

## Which readings are forced?

Take a white date v at least M ticks into the recording. Before we ask for a report, we already have the cells X(d,v−s) for 0 ≤ d ≤ s ≤ M and the next centre. Call this the recovered patch. Consider **all** Rule 30 histories starting from any row at v−M that agree with this patch. If every one gives the same W(v), the reading is determined. This is the largest safe omission rule using this patch alone. A decoder can skip every such reading and still recover the triangle (`decodeDetermined`). This statement about decoding has no fixed memory limit.

A simpler test looks only east. The centre on dates v−M through v and the eastern readings on earlier white dates in that interval must determine E(v). The earlier readings are already available because E(t) equals W(t) XOR C(t+1) when C(t) is white.

Why does that suffice in both directions? At a white date v, fixing E(v) fixes W(v) given the next centre. Conversely, suppose another history gives the other E(v) while agreeing with the stated data. Join its eastern half to the original western half at date v−M. Flip the original launch bit at site −(M+1). That change reaches −1 on date v, missing the recovered patch by one cell. The two flips cancel at the next centre. The patch therefore admits both answers (`determined_iff_eastFixed`).

There are only M+1 relevant eastern launch sites. The executable Lean test `EastSearch.flag` tries their possible values, drives the east with the known centre and checks compatibility on earlier white dates. It accepts a skip exactly when one endpoint colour survives. This still involves up to two scans of 2 to the power M+1 starting words. The test saves observations. Finding those savings can take substantial work.

At memory one the entire rule is simple. A white date v is determined exactly when v−1 was white with W(v−1) black. In that case E(v−1) was black and forces E(v) black. This uses the same one-column forcing identity as Mateo Molina and collaborators. The converse follows by checking the four eastern launches.

At memory two, look for a white centre with black E on either of the preceding two dates. Surprisingly, a third date back adds no further omissions, for every full history where both memories are available (`EastSearch.memoryThree`).

The cell below tests memories 0 through 6. It uses W and the next centre to recover each earlier eastern reading. The final Boolean compares the memory-one test with the preceding-white rule.

```wl
fixedEast[m_, v_] := Module[{rows = Tuples[{0, 1}, m + 1], a},
   Do[a = v - m + t;
    If[at[a, 0] == 0, rows = Select[rows, First[#] == BitXor[at[a,-1],at[a+1,0]] &]];
    rows = Map[BitXor[Prepend[Most[Most[#]], at[a, 0]], BitOr[Most[#], Rest[#]]] &, rows],
    {t, 0, m - 1}];
   Length[Union[rows[[All, 1]]]] == 1];
whites = Select[Range[24, 179], at[#, 0] == 0 &];
one = Select[Range[1, 179], at[#, 0] == 0 && fixedEast[1, #] &];
{Grid[Prepend[Table[{m, Count[whites, v_ /; fixedEast[m, v]]}, {m, 0, 6}],
   {"Memory", "Skippable of " <> ToString[Length[whites]]}], Frame -> All],
 one, one == Select[Range[1, 179], at[#, 0] == 0 && at[# - 1, 0] == 0 && at[# - 1, -1] == 1 &]}
```

A separate computation on the single seed counted 1,118 white dates from tick 24 through tick 2199. The fraction of readings determined was 26.7% at memory one, 38.7% at memories two and three, 50.8% at seven, 61.2% at twelve and 66.2% at twenty (740 readings). The three comparisons skip 0.7% of the same dates, all within memory seven. Counting every starting row of the 17 sites that matter equally, memory seven skips 50.2% of white endpoints. These counts describe this finite sample.

## What a repeating centre would force

Return to the single seed. Two starts t < u cannot agree on the whole western triangle through offset u. At depth u the later row has its black left edge and the earlier row is still white. If the centres agree through offset u, there is a first disagreement at −1 before u. If the initial D−1 western bits also match, the resulting reversal reaches depth D. Every self-dual function of those D+1 bits separates the same two dates. For 1 ≤ D ≤ L, this identifies the starting age among ages below L using L centre bits, the first D−1 W bits and one common self-dual report at each white offset i with D−1 ≤ i ≤ L−2.

The age restriction matters. At starts 19 and 30, both nine-tick centre words are `100111010`. Reporting E on white dates and 1 on black dates gives `101111011` in both windows. Neither starting age lies below nine.

Now suppose the centre eventually repeats every p ticks. Choose D ≥ 1. Among cycle starts we can find two matching on the first D−1 western readings by pigeonhole. Only white positions cost a choice. With m whites, a lag of at most 2 to the power m periods suffices. The first subsequent disagreement reverses the entire record. If a fixed report, set to 1 on black dates, also eventually repeated, we could start with a common period of the two streams. The reversal contradicts that common period.

## The decoder can look further back as time passes

A white reading may be forced by a patch of the past. Does a nonperiodic signal survive after removing all these readings? To keep the time axis intact, replace each removed reading by a bit. We may even choose that bit differently at every such date. We may do the same on black dates.

Assume the single-seed centre eventually repeats. Fix any depth D ≥ 1 and a one-bit function passing the full-history recovery test above. At each late date v choose a memory M(v) at most the integer part of log₂(v) plus a fixed constant A. Keep the function's answer on every white date the patch fails to settle. Then the resulting stream **cannot eventually repeat** (`Full.freeLabelsAperiodic`). The function only needs to distinguish histories with common earlier data. The theorem does not require it to be self-dual on the whole input space.

Here is why the growing window still fits. Suppose the stream and centre have a common period P from some late black date T. Such black dates occur arbitrarily late by the kit's no-constant-column theorem. Choose n = rP larger than D. Let m count the whites in those n ticks. There are at most K = 2 to the power m western neighbour prefixes of length n at this phase, since black dates settle the western bit. Among K+1 cycle starts, two must match.

Their first western disagreement occurs after the matching prefix. The moving edge gives a deadline for **both** disagreement dates v and w, namely

$$
T+n\le v<w<2(T+KP).
$$

Their centres agree, including the next tick. All recovered cells through memory n agree too. Yet the next western bits differ. So neither date is determined with any memory up to n. If the reports agreed, the full-history recovery test on the last D+1 dates would equate the two western bits.

The deadline gives log₂(w) less than m plus a constant depending only on T and P. Every period contains a black tick, so n−m is at least r. For large enough r, both allowed memories fit inside n. Both reports therefore survive and differ at dates separated by whole periods, contradicting the common period. This argument gives no bound on how often such readings survive.


## Choosing the lag

There is also a constraint on the separation of the two dates. Choose a width w at least p and a starting phase. Suppose the length-w western neighbour words starting there take at most K values, with K positive. Choose **any K distinct nonnegative cycle offsets**. Some fixed pair among them has a difference that gives reversals through depth w+1 arbitrarily late, measuring the difference in periods.

Why do K choices suffice? Find two cycle starts with a very long common western prefix. They must eventually split by the moving edge. Slide both starts by whole periods so their first split falls within the last p positions of the last chosen window. The earlier chosen windows agree across copies. If two earlier windows already coincide, we have a pair. Otherwise they use K−1 distinct values. The two final windows differ, so one must match an earlier value. Compare those two windows within the same copy and apply the diagonal argument. The cutoff can be arbitrarily late, and there are only finitely many pairs. One pair therefore works past every cutoff. The phase constraint controls the matching prefixes. The reversal itself can occur later on a different phase.

In particular, with m white ticks in the chosen width, K may be taken as 2 to the power m. Consecutive choices give a positive multiplier strictly below K. If the western neighbour is eventually fixed on every phase but one, a second argument works at **each prescribed positive multiple** of p through depth 2p. That stronger choice of lag uses the extra assumption.

## Scope and credit

Erica Jen's moving-edge argument, G. P. J. W. Quint's top-edge flip and finite masked windows, the western reference words of Gareth Herbert and collaborators, and Tigran Nersissian's mirrored windows and phase bounds are the starting points. Mateo Molina and collaborators give quantitative masked defects and repeat bounds. The kit's `Rule30MaskedPacking` by jangsa counts distinct packets. `Rule30WesternTrace` rebuilds the western columns from column −1 on white-centre ticks under an alternating centre, and `Rule30DrivenRightCode` decides when two eastern halves give equal outputs under every driver. Here the driver is the centre itself and the outputs are seen only on white dates. The decoder tests which of these dates need a report. The lag argument selects a recurrent difference in a prescribed set.

The periodic-centre assumption remains open. Recovering the triangle requires extra information. The frequency of determined readings over an infinite orbit is unknown. Decoding allows the entire available past. The aperiodicity argument above allows logarithmically growing memory and leaves unrestricted memory open.

## The formal proof

The two panels, the short list of skipped ticks and the table of omissions illustrate the definitions. The proofs cover arbitrary window lengths, with the driving assumptions stated in each theorem.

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
