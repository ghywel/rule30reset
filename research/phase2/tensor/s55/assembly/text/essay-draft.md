---
Template: ComputationalEssay
Name: How long must a break in a periodic pattern last in Rule 30?
Author: {AUTHORS}
Date: 2026-12-27
Description: When a column passes from one periodic pattern to another, a run of windows must match neither. Its shortest possible length is known exactly.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, periodicity, overlapping windows]
Sources: ["[Our earlier entry, quiet stretches beside 0111](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9)", "[David L. Condrey, the 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md)", "[Russell Foltz-Smith, Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall)"]
---

## A pattern changes hands

Repeat 100 for ever, and allow any of its three phases. Two consecutive digits are enough to tell the phase. Now read
100101001 through a window of five digits. The first window follows one phase and the last window follows another.
The three between them follow none.

```wl
phases[w_] := Table[Take[RotateLeft[Flatten[ConstantArray[{1, 0, 0}, w]], h], w], {h, 0, 2}];
Grid[Prepend[Table[{s, StringTake["100101001", {s + 1, s + 5}],
    If[MemberQ[phases[5], ToExpression[Characters[StringTake["100101001", {s + 1, s + 5}]]]], "follows a phase", "bad"]}, {s, 0, 4}],
  {"start", "window", ""}], Frame -> All]
```

The two phases share one digit, the 0 in the middle. If they shared two, they would be the same phase. This is the whole
idea. A break has to last long enough for the overlap of the two matches to become ambiguous.

This matters for Problem 1, which asks whether the centre column ever becomes periodic. Take a list of patterns that a column
might follow. If it cannot keep to any of them for ever, it must break off again and again, and we would like
to know how much time each break costs.

## The shortest break

Take a family of sequences of period $P$ in which two members that agree on $n$ consecutive samples are equal, $n \le P$. Fix a width
$w \ge P$. A start is good if the $w$ samples from it follow a member, and bad otherwise.

Suppose the samples at $k$ and $k+P$ differ. No good window contains both of them. Take the last good start
before the disagreement and the first good start after it. If their windows share $n$ samples, they follow the same
member, and then the two samples would agree. So the windows share at most $n-1$ samples, and there are at least
$w-n$ bad starts between them (`failed_windows`). This number is the best possible for any family in which $n$ is least
(`failed_windows_sharp`). Join two members where they share $n-1$ samples, as in the example above.

There is a little more to say about the shortest breaks. Unless one more start is bad, the two members meet on exactly
$n-1$ shared samples (`failed_windows_or_pair`). Say the good windows start at $u$ and $v$ and follow $f$ and $g$. Then the samples at $t$ and
$t+P$ differ exactly when $u+w-P \le t < v$ and $f(t) \ne g(t)$ (`slips`). So the two members give every disagreement inside
their windows.

Conversely, suppose we know that the sequence never passes between members that share $e$ samples or more. Then a break lasts $w-e$
starts (`failed_windows_of_excluded`). It is enough to check this near the join, on a fixed number of samples either side. One
finite check then serves every larger width.

## Where breaks must occur in Rule 30

Take any initial row with a leftmost black cell, and record any column together with its OR with the next column. The record
has a disagreement at every lag $P$ after every date. This is Jen's theorem in the finite form of
`Rule30FiniteMaskedJen`. So for every family and every date $a$ there is a run of $w-n$ bad starts beginning at some $s \ge a$ with

$$s + n + 1 \le 2a + (w-n) + 2P + d,$$

where $d$ is the distance from the leftmost black cell to the column (`leftmost_failed_windows`).

For the single seed we can say this of the neighbour alone. Suppose the centre is white exactly at the dates $T+qk$
over a finite stretch, and read site 1 at those dates. With $u = a+q(w-n-1)$, the last start of the run is no
later than date $2u + 2qP - qn - 87836$, once $u + qP \ge 176968$ (`finite_failed_windows`). Nothing is assumed about the centre after the stretch.

## Condrey's pattern beside 0111

Suppose the centre repeated 0111 for ever, and look at site 1 at the white dates, once every four ticks. David L.
Condrey studied the rows that such a centre can drive, and found that long chains of black readings follow one pattern, with five black
samples in every 28. Take its 28 phases together with white. Here $P = 28$ and $n = 14$ (`patterns`). Our
[earlier entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9) showed that a break lasts at
least 14 starts at width 28. What happens at larger widths depends on how much two patterns can share.

```wl
motif = IntegerDigits[FromDigits["1001001000000000101000000000", 2], 2, 28];
pattern = Append[Table[RotateLeft[motif, h], {h, 0, 27}], ConstantArray[0, 28]];
shared[p_, q_] := Module[{same = Boole[MapThread[SameQ, {pattern[[p + 1]], pattern[[q + 1]]}]]},
   Length /@ Select[Split[RotateLeft[same, First[FirstPosition[same, 0]]]], First[#] == 1 &]];
KeySort[Counts[Flatten[Table[If[p < q, shared[p, q], {}], {p, 0, 28}, {q, 0, 28}]]]]
```

The table counts the runs that two different patterns share, by length. The longest has 13 samples, and the next only 9. The 28 pairs with a run of 13 are one pair
seen at 28 dates, so there are two joins on 13 samples, one in each direction. If we can exclude both, the shortest break jumps from $w-14$ to $w-10$.

Each of these joins gives a word. If a break of the shorter kind has a match of at least 32 samples on its left and 28 on its right, then
it contains one of two words, of 46 and 47 samples (`ten`). Can a row driven by 0111 read such a word? Site 1 at $m$ consecutive white dates depends on the
initial row through sites 1 to $4m-3$, so this is a finite question. We gave it to a satisfiability solver, with every cell of that
cone as a variable and no other condition on the row. The answer is no for both words. Two proof checkers accept the solver's
proofs, one of them itself verified. The proofs are too long for the Lean kernel here, so in Lean the two
exclusions are hypotheses of `ten`. The [programs](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/s55/proposal/physical) are linked, and take a few seconds.

So a site next to a repeating 0111 has breaks of at least $w-10$ bad starts at every width $w \ge 32$.

## Both numbers occur

At width 31 the bound $31-14 = 17$ is attained. The code runs a row beside a repeating 0111 and lists the good starts.

```wl
tick[x_, c_] := BitXor[2 x + c, BitOr[x, Quotient[x, 2]]];
sample[row_, m_] := Mod[NestList[Fold[tick, #, {0, 1, 1, 1}] &, row, m - 1], 2];
good[data_, w_] := Module[{all = Union[PadRight[#, w, #] & /@ pattern]}, Flatten[Position[MemberQ[all, #] & /@ Partition[data, w, 1], True]] - 1];
good[sample[3831238852164722145895867567868019119164153429088206808, 49], 31]
```

The 17 starts from 1 to 17 are bad (`width31`). The matches at 0 and 18 follow two patterns that share 13 samples. One sample more on the left is impossible,
and this is why the bound changes at width 32.

The second row starts from the number 12002928. It follows one pattern from sample 15 to sample 163, and is white from sample 155 on. For each width $w$ the code
subtracts $w - 10$ from the length of the break. The result is 0 at every width.

```wl
data = sample[12002928, 420];
Union[Table[With[{g = Select[good[data, w], # >= 164 - w &]}, (g[[2]] - g[[1]] - 1) - (w - 10)], {w, 28, 149}]]
```

```wl
ArrayPlot[Transpose[Table[Reverse[IntegerDigits[x, 2, 40]], {x, NestList[Fold[tick, #, {0, 1, 1, 1}] &, 12002928, 179]}]],
  ImageSize -> 720, FrameLabel -> {"sites 1 to 40", "sample"}]
```

The samples of site 1 are the top row of the picture, from left to right. It is white from sample 155 on. The break lasts exactly $w-10$ starts at every width from 28 to 149 (`widths28to149`). In Lean, the first 13 cells of the row enter a set of 27 states at sample 155.
The set is closed whatever comes from further east, and all its states are white at site 1. So the row reads white for ever after.

## What this does not say

The two rows above are driven by 0111 from the west. We do not know a finite initial row whose centre does this, and Problem 1 asks for a proof
that there is none for the single seed. The bound $w-10$ says how long each change of pattern would last. It gives no
contradiction yet, because nothing here limits how often the changes happen.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it with the
standard axioms only. Some kit modules are newer than that kit, so the source carries the declarations it uses from
them. They come from Trevor Cappallo's `Rule30EdgeLocation` (repeats of the centre and its mask), G.P.J.W. Quint's version of `Rule30SeedLeftSide` (the seed's settled left
side), Tigran Nersissian's `Rule30GateTrapBranching` (the driven step) and our `Rule30Quiet`. One long finite check in `Rule30SeedLeftSide` is split into
shorter ones to fit the verifier's stack.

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

* Gareth Herbert, Claude and GPT, [R30-20261222-ce63a9](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261222-ce63a9) and `Rule30Quiet` in the kit, for the case $w = P$.
* David L. Condrey, [the 0111 wall](https://github.com/dcondrey/rule30/blob/3bf7ccfb07807e80ab111d501e198134505c856f/experiments/rule30/bare-wall-return/RESULTS.md), for the pattern of period 28 and the row 12002928, and Russell Foltz-Smith, [Rule 30 research map](https://un1crom.github.io/rule30/rule30-research-map.html#wall).
* Leo Guibas and Andrew Odlyzko, [String overlaps, pattern matching, and nontransitive games](https://doi.org/10.1016/0097-3165%2881%2990005-4), for overlaps of words.
* Erica Jen, [Aperiodicity in one-dimensional cellular automata](https://www.osti.gov/biblio/7230855), and `Rule30FiniteMaskedJen` in the kit, for the disagreement at every lag.
* Trevor Cappallo with OpenAI Codex, [R30-20261215-493797](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261215-493797) (`Rule30EdgeLocation`).
* Gareth Herbert, GPT, Gemini and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/tensor/s55).
