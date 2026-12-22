---
Template: ComputationalEssay
Name: Which eastern continuations let a Rule 30 column settle?
Author: {AUTHORS}
Date: 2026-12-22
Description: The last successful continuation predicts when a leftmost black cell appears.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, eventual constancy, spatial periodicity, checkerboard]
Sources: ["[David L. Condrey, Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431)", "[Alternating preimage synchronisation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30AlternatingPreimageSync.lean)", "[Checkerboard invasion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean)", "[White gaps and black slabs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean)", "[Periodic preimage depth](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodicPreimageDepth.lean)", "[Checkerboard lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)", "[Finite cone counts](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30EntropicBorders.lean)", "[Healing bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30HealingBound.lean)"]
---

## One black cell changes the answer

Start with the single black seed at site zero, surrounded by white. Cover the seed and everything east of it. We see a half-line of white. Can we fill in the covered sites so that some column eventually settles to one colour?

Yes. Fill them all white. In fact this is the only answer. Now uncover the seed. No choice of the remaining sites will make even one column settle. There is a third possibility on other rows. If the part we see alternates sufficiently far to the west, every choice works.

We will show that these are all the possibilities. We will also show how to read the date when a leftmost black cell comes into existence from the continuation we have just ruled out, and how to list all possible positions of that cell.

## The date can be much later

Consider two rows extending infinitely in both directions. The first repeats the word `000011`, with the first bit of a block at site zero. The second changes just that bit to black. Neither row initially has a leftmost black.

Rule 30 takes the XOR of the left parent with the OR of the middle and right parents. We compute a finite window by discarding one cell at each end per tick. This leaves exactly the data needed for each displayed site.

```wl
r30[a_, b_, c_] := BitXor[a, BitOr[b, c]];
cropStep[w_] := r30 @@@ Partition[w, 3, 1];
word = {0, 0, 0, 0, 1, 1};
start = Table[word[[1 + Mod[j, 6]]], {j, -26, 26}];
edited = ReplacePart[start, 27 -> 1];
window[w_] := Map[Take[#, {Ceiling[Length[#]/2] - 13, Ceiling[Length[#]/2] + 13}] &,
   NestList[cropStep, w, 13]];
panels = window /@ {start, edited};
cellPanel[a_, dx_, label_] := {
  Text[Style[label, 13, Bold], {dx, 2.7}],
  Table[Text[Style[j, 10], {dx + j, 1.3}], {j, -10, 10, 5}],
  Table[Text[Style[t, 10], {dx - 14.6, -t}], {t, 0, 13}],
  Table[{If[a[[t + 1, j + 14]] == 1, GrayLevel[.12], GrayLevel[.96]],
    Rectangle[{dx + j - .47, -t - .47}, {dx + j + .47, -t + .47}]},
    {t, 0, 13}, {j, -13, 13}]};
Graphics[{cellPanel[panels[[1]], 0, "Periodic background"],
  cellPanel[panels[[2]], 31, "One changed cell"],
  FaceForm[None], EdgeForm[Directive[RGBColor[.95, .34, .06], AbsoluteThickness[2]]],
  Table[Rectangle[q - {.5, .5}, q + {.5, .5}], {q, {{31, 0}, {26, -10}}}]},
  PlotRange -> {{-16, 45}, {-14, 3.8}}, ImageSize -> 720]
```

The labels across the top are sites. Ticks run downwards from zero. The first orange outline marks the edit. At tick 9 the entire background is black. At tick 10 it is white. At precisely that tick a leftmost black cell appears on the edited row at site −5, the second orange outline. The western half outside the picture still agrees with the background there by locality. Before tick 10 that half carries infinitely many black cells.

The two outlines answer different questions. Site zero is where the original continuation first becomes unavailable as we uncover the row. Site −5 is where the new edge stands when it first exists. The date depends on the original row alone. The place can also depend on the changed cells, and we return to it below.

## What counts as a success?

Number sites by the integers, increasing eastwards. Fix an initial row $y$ and a cut $r$. We know all bits $y(i)$ with $i$ at most $r$. A completion $z$ agrees with these bits and assigns every remaining bit. It succeeds if there exist a site $j$, a colour $b$ and a tick $T$ such that the cell at $j$ is $b$ at every tick from $T$ onward.

We allow different successful completions to use different sites, dates and colours. Here is the classification for a fixed cut (`completions`, `two_easts_iff`, `unique_iff`).

* **All.** Sufficiently far west the initial row alternates. Its two possible phases have black on even or odd sites. Each site eventually keeps the colour given by that phase. For each fixed site we can choose one deadline valid for every completion.
* **One.** The whole known half repeats, right up to the cut, and the row obtained by repeating its block to the east eventually becomes entirely white. This is the unique successful completion.
* **None.** If neither condition holds, every column of every completion changes colour arbitrarily late.

In the first case the deadlines may grow with the site. The claim makes no prediction of a single tick when the whole line is a checkerboard.

## Why one settling column suffices

Suppose the column at $j$ settles. Translate $j$ to zero. If it stays black, Molina's `Rule30AlternatingPreimageSync.black_tail_sync` forces the matching checkerboard on the initial far west. If it stays white and the site immediately east is black at any time after settlement, including the first settled tick, the same module's `white_tail_sync` forces the other phase.

One possibility remains. Both sites stay white from the settling tick. Each additional tick of adjacent whites extends the compulsory white interval on that first row by one site in each direction. This is bair82's `Rule30VacuumGapAncestry.white_pair_run_forces_gap`. Let the duration grow. The entire row at the settling tick must have been white.

Conversely, Quint's `Rule30MultiStrainHealing` gives a uniform invasion bound. An initial alternating half ending at a black site protects itself and gains at least two sites every nine ticks. This reaches any fixed site regardless of the east. An entirely white row stays white. This proves the two alternatives in `initial_iff` and gives the eventual colour.

## Why extinction is a ring calculation

If a nonwhite initial row ever becomes entirely white, the preceding row at first extinction is entirely black. Indeed a white output forces its western parent to equal the OR of the other two parents. Any black parent then forces the parent to its west black. A white parent forces both parents to its east white. A nonconstant predecessor could only be black on the left and white on the right, and the first white in such a row would have black output.

A row that becomes entirely black after $n+1$ ticks has spatial period $3\cdot 2^n$ at launch. The kit already supplies this ancestry bound. The first step back from a solid black interval forces period three. Each further inverse step can use twice the preceding period on a shorter interval. Starting with intervals of arbitrary size gives the whole-line statement. The supplied period need not be least.

For any known positive period $p$, evolve one block with wraparound. A ring has $2^p$ states. If the white row is ever reached, it is reached by tick $2^p-1$. Otherwise a repeated state would prevent first entry. The following calculation tests all 64 words on six sites. Rotations are counted separately.

```wl
ringStep[w_] := MapThread[r30, {RotateRight[w], w, RotateLeft[w]}];
death[w_] := FirstPosition[NestList[ringStep, w, 2^Length[w] - 1],
    ConstantArray[0, Length[w]], Missing["Never"], {1}];
date[w_] := With[{q = death[w]}, If[MissingQ[q], "never", First[q] - 1]];
words = Tuples[{0, 1}, 6];
dates = date /@ words;
Grid[{{"Starting word", "First white row"},
      {"000011", date[word]}, {"010101", date[{0, 1, 0, 1, 0, 1}]},
      {"Words reaching white", Count[dates, _Integer]},
      {"Words remaining nonwhite", Count[dates, "never"]}},
     Frame -> All, Alignment -> Left]
```

Exactly 62 words die. The other two are the two checkerboards. So even knowing a period of six does not settle the question of extinction. For a specified cut, repeat the last $p$ known cells and require the result to agree with the **entire** known half. Only then does the finite calculation apply. An arbitrary finite sample cannot certify an infinite repetition.

Two periodic rows agreeing up to any cut agree everywhere. To compare them at a distant site, move west by a sufficiently large common multiple of their periods. Hence there is at most one dying completion. If two distinct completions succeed, at least one must have stripes far to the west. They share that tail with every completion. This proves the all case.

## Uncover the initial row one cell at a time

Fix the actual initial row $y$ and consider every cut $r$, including cuts arbitrarily far west. A completion that survives a new constraint was already available before it. The preceding proof gives more than monotonicity. The answer all, one or none can change in just one way (`cut_profiles`).

* A striped west gives every possible continuation at each cut.
* A globally dying row is its own unique successful completion at each cut.
* An eastern change to a dying row gives one success before the first changed cell and none from that cell onward.
* In all remaining rows no cut admits a success.

In the third case the same complete row $x$ is the unique success at every cut strictly before the first difference $d$. The last successful cut is $d-1$. This is `cutoff_iff`. The changed cells can be infinite in number. They only need to be bounded on the left.

## The date hidden in the discarded row

If $x$ is white everywhere at tick $t$, then $y$ is white sufficiently far west at that tick because the two initial rows agree through $d-1$. If $y$ were also white everywhere, it would be a second dying completion. Thus $y$ has a leftmost black cell. Conversely, while the periodic background still has a black cell, it has black cells arbitrarily far west and so does $y$.

To finish the converse, suppose a leftmost black cell appears without our knowing any background. Rewind its white western half. Each predecessor has a western half that is either white or black. Reaching tick zero with white gives the all-white background. On encountering a black western half, apply the finite black-interval ancestry bound with the eastern endpoint fixed and the western endpoint arbitrarily far away. At the initial time this gives a spatial period on a whole western half. Extend that repetition to the east. At the black date it agrees with the black half sufficiently far west. By periodicity it is then entirely black and dies one tick later.

This constructs the unique background. Consequently a loss of the last successful continuation occurs exactly when a leftmost black cell exists at some date (`moving_cut_iff`). At **each** date the edited row has such an edge exactly when the background is white everywhere (`edge_dates`). The dates include tick zero. The kit's `Rule30FiniteConfigs.periodic_column_unique` now applies after restarting at the edge date. At most one column of the edited row can be eventually periodic (`edit_jen`).

## The date is fixed, the place can vary

At tick 10 the edge in the picture stands at −5. Every other filling of sites 1, 2, 3 and so on puts it there too. Now let the first change fall on a different cell of the same background. The date is still tick 10. We take each of the six sites of a block in turn as the first changed site and find every place the edge can take on that date, over all infinite fillings further east.

One more known site determines one more diagonal of the pattern, running down and to the left, from the two diagonals before it. So for each filling we need only the last two diagonals. We merge fillings that agree on both, and stop following a filling once its new diagonal is black at tick 10. That black cell is the edge. The list of unfinished fillings becomes empty, so no place is missed.

```wl
rows = NestList[ringStep, word, 10];
known[d_, k_] := Table[{rows[[t + 1, 1 + Mod[d + k - t, 6]]]}, {t, 0, 10}];
extend[{a_, b_}, new_] := {b, FoldList[BitXor[#2[[1]], BitOr[#2[[2]], #1]] &, new,
    Transpose[{Most[a], Most[b]}]]};
places[d_] := Module[{live, open, found = {}, k = -10},
   live = extend[{known[d, -2], known[d, -1]}, {1 - rows[[1, d + 1]]}];
   While[live =!= {},
     If[Max[live[[2, 11]]] == 1, AppendTo[found, k]];
     open = Union[Pick[Transpose[Join @@ live], live[[2, 11]], 0]];
     live = If[open === {}, {}, With[{two = Transpose[Join[open, open]], n = Length[open]},
         extend[{two[[;; 11]], two[[12 ;;]]}, Join[ConstantArray[0, n], ConstantArray[1, n]]]]];
     k++];
   found];
options = Table[places[d], {d, 0, 5}];
Graphics[{Table[Text[Style[j, 10], {j, 1.2}], {j, -5, 30, 5}],
  Table[{Text[Style["site " <> ToString[d], 11], {-9.6, -1.3 d}],
    Table[{EdgeForm[GrayLevel[.55]], If[MemberQ[options[[d + 1]], j], GrayLevel[.12], GrayLevel[.94]],
      Rectangle[{j - .46, -1.3 d - .46}, {j + .46, -1.3 d + .46}]}, {j, -7, 33}],
    {FaceForm[None], EdgeForm[Directive[RGBColor[.95, .34, .06], AbsoluteThickness[2]]],
     Rectangle[{-.5, -1.3 d - .5}, {.5, -1.3 d + .5}]}}, {d, 0, 5}]},
 PlotRange -> {{-12.2, 34}, {-7.4, 2}}, ImageSize -> 720]
```

Each line names the first changed site. Black squares give all possible offsets from it at tick 10. Orange marks zero. First changes at sites 0, 1, 3 and 4 each force one place. At site 2 either of two places works. At site 5 the exact set is −1, every integer from 1 through 29, and 31 and 32. In particular the edge can appear on either side of 30 but never at 30.

## Can we stop the search without knowing the period?

Yes. Suppose we already know that the discarded row $x$ is all white by tick $t$. Let $d$ be the first changed site. The original bits from $d-2t$ through $d$ suffice to list every possible position of the edge at that tick. Only the assumption of extinction involves the rest of $x$.

By locality every position is at least $d-t$. The kit's `Rule30HealingBound.front_ge` gives a sharper western bound that can be read from the background. For the other end, we have two bounds.

* With a known spatial period $p$, the upper bound is $d+2pt$ (`edge_window`). This uses a consequence of bair82's `Rule30VacuumGapAncestry` and Lowry's periodic inversion. If two images agreed through $d+2p$, a white marker among the three output sites ending at $d$ would force period $2p$ in the edited predecessor through $d$ (`period_predecessor_finite`). Otherwise three black outputs force both predecessors to agree with themselves three sites earlier at $d$ (`black_predecessor_period_three`). Either way the supposed edit disappears. Iterating gives the bound. The checkerboard case is Cappallo's four-site bound. A checkerboard never dies, so this example concerns the motion of a first difference.
* Without a supplied period, the upper bound is $d$ at tick zero, $d+1$ at tick one and $d+6\cdot 2^{t-2}-5$ at every later tick (`edge_by_age`). These bounds need not be sharp.

Here is why the second bound works. Let the first edge be at $e$ on tick $t$. The discarded row is all black one tick earlier. On the edited row, the whites strictly west of $e$ force black through $e-2$ one tick earlier. The other possible predecessor would be white sufficiently far west and disagree with the discarded row there. For $t=1$ this already gives $e\leq d+1$. For $t\geq2$, put $P=3\cdot2^{t-2}$. The kit's black slab ancestry theorem gives period $P$ on both initial western halves through $e-2-2P+6$. If this reached $d$, both bits there would equal the same bit at $d-P$. Thus $e\leq d+2P-5$. Once the edge exists it moves one site west per tick, so the bound holds at every later tick too.

For the six-site example at tick 10 the period bound allows an offset of 120 and the second bound allows 1531. The true maximum is 32. The advantage of the second bound is that it only needs the date.

To test position $d-t$, flip the last bit of the supplied block and compute its central cell after $t$ ticks. Black ends this branch. White lets us try both values of the next initial bit. Discard the oldest bit, append the chosen bit and repeat. Each step considers the next possible edge site. Stop at the upper bound. Every initial row follows one such branch. Every accepted branch specifies a finite edit that can be filled out arbitrarily to the east. This is the equivalence `locations_iff`. The calculation above uses the same cones arranged as diagonals, merging branches with identical remaining data.

## Reverse the question

Fix a site $e$ and a tick $t$. How many different initial western half-lines through $e+t$ make the very first leftmost black cell appear at $e$ on that tick? Everything farther east is free. At tick zero there is one answer, a black cell with white everywhere to its west. At positive ticks the counts are 3, 12, 48, 192 and so on.

Read each half-line from its eastern endpoint towards the west, and move that endpoint one site west per tick. The target half-line at tick $t$ reads `1000…` in this order. It maps to itself. Every half-line has exactly four parents. Choose the parent's two easternmost bits, then each output bit determines the next parent bit uniquely because Rule 30 takes the XOR with its western parent. This is Molina's backward scan on an infinite half-line. Quint's finite cone count uses the same principle.

Exactly one of the four parents of the target is the target itself. That case would give an earlier edge. The other three give a new edge, and each earlier backward step has all four choices. An edge anywhere earlier would have persisted and moved west to this same site, so excluding the immediate predecessor suffices. Different choices give distinct initial half-lines. Thus the exact count is $3\cdot4^{t-1}$ (`first_edge_count`).

The count has a second use. Enumerate dying backgrounds, mark the first changed site, and continue each edit until its first black output at tick $t$. Count every distinct input through the last cell of that output's cone, including any final bit whose value makes no difference. Translate each edge to site zero. The discarded background and first changed site are unique, so this recovers exactly the half-lines just counted when the backgrounds first die at $t$. This provides a check that no phase or possible edit has been lost.

## Scope and verification

Condrey classified constant traces from launch for a given eastern half. Here the western half is fixed and the transient may be arbitrarily long. The kit already excludes eventual constants from any start with a leftmost black cell. We classify all starting rows, including those with infinitely many black cells to the west. These results do not rule out an eventually repeating nonconstant word at the single seed's centre.

The portal proof includes the requisite earlier lemmas from the kit with attribution. The kit version imports them. The two versions have the same fifteen claims.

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
