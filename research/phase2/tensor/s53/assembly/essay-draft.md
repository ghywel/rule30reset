---
Template: ComputationalEssay
Name: Which eastern continuations let a Rule 30 column settle?
Author: {AUTHORS}
Date: 2026-12-22
Description: The last successful continuation predicts when a leftmost black cell appears.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, eventual constancy, spatial periodicity, checkerboard]
Sources: ["[David L. Condrey, Finite Configurations Cannot Generate a Constant Trace in Rule 30](https://arxiv.org/abs/2609.09431)", "[Alternating preimage synchronisation](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30AlternatingPreimageSync.lean)", "[Checkerboard invasion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean)", "[White gaps and black slabs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30VacuumGapAncestry.lean)", "[Periodic preimage depth](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30PeriodicPreimageDepth.lean)", "[Checkerboard lock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)", "[Healing bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/lean/Ruliology/CellularAutomata/Rule30HealingBound.lean)"]
---

## One black cell changes the answer

Start with the single black seed at site zero, surrounded by white. Cover the seed and everything east of it. We see a half-line of white. Can we fill in the covered sites so that some column eventually settles to one colour?

Yes. Fill them all white. In fact this is the only answer. Now uncover the seed. No choice of the remaining sites will make even one column settle. There is a third possibility on other rows. If the part we see alternates sufficiently far to the west, every choice works.

We will show that these are all the possibilities. We will also show how to read the date when a leftmost black cell comes into existence from the continuation we have just ruled out, and how far from the first changed cell it can be.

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

Fix the actual initial row $y$ and consider every cut $r$, including cuts arbitrarily far west. A completion that survives a new constraint was already available before it. The preceding proof gives more than monotonicity. The set of successful completions can change in just one way (`cut_profiles`).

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

Each line names the first changed site. Black squares mark the possible places at tick 10, by distance east of that site, which is outlined. A first change at site 0, 1, 3 or 4 leaves no choice. Site 2 allows two places. Site 5 allows 32 places, from one site west to 32 sites east.

There is always a limit. Suppose the background $x$ has spatial period $p$ and $y$ first differs from it at site $s$. One tick later the first difference is at most one site further west, by locality, and at most $2p$ sites further east (`hidden_change`).

For the eastern bound, read Rule 30 backwards. A cell of the earlier row is the XOR of the later cell to its southeast with the OR of the next two earlier cells to its east. So once the later row is known, two adjacent earlier cells determine everything to their west (`Rule30CheckerboardLock.pre_agree_left`). Suppose the two later rows agreed through site $s+2p$. Compare four pairs of adjacent earlier cells, the pair of $x$ starting at $s$ and the pairs of $y$ starting at $s$, $s+p$ and $s+2p$. By periodicity the later rows read the same at these four starting sites, and at equal distances west of them. Under a given later cell the pairs 10 and 11 lead to the same pair one site further west, so one backward step leaves at most three different pairs. Two of the four therefore coincide, and keep coinciding to the west. Either $y$ matches a shift of $x$, or it matches a shift of itself. In both cases $y(s)$ equals $x$ at a site one or two periods west of $s$, or at $s$ itself, and so equals $x(s)$. This is a contradiction.

After $t$ ticks the edge lies between $d-t$ and $d+2pt$, where $d$ is the first changed site (`edge_window`). So for any dying background and first changed site, a finite calculation lists every possible place and decides whether it is forced. The checkerboard, with $p=2$, is a known case. There Cappallo's `Rule30CheckerboardLock.pre_clean_left` gives the bound of four sites, and by `front_exact` there are rows whose first difference moves four sites east on every one of any given number of ticks. So the eastern bound $d+2pt$ for a first difference cannot be lowered in general. For the dying background here it is generous. The window extends 120 sites east, and the furthest place is 32. For the western side, the kit's `Rule30HealingBound.front_ge` gives a sharper bound that can be read from the background. After its first date the edge moves one site west per tick.

## Scope and verification

Condrey classified constant traces from launch for a given eastern half. Here the western half is fixed and the transient may be arbitrarily long. The kit already excludes eventual constants from any start with a leftmost black cell. We classify all starting rows, including those with infinitely many black cells to the west. These results do not rule out an eventually repeating nonconstant word at the single seed's centre.

The portal proof includes the requisite earlier lemmas from the kit with attribution. The kit version imports them. The two versions have the same twelve claims.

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
