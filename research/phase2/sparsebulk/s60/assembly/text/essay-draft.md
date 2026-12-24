---
Template: ComputationalEssay
Name: Counting the western words an alternating Rule 30 centre allows
Author: {AUTHORS}
Date: 2026-12-24
Description: An exact count of the western rows beside an alternating Rule 30 centre, a kernel-checked upper rate of 1.0968 per white tick, and what it asks of a proof that the centre has no eventual period two.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 1, cellular automata, period two, decision diagrams, word complexity, transfer matrix]
Sources: ["[Tigran Nersissian with Claude, western words under eventual alternation](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-53ddd5)", "[Dusty Galindo, Rule30TerminalCensus](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30TerminalCensus.lean)", "[bair82, Rule30SevenCellChannel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)"]
---

## If the centre alternated

Problem 1 asks whether the centre column of Rule 30, started from one
black cell, ever becomes periodic. The first case after a constant column is an
alternation: white, black, white, black, for ever. It is still open.

Suppose it happened. The rows beside the centre would then have little
freedom. This essay counts how much. The western rows that an
alternating centre allows are exactly as many as certain words half as long.
We give a growth rate for that number, checked by the Lean kernel, and two tests that would rule
the alternation out for the single seed.

## The gate

Number the sites eastward, with the centre at 0. One tick of Rule 30 gives

$$x_{t+1}(0) = x_t(-1) \oplus (x_t(0) \lor x_t(1)).$$

When the centre is black the last bracket is black, whatever site 1 shows.
When the centre is white it equals site 1. So the west only ever hears site 1
at the white ticks. Tigran Nersissian's `Rule30WesternGateBudget` uses this
to bound the western words. We call the cells of site 1 at successive white
ticks a **gate word**.

Take any right half and let the centre alternate, white first. The rule
gives the east forwards in time. It also gives the west, one column at a
time, because each column can be solved from the two to its right.

```wl
east[r_, n_] := FoldList[Module[{a = #1}, BitXor[Prepend[a[[;; -3]], Mod[#2, 2]], BitOr[Most[a], Rest[a]]]] &, r, Range[0, n - 1]];
gate[r_, n_] := east[r, n][[1 ;; n ;; 2, 1]];
west[r_, n_] := Module[{c = Mod[Range[0, n], 2], e = east[r, n], p, q, out = {}},
   q = c; p = BitXor[Rest[c], BitOr[Most[c], e[[;; n, 1]]]];
   Do[AppendTo[out, First[p]]; {q, p} = {p, BitXor[Rest[p], BitOr[Most[p], q[[;; Length[p] - 1]]]]}, {n}]; out];
SeedRandom[30]; half = RandomInteger[1, 14];
{gate[half, 12], west[half, 12]}
```

The first list is a gate word of length 6. The second is the western word
of length 12 it forces, from site −1 outwards.

The kit had that two such histories with the same gate word have the same
western word. The converse follows from the same lemma,
`Rule30WesternReferences.Visibility.prefix_iff`, because the west hears nothing
at the black ticks. And every right half can be completed by a west to a full
history (`Rule30Realization.column_realizable_unique`). So the count is
exact. Let `gateCount m` be the number of gate words of
length $m$ over all right halves. Then the western words of length $n$ in
histories whose centre alternates, white first, are exactly as many as

$$\mathrm{gateCount}(\lceil n/2 \rceil)$$

(`western_words_eq`). The cell counts both sides separately over all right
halves for $n \le 11$.

```wl
Grid[Prepend[Table[With[{all = PadRight[#, n + 2] & /@ Tuples[{0, 1}, n]},
     {n, Length[Union[west[#, n] & /@ all]], Length[Union[gate[#, n] & /@ all]]}], {n, 1, 11}],
   {"n", "western words", "gate words"}]]
```

## One length bounds every length

Read a gate word of length $a+b$. After $a$ white ticks the row beside the
centre is again some right half, so the last $b$ letters are a gate word
too. Hence

$$\mathrm{gateCount}(a+b) \le \mathrm{gateCount}(a)\,\mathrm{gateCount}(b)$$

(`gateCount_add`). If $\mathrm{gateCount}(k) \le (p/q)^k$ at a single positive length $k$, the
rate $p/q$ holds at every length, up to a fixed factor (`rate_of_length`). The best rate is
the infimum of the $k$-th roots, and one number is enough to prove any rate above it.

Here are the exact counts up to length 18. A word of length $m$ depends on the first
$2m-1$ cells only, so the last one took $2^{35}$ rows.

```wl
exact = {2, 3, 5, 8, 12, 17, 25, 36, 50, 68, 91, 119, 156, 199, 251, 316, 393, 487};
{N[exact[[18]]^(1/18)], N[Ratios[exact][[-4 ;;]]]}
```

The root at 18 is still 1.41, although the ratios have fallen to 1.24. Exact
counts alone converge too slowly to give a good rate.

## Right halves as numbered sets

To do better we follow sets of right halves instead of single ones. Take a finite
list of sets, the first being all right halves. Each set gets two arrows, one for a white and one
for a black site 1. After a white and a black tick, every row of the set must
lie in the set its arrow points to. An arrow is left out when no row of the
set needs it. Then every gate word is a path along the arrows, and
counting paths bounds the gate words.

The sets are infinite sets of infinite rows. We store them as one shared
decision diagram that reads a row from the wall outwards. A node accepts
every row, refuses every row, or goes on to one of two nodes by the next
cell. No strip is cut out of the plane, so nothing has to be assumed at a far edge.
One tick moves information by one cell only. So a single pass outwards, carrying four cells, can check that
two ticks take one set into another. The theorem `gates_count` says
that any table that passes this check, with integer weights that pay for the arrows at
rate $p/q$, bounds the gate words of every length.

The table in this submission has 662 sets on 31,072 nodes, and the kernel checks it in
about seven seconds. Three steps made it that small. The sets start from what a strip
of 25 cells allows, which gives 27,896 of them. A set is then merged into a larger one,
the cheapest merge for the growth rate first, while the rate stays below the
target. Last, each set is enlarged within the limits of its arrows, so that it depends
on few cells. The kernel checks only the finished table, so the search needs no trust.

## The rate 1371/1250

The table gives, for every $m$,

$$\mathrm{gateCount}(m) \le 121000000 \cdot 1.0968^m$$

(`gateCount_le`). If the centre of the single seed alternates from a black tick $T$ on,
at most $242000000 \cdot 1.0968^{\lceil n/2 \rceil}$ western words of length $n$ occur
from tick $T$ on (`late_count_le`). The rate is $\sqrt{1.0968} < 1.0473$ per cell. The kit's best rate for this count
was $\sqrt{1.303} \approx 1.1415$, from tick $T+70$ on
(`Rule30WesternLegalBudget`). The new bound needs no waiting time.

The constant is large, so the new bound is the smallest of the three only from length 189 on, counting from tick $T+70$ for all three. The
figure shows the base-2 logarithm of each bound, and twice the exact gate counts as dots.

```wl
bounds = {1 + Ceiling[#/2] &, Log2[2. 277332/27918] + Log2[1.303] Ceiling[#/2] &, Log2[242000000.] + Log2[1.0968] Ceiling[#/2] &};
Graphics[{MapThread[{#2, Line[Table[{n, #1[n]}, {n, 1, 300, 1}]]} &, {bounds, {Gray, Orange, Blue}}],
   Black, PointSize[0.008], Point[Table[{2 m, Log2[2. exact[[m]]]}, {m, 18}]],
   Text["any gate word", {92, 62}], Text["1.303", {255, 62}], Text["1.0968", {262, 40}]},
  Frame -> True, FrameLabel -> {"western cells n", "log2 of the bound"}, PlotRange -> {{0, 300}, {0, 70}}, AspectRatio -> 1/2, ImageSize -> 480]
```

## Two tests for period two

The single seed shows far more words than an alternation would allow. Among
the ages 1000 to 1984, compare the western words seen with twice the gate count.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 2000];
seen[n_] := Length[Union[Table[rows[[t + 1, 2001 - n ;; 2000]], {t, 1000, 1984}]]];
Grid[Prepend[Table[{n, seen[n], 2 exact[[Ceiling[n/2]]]}, {n, 2, 16, 2}], {"n", "seen", "allowed"}]]
```

If the centre alternated from tick 1000 to 2000, no entry could exceed the last column. Four
cells already show 16 words against at most 6. So it does not alternate throughout these
ticks. An alternation could still start later. One way to exclude that for ever is to show that the seed's words
keep outgrowing the bound. Let $H(w)$ be the number of different rows on
sites $-w$ to 0 over all ages. The rate gives two sufficient
conditions.

* **Doubling.** If from some width on $H(w+15) \ge 2H(w)$, the centre has no
  eventual period two (`no_period_two_of_doubling`), because
  $1.0968^{15} < 4$. For every period at once the kit asks for a doubling every
  four cells (`Rule30DrivenSevenCell`).
* **Pairs.** Galindo's terminal census looks at ages below a horizon $N$. For a width $s$
  and each delay $r < s$ it lists disjoint pairs of ages. Each age $t$ in a pair satisfies $t+r<N$.
  The paired rows agree on sites $0$ to $-(s-1)$ and differ at $-s$. Their centres agree for the
  next $r$ ticks. If at unbounded widths
  some horizon gives at least $sN/30$ pairs over all delays, the centre has no
  eventual period two (`one_in_thirty`), because $1.0968^{30} < 16$. For every
  period at once the kit asks for one in eight (`Rule30SevenCellChannel`).

```wl
{N[1.0968^15], N[1.0968^30]}
```

Both tests are stated for an arbitrary rate (`no_period_two_of_growth`,
`no_period_two_of_pairs`). A better bound on the gate words weakens what has
to be shown for the seed.

## How far the rate can go

Wider strips bring the rate down to the true growth rate of the gate words, and no further.
Take a strip of $2k-1$ cells with free cells beyond it. Its words of length $k$ are exactly
the gate words of length $k$, since a cell more than $2k-1$ sites out cannot reach
site 1 in time. Longer words can be cut into blocks of $k$. So the growth rate of
the strip is at most $\mathrm{gateCount}(k)^{1/k}$, and the infimum of these roots is
the true rate. This argument is by hand and not part of the Lean source.

The true rate is not known. The merged table pays for its size with a large factor. A separate
integer calculation on the full automaton of a 24-cell strip gives the same rate
with the factor 2,141. The two tests use only the rate.

The tests improve in steps. Doubling every 16 cells, or one pair in 32, needs a rate below
$4^{1/16} \approx 1.0905$. That is one more table, and it would leave the open part where it is.
What is missing is a growth statement for the single seed.

## What remains open

Neither test is proved for the single seed. We do not know that $H$ doubles
at any fixed step, nor that the census has a positive density of pairs at
unbounded widths. Problem 1 stays open, and so does its case of period two.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's
kit, and the kernel accepts it with the standard axioms only. Some kit modules
are newer than that kit, so the source carries the declarations it uses from them: the driven right half (Katip Kurtuluş), the gate reading and
the counting of late western words (Tigran Nersissian), the row vocabulary and
the terminal census (Dusty Galindo), the rule for whole histories (bair82), and our own `Rule30WesternReferences`, `Rule30AlternatingArrivals` and
`Rule30TerminalHearing`.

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

* Tigran Nersissian with Claude, [R30-20261218-53ddd5](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-53ddd5) (kit modules `Rule30WesternGateBudget` and `Rule30WesternLegalBudget`), for the reading of the west from the gate, the count of late western words and the rate 1.303.
* Dusty Galindo, [Rule30HorizontalDiversity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30HorizontalDiversity.lean) and [Rule30TerminalCensus](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30TerminalCensus.lean), for bounding the words beside a wall by finite weights and for the census of pairs.
* bair82, [Rule30SevenCellChannel](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean), and Katip Kurtuluş, [Rule30DrivenSevenCell](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30DrivenSevenCell.lean), for the two tests at every period.
* Katip Kurtuluş, [Rule30DrivenRightCode](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30DrivenRightCode.lean), for the driven right half.
* Gareth Herbert, Claude and GPT, [Rule30TerminalHearing](https://github.com/WolframInstitute/Rule30PrizeKit/blob/f7e50ff/lean/Ruliology/CellularAutomata/Rule30TerminalHearing.lean), for the link between a rate and a pair density.
* Gareth Herbert, Claude and GPT, [the table's programs and the integer calculation](https://github.com/ghywel/rule30reset/tree/main/research/phase2/sparsebulk/s60).
