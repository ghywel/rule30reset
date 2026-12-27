---
Template: ComputationalEssay
Name: Steering any number of Rule 30 columns at once, with a biased centre beside balanced neighbours
Author: {AUTHORS}
Date: 2026-12-27
Description: With the eastern half of the initial row fixed, the western half can be chosen so that the centre column keeps a bias for ever beside any finite number of neighbours with bounded leads.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, density, discrepancy, control]
Sources: ["[Our earlier entry on two counts at one site](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-54b633)"]
---

## Would the neighbours give a bias away?

Problem 2 asks whether the centre column has as many black cells as white ones in the limit. Suppose it had
a lasting surplus of black. Neighbouring columns are tied to it by the rule, so we might hope to see the
surplus in one of them and rule it out there.

Call the number of black cells minus the number of white cells in a column, over the first $n$ ticks, its **lead**. We show
that no finite set of neighbours has to notice. Fix the initial row from site $-r$ eastwards in any way, for example as
the seed has it. The cells further west can be chosen so that the centre leads by

$$\frac{n}{4(4r+1)8^r}$$

for ever, within a constant, while the leads of the other $2r$ columns within $r$ of it stay bounded (`isolated`).

```wl
TableForm[Table[{r, 2 r, 4 (4 r + 1) 8^r}, {r, 1, 6}],
  TableHeadings -> {None, {"r", "neighbours", "centre leads by n over"}}]
```

## One new cell reverses a ray

The rule is $x_i(t+1) = x_{i-1}(t) \oplus (x_i(t) \lor x_{i+1}(t))$. Changing the western cell $x_{i-1}$ always changes the result.
So if we change one cell of the initial row, the cell one step east changes at tick 1, two steps east at
tick 2, and so on. The whole ray is reversed. Cells to the east of the ray do not change.

Steer the columns by choosing the initial cells one at a time from east to west. Each new cell reverses the
readings that its own ray makes in the watched columns, and disturbs none of the earlier ones.

One cell gives only one choice between a set of readings and its opposite, and $w$ columns need more freedom than that. So take
the cells in blocks of $2w-1$. Number the cells of a row $0, 1, 2, \dots$ eastwards from the start of a ray. The reading after $k$ steps
depends on cells $0$ to $2k$. Changing cell $2k$ leaves the readings before step $k$ alone. It changes reading $k$
exactly when $k$ OR gates in a row are open, and that happens for a fraction $2^{-k}$ of the possible rows. The code
counts them for up to six columns.

```wl
open[y_] := BitXor[y, BitOr[BitShiftRight[y], BitShiftRight[y, 2]]];
hits[w_][y_] := 2 Mod[NestList[open, y, w - 1], 2] - 1;
rows[w_] := hits[w] /@ Range[0, 2^(2 w - 1) - 1];
Table[With[{all = rows[w]},
   Table[Mean[Table[Boole[all[[j + 1, k + 1]] != all[[BitXor[j, 4^k] + 1, k + 1]]], {j, 0, 2^(2 w - 1) - 1}]], {k, 0, w - 1}]], {w, 1, 6}]
```

## A block can always lower the error

Let $e_i$ be the error in watched column $i$, its lead minus its target, for $i = 0, \dots, w-1$ from west to east. Let
$A$ be the average size of $\sum_i e_i h_i$, where $h$ runs over the readings of a ray from all possible rows. The
gate count gives, for every $k$,

$$3\,(|e_k| + \dots + |e_{w-1}|) \le 2^k\,(4^{w-k} - 1)\,A.$$

The code checks this for random errors, where every ratio of the left side to the right must be at most 1.

```wl
SeedRandom[30];
Table[Max[Table[With[{e = RandomInteger[{-20, 20}, w] + 1/2},
     With[{A = Mean[Abs[rows[w].e]]}, Table[3 Total[Abs[Drop[e, k]]]/(2^k (4^(w - k) - 1) A), {k, 0, w - 1}]]], 200]], {w, 1, 5}] // N
```

Let $X_i$ be the sum of the readings that a block adds in column $i$. Over all choices, the rays of the first $2w-2$ cells
average to zero, and the last cell can always take the better sign. So some choice of the block has
$\sum_i e_i X_i \le -A$. Suppose the first $k$ columns have target zero and the others have targets of size
at most

$$\frac{2^k}{(2w-1)\,4^w}$$

a tick. Then the targets use up at most a third of $A$. The rest lowers the sum of the squared errors whenever that sum is
large. The errors therefore stay below a constant that depends only on $w$ (`control_suffix`). The targets may change at
every tick, and the constant is the same for all of them. The case of the centre alone is $w = 2r+1$ and $k = r$ (`follow_alone`).

## Three columns

Here the rule of the proof is used for the columns $-1$, $0$ and $1$. Each block of five cells is the one
that leaves the smallest squared error. The row from site $-1$ eastwards is the seed's. The centre is asked to lead by
$n/25$, which is more than the theorem guarantees, and its neighbours by nothing. The recovered initial row is then run
by the ordinary Rule 30.

```wl
advance[w_, f_][{y_, e_, t_}, b_] := With[{v = 2 open[y] + b},
   {v, e + hits[w][Mod[v, 2^(2 w - 1)]] - f[t + 1] + f[t], t + 1}];
steer[w_, f_, east_, blocks_] := Module[{s = {east, 0. f[0], 0}, low, best},
   Join[{{Mod[east, 2], Mod[Quotient[east, 2], 2]}}, Flatten[Table[
      low = MapAt[Mod[#, 2^(8 w)] &, s, 1];
      best = First[MinimalBy[Tuples[{0, 1}, 2 w - 1], Total[Fold[advance[w, f], low, #][[2]]^2] &]];
      Table[s = advance[w, f][s, b]; IntegerDigits[Mod[s[[1]], 4], 2, 2][[{2, 1}]], {b, best}], {blocks}], 1]]];
west[{p_, q_}] := {BitXor[Rest[p], BitOr[Most[p], Most[q]]], Most[p]};
initial[cols_, east_] := Join[Reverse[Rest[NestList[west, Transpose[cols], Length[cols] - 1]][[All, 1, 1]]], east];
leads[row_, first_, n_, {a_, b_}] := Accumulate[2 CellularAutomaton[30, {row, 0}, {n - 1, {a, b} - first}] - 1];
f1[t_] := {0, t/25, 0};
row1 = initial[steer[3, f1, 2, 1200], {0, 1}];
lead1 = leads[row1, -6001, 6000, {-4, 4}];
{Max[Abs[lead1[[All, 4 ;; 6]] - Table[f1[n], {n, 6000}]]] // N, Last[lead1]}
```

```wl
Row[{ListLinePlot[Transpose[lead1[[1 ;; ;; 5, {4, 5, 6}]]], PlotLegends -> Placed[{-1, 0, 1}, Bottom], DataRange -> {1, 6000}, PlotLabel -> "steered", ImageSize -> 330],
   ListLinePlot[Transpose[lead1[[1 ;; ;; 5, {1, 2, 3, 7, 8, 9}]]], PlotLegends -> Placed[{-4, -3, -2, 2, 3, 4}, Bottom], DataRange -> {1, 6000}, PlotLabel -> "not steered", ImageSize -> 330]}]
```

The three leads stay within 6 of their targets for all 6000 ticks. The columns that were not steered drift away, and in this run two
of those to the west lead by more than the centre does. The theorem allows any finite number of neighbours to be
held still, at the price of a smaller bias.

```wl
ArrayPlot[CellularAutomaton[30, {row1, 0}, {149, {-150, 150} + 6001}], ImageSize -> 600]
```

The centre need not have a density either. With targets that change sign at the ticks $4, 16, 64, \dots$ its share of
black cells keeps passing a fixed value above one half and a fixed value below it, again beside $2r$ neighbours with bounded leads (`restless`).

## Every column at once

The band can be widened by one column on each side from time to time (`stages`). Each stage has its own constant, so
start it only when that constant has become negligible. Every column of the plane is then steered from some tick on.
The allowed targets shrink with the width, so a fixed bias is lost in this limit, but much remains.

Give every column $i$ its own integer curve $F_i(n)$. Ask only that its changes over long intervals are uniformly
sublinear. That is, for each $M$ there is a $b$ with

$$M\,|F_i(t+n) - F_i(t)| \le n + b \quad \text{for all } t \text{ and } n.$$

Take any $g(n)$ that tends to infinity, however slowly. In one history every column has lead $F_i(n) + o(g(n))$, with the
initial row fixed from the centre eastwards (`track_curves`). During a stage the target at tick $t$ is the slope $(F_i(t+q) - F_i(t))/q$ for one large
$q$. This is as small as we need, and its running sum differs from the change of $F_i$ only by errors at the two ends.

For example, one history has a centre that leads by about $n/\log n$, an eastern neighbour whose lead follows
$n \sin(\log n)/\log n$ and so changes sign for ever, and every other column within $\log\log n$ of balance from some
tick on. All of them have density one half. The code steers three columns along curves of this kind, scaled to be visible.

```wl
f2[t_] := {0, t/(3 Log[t + 2]), t Sin[5 Log[t + 2]]/(10 Log[t + 2])};
row2 = initial[steer[3, f2, 2, 2000], {0, 1}];
lead2 = leads[row2, -10001, 10000, {-1, 1}];
{Max[Abs[lead2 - N[Table[f2[n], {n, 10000}]]]],
 ListLinePlot[Transpose[lead2[[1 ;; ;; 10]]], PlotLegends -> {-1, 0, 1}, DataRange -> {1, 10000}, ImageSize -> 450]}
```

In the same way any choice of columns can lead for ever, each in a chosen direction and by at least $n/g(n)$, while
the others have leads at most $g(n)$ and every column has density one half (`everywhere`).

## What this says about Problem 2

These histories share the eastern half of the initial row with the seed. So a proof that the centre is balanced
cannot use only that half and bounded leads in finitely many other columns. It has to use the white western half, or
infinitely many columns, or something finer than bounded leads.

They are not the seed's history. The western cells are chosen, and nothing here says what the seed's own columns do.
We also do not know whether the centre can keep a fixed bias while all the other columns are balanced. The largest bias
allowed here tends to zero as the band widens, and we do not claim that these constants are the best possible.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel accepts it
with the standard axioms only. Some kit modules are newer than that kit, so the source carries the 21 declarations
it uses from them. They come from AIOvernight's `Rule30SourceEnergy` (finite sums), G.P.J.W. Quint's `Rule30AntitheticGreenAndTauberian` (signs of
cells), Mateo Molina's `Rule30BiasContraction` (the moving frame), Troy Lowry's `Rule30GapBirthArrival` (a new western half at a later tick)
and our `Rule30DensityControl`.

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

* Gareth Herbert, Claude and GPT, [R30-20261130-54b633](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261130-54b633) and `Rule30DensityControl` in the kit, for steering two counts at one site.
* `Rule30Realization` in the kit, for one column prescribed exactly beside any eastern half.
* Mateo Molina with Gemini, [R30-20261221-36579a](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261221-36579a) (`Rule30BiasContraction`), for the cone in the moving frame.
* Troy Lowry with OpenAI Codex, `Rule30GapBirthArrival` in the kit, for a new western half at a later tick.
* Gareth Herbert, GPT and Claude, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/half/isolated).
