---
Template: ComputationalEssay
Name: Period doublings cut the settled left side of Rule 30 out of every column's balance
Author: {AUTHORS}
Date: 2026-12-24
Description: The settled western diagonals of Rule 30 add a drift to a column's signed count that is fixed by two alternating sums, and that drift is zero at every period doubling with an even clock.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, left diagonals, period doubling, density]
Sources: ["[G. P. J. W. Quint and Gemini, Additive Null Green's Functions, Western-Cone Defect Equivalences, and Tauberian Moment-Ray Laws](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)", "[G. P. J. W. Quint and Gemini, Left-Diagonal Anti-Periodicity](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-5da074)", "[Rule30RootedWhiteReturns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean)", "[Eric S. Rowland, Local Nested Structure in Rule 30](https://www.complex-systems.com/abstracts/v16_i03_a04/)"]
---

## A left side full of bias, and a centre that shows none

Start Rule 30 from one black cell and follow the picture's left edge.
Number the cells of each row eastward from the edge, starting at 0. Cell
number $j$ of every row together form a moving diagonal, which we call
wheel $j$ because it soon repeats. Many wheels are heavily biased. Wheel 7
settles to white for good, and wheel 9 to black.

The centre column reads wheel $t$ at tick $t$, and each of those cells is
built from the wheels to its west. Counts of the column show no lasting
excess of either colour, though nobody has proved that there is none. That
is Problem 2. So where does the bias of the settled wheels go?

This essay computes it exactly. Most of it cancels by itself. What
survives is one number for each pair of neighbouring wheels, and that
number is zero wherever the period doubles.

```wl
rows = CellularAutomaton[30, {{1}, 0}, 700];
wheel[j_, t_] := rows[[t + 1, 701 - t + j]];
Column[Table[Row[{"wheel ", j, "  ", Row[Table[wheel[j, t], {t, 600, 631}]]}], {j, 6, 11}]]
```

## A signed count along a ray

Write $\sigma = +1$ for black and $\sigma = -1$ for white. One tick of
Rule 30 satisfies

$$\sigma(t+1,p) + \sigma(t,p-1) = 2\,d(t,p),$$

where $d$ is $+1$ if row $t$ reads `100` around site $p$, $-1$ if it reads
`000`, and $0$ otherwise. All eight neighbourhoods are checked at once.
Quint and Gemini proved this identity and applied it repeatedly along a
backward ray. After $m$ steps down and west,

$$\sigma(t,p) = (-1)^m\,\sigma(t-m,p-m) + 2\sum_{i<m} (-1)^i\, d(t-1-i,\,p-i).$$

They ran the ray out of the picture, where every cell is white. We stop it
earlier. Each step moves two wheels west, so a ray from the centre at tick
$t$ meets wheel $J$ or wheel $J+1$, whichever has the parity of $t$, after
$\lfloor (t-J)/2 \rfloor$ steps. The sum then holds exactly the count on
wheels after $J$. The one cell left over is the total contribution of all
the wheels up to $J$.

At tick 12 with $J = 7$ the ray takes two steps. It counts $d$ at tick 11
on wheel 11 and at tick 10 on wheel 9, and stops on wheel 8 at tick 10.

```wl
s[t_, p_] := 2 rows[[t + 1, 701 + p]] - 1;
d[t_, p_] := With[{w = rows[[t + 1, 700 + p ;; 702 + p]]}, Boole[w == {1, 0, 0}] - Boole[w == {0, 0, 0}]];
ray[t_, m_] := Sum[(-1)^i d[t - 1 - i, -i], {i, 0, m - 1}];
steps[cut_, t_] := Max[0, Floor[(t - cut)/2]];
{s[12, 0], (-1)^2 s[10, -2] + 2 ray[12, 2], steps[7, 12]}
```

## The drift of a cut

Add this over many ticks. Successive even ticks stop on the same wheel at
successive times, and the sign $(-1)^m$ flips each time. So the wheel
enters through its **alternating sum**

$$A_j = \sum_{\tau=S}^{S+P-1} (-1)^\tau\, w_j(\tau),$$

taken over one period $P$. We take $P$ even so that the signs repeat too.
A wheel of one solid colour has $A_j = 0$, however biased it is. That is
where the bias goes: a constant colour is counted with a plus and a minus
in turn. Only a pattern that keeps step with the alternation survives.

Call what the wheels up to $J$ leave of the column its *rest*. The theorem
`prefix_drift` says that in the centre column every $2P$ ticks add exactly

$$(-1)^J\,(A_J - A_{J+1})$$

to the rest, from an explicit tick onward. The same holds in every column
of every row in which these two wheels repeat, with the sign fixed by
$J$ and the column's distance from the edge. By `rest_bounded_iff` the rest
is bounded exactly when $A_J = A_{J+1}$.

Here is the rest gained per tick for the first cuts of the single seed.

| Cut | 0, 1 | 2, 3, 4 | 5 | 6 | 7, 8, 9 | 10 | 11, 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|
| Rest per tick | 0 | 1/2 | 0 | −1/2 | 0 | −1/4 | −1/2 | −1/4 | 0 |

A cut at wheel 2 leaves half a unit at every tick. The wheels after it must
supply the opposite if the centre is balanced. The law was compared with
directly summed charges at all 401 cuts from 0 to 400 and agrees exactly.

```wl
rest[cut_, t_] := s[t, 0] - 2 ray[t, steps[cut, t]];
alt[j_] := Sum[(-1)^t s[t, j - t], {t, 200, 207}];
Table[{cut, Sum[rest[cut, t], {t, 200, 215}], (-1)^cut (alt[cut] - alt[cut + 1])}, {cut, 0, 14}] // Grid
```

## Three balanced cuts at every doubling

The zeros at 7, 8 and 9 are no accident, and neither are those at 28, 29
and 30 or at 399, 400 and 401. Suppose wheel $J$ settles to white, and
wheel $J+1$ then changes colour every $p$ ticks. This is how the period
of the left side doubles, as Rowland described. Three things follow.

* Wheel $J$ is constant, so $A_J = 0$.
* Wheel $J+1$ reverses after $p$ ticks. If $p$ is even the signs do not, so
  the two halves of its double period cancel and $A_{J+1} = 0$.
* The rule now makes wheel $J+2$ black for good, and wheel $J+3$ the
  opposite colour to wheel $J+1$ one tick earlier. Both sums are zero again.

So the cuts at $J$, $J+1$ and $J+2$ are all balanced. The theorem
`doubling_window` gives more than a zero average: over *every* later
window, of any length and in any column, the rest is at most $p+1$. In
direct simulation the largest rest is exactly 3 at the doubling with
$p = 2$ and exactly 5 at the one with $p = 4$, in each of seven columns
tried, so the bound cannot be lowered in general. At $p = 8$ it is 5
against a bound of 9.

The clock must be even. The first doubling of the single seed is at wheel
2 with $p = 1$, and there the rest grows by half a unit per tick.

```wl
spread[cut_, a_] := With[{acc = Accumulate[Prepend[Table[rest[cut, t], {t, a, 699}], 0]]}, Max[acc] - Min[acc]];
{Table[spread[c, 30], {c, 7, 9}], Table[spread[c, 110], {c, 28, 30}], spread[2, 20]}
```

## Beyond any depth

Every row with a leftmost black cell has doublings at even clocks beyond
any wheel. The reason is a counting argument in the kit: a settled strip
can be run backwards from two neighbouring wheels, so only finitely many
wheels can share one period. The first wheel to break a period comes
straight after a white one.

Hence `balance_beyond`. For any such row and any depth there is a deeper
cut that works for all columns at once, and each column has density one
half exactly when its signed count beyond the cut is $o(n)$. For the
centre column of the single seed that is Problem 2
(`problem2_iff_beyond`). The cut can also grow with $n$ without limit
(`balance_growing`). The proof gives no useful rate for that growth.

## What this does not show

The equivalences move the question. They do not answer it. The count
beyond the cut has no bound here, and by the identity above it equals half
the column's own balance up to a bounded error. What is gained is a
location. No bias of the centre can come from the settled western wheels,
taken as a block up to a doubling, and any proof of Problem 2 along these
rays has to control the unsettled interior.

A cut between doublings usually does drift, so its block of wheels cannot
simply be dropped. At 306 of the first 401 cuts the drift is not zero.

## Checked statements

The Lean module compiles against the verifier's kit and uses the standard
axioms only. It carries unchanged the counting lemma it needs from
`Rule30RootedWhiteReturns`, which is newer than that kit.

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

* G. P. J. W. Quint and Gemini, [Additive Null Green's Functions, Western-Cone Defect Equivalences, and Tauberian Moment-Ray Laws for Rule 30 Problem 2](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4), for the signed identity, its iteration along a ray and the uncut equivalence.
* G. P. J. W. Quint and Gemini, [Left-Diagonal Anti-Periodicity and Unbounded Asymptotic Density-1/2 Diagonals](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261101-5da074) (kit module `Rule30LeftAntiPeriod`), for the period or colour-reversal alternative after a white diagonal.
* [Rule30RootedWhiteReturns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30RootedWhiteReturns.lean), for the escape from any fixed clock and the black diagonal two after a white one.
* Troy Lowry, [Rule30AgedLeftDiagonals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ef77d0f/lean/Ruliology/CellularAutomata/Rule30AgedLeftDiagonals.lean), for the recurrence and its clocks on every row.
* Eric S. Rowland, [Local Nested Structure in Rule 30](https://www.complex-systems.com/abstracts/v16_i03_a04/), Complex Systems 16 (2006), for the doubling of the left diagonals' periods.
