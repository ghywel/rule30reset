---
Template: ComputationalEssay
Name: What a western cut of Rule 30 leaves of periodic balances and lag-two products
Author: {AUTHORS}
Date: 2026-12-25
Description: Weighted Rule 30 ray sums at western doubling cuts, frozen classes modulo four, and exact signed drift for pairs of rays two diagonals apart.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 2, cellular automata, residue classes, alternating balance, lag-two correlation, backward rays, period doubling]
Sources: ["[David Condrey, doublings of the seed at every clock](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3)", "[G.P.J.W. Quint, Rule30AntitheticGreenAndTauberian](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4)", "[Gareth Herbert, Claude, GPT and Gemini, Rule30WesternCut](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325)"]
---

## A cell and its western cut

Write black as $+1$ and white as $-1$, and let $s(t,x)$ be the spin of the
cell at tick $t$ and site $x$. One tick of Rule 30 gives

$$s(t+1,x) = s(t,x-1) \cdot (-1)^{[\,\text{site } x \text{ or } x+1 \text{ black at } t\,]}.$$

So a cell copies its left input, reversed where the OR gate of the other two
inputs fires. Following a cell back along its left inputs, one tick and one site
west at a time, writes it as a signed reading of the cell where the ray stops,
plus twice a signed count of the gates on the way (`Rule30AntitheticGreenAndTauberian`).

Number the moving diagonals from the left edge of the row as **wheels**. When
the row has a leftmost black cell, the wheels settle to periodic words.
`Rule30WesternCut` stops the ray at wheel $J$ or $J+1$, whichever it meets first.
The count uses gates after the cut. Its signs can depend on the landing wheel.
The **rest** is what the cut leaves of the cell. A **doubling** at clock $p$ is a wheel $J$ settled to white
while wheel $J+1$ is complemented every $p$ ticks. At a doubling with an even clock,
the sum of the rests has magnitude at most $p+1$ over every late window. So a column has
density one half exactly when the count after the cut is $o(n)$. David Condrey
showed that the single seed has a doubling at every positive clock. Here this is
proved for every row with a leftmost black cell (`Rule30WesternCut.exists_clock`).

On the single seed, wheels 7, 28 and 399 are doublings with clocks 2, 4 and 8.
The cell lists the colours of wheel $J$ from tick 1420 and the values of
$w_{J+1}(t) + w_{J+1}(t+p)$, which are all 1.

```wl
T = 2600; rows = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := rows[[t + 1, x + T + 1]];
spin[b_] := 2 b - 1;
wheel[j_, t_] := cell[t, j - t];
cuts = {{7, 2}, {28, 4}, {399, 8}};
Table[With[{j = c[[1]], p = c[[2]]}, {j, p, Union[Table[wheel[j, t], {t, 1420, 2600}]],
   Union[Table[wheel[j + 1, t] + wheel[j + 1, t + p], {t, 1420, 2590}]]}], {c, cuts}]
```

## Periodic weights

Weight each tick by a fixed periodic integer sequence $\chi$, for instance $(-1)^t$ or
the indicator of a residue class. Does the cut still leave a bounded amount?

On the landings on the white wheel the rest is the alternating sign of the number
of steps, which goes round $-1, +1$ every four ticks. On the other landings it
is that sign times the spin of wheel $J+1$, which reverses every $2p$ ticks.
If $\chi$ has a period $T$ with $T \equiv 2 \pmod 4$, the first branch changes sign
after $T$ ticks and the second after $Tp$ ticks. A sequence that changes sign after
a fixed shift has bounded window sums. Every period not divisible by four has a
multiple of this kind. So for every weight of size at most $B$ whose period $M$ is not
divisible by four, the cuts at $J$, $J+1$ and $J+2$ of a doubling leave at most
$2M(p+1)B$ of the weighted rests over every late window of every column
(`weighted_window`). Hence the weighted balance of a column is $o(n)$ exactly when
the weighted count after the cut is (`weighted_balance_iff`).

Modulo four this fails. A wheel of one colour fixes the rest on its landings: it is
that colour on one class of ticks modulo four and the opposite on the other class
of the same parity (`rest_frozen`). On either class, let the fixed rest be $\rho$. The eastern count is zero if the
cell spin is $\rho$ and $-\rho$ otherwise. A balanced class therefore needs a count
of mean $-\rho/2$ per selected tick.

The cell computes the rest from where the ray lands. It sums the rest over each residue class modulo $M$
in the 1000 ticks from 1500, and the alternating sum, at the three cuts.

```wl
rest[j_, t_] := With[{m = Floor[(t - j)/2]}, (-1)^m spin[cell[t - m, -m]]];
ticks = Range[1500, 2499];
classSums[j_, M_] := Table[Total[rest[j, #] & /@ Select[ticks, Mod[#, M] == r &]], {r, 0, M - 1}];
Grid[Prepend[Table[{M, Sequence @@ (classSums[#[[1]], M] & /@ cuts)}, {M, {2, 3, 4, 5, 6}}],
  {"M", "cut 7", "cut 28", "cut 399"}]]
```

```wl
Table[Total[(-1)^# rest[c[[1]], #] & /@ ticks], {c, cuts}]
```

Every sum is small except modulo four, where two classes carry $\pm 250$, one
per tick. The classes move with the parity of $J$. For the centre to have density
one half on those classes, the count after the cut must make up exactly that.

## Two cells, two rays

Take two cells instead of one, and follow both rays back together. The product of the
two spins reverses at a step exactly when one of the two OR gates fires and the
other does not. So the product is the product where the rays land, plus twice
a signed count with steps in $\{-1, 0, 1\}$ (`pair_step`, `pair_ray`).

The pair studied here is $(t, c)$ and $(t+d+1, c+1-d)$. Their rays move
together, two diagonals apart. For $d = 1$ this is the same column two ticks
apart: lag two in time.

## Cutting a pair at a doubling

`Rule30WesternCut` showed that after a doubling the wheel after next is black,
and wheel $J+3$ is the complement of wheel $J+1$ one tick later. Cut both rays
where the first meets wheel $J$ or $J+1$, and keep the count of the steps after the
cut. Call it the **charge**. The second ray lands two wheels further on.

* Landing on wheel $J$, the first ray reads white and the second the black wheel $J+2$. The landing product is $-1$.
* If the first ray lands on wheel $J+1$ at tick $u$, the second lands on wheel
  $J+3$ at $u+d+1$. It reads the complement of wheel $J+1$ at $u+d$. The landing
  product is $+1$ when the two readings of wheel $J+1$ at $u$ and $u+d$ differ,
  and $-1$ when they agree.

That is `boundary_reading`. A wheel that is complemented every $p$ ticks
changes an odd number of times in every $p$ ticks. More generally, over $p$ ticks, the places where it
differs from itself $d$ ticks later number $d$ modulo 2 (`shift_count`). The two
parities of $t$ take turns, so every late $2p$ ticks see each of the $p$ phases
once. Hence

$$\sum_{2p \text{ ticks}} \bigl(s(t,c)\,s(t+d+1,c+1-d) - 2\,\mathrm{charge}_J(t)\bigr) = 2b - 2p,$$

with the same $b$ for every late window and every column, and $b \equiv d \pmod 2$
(`block_sum`). The per-tick mean of what the cut leaves is $-1 + b/p$. At $d=p$
all $p$ comparisons disagree, giving mean zero. For temporal lag two ($d=1$)
and even $p$, the odd count $b$ is at most $p-1$, so the mean is at most $-1/p$.
For $d = 1$ the rule at the white wheel shows that wheel $J+1$
changes exactly when wheel $J-1$ is black, so $b$ is the number of black ticks of
wheel $J-1$ per period.

The cell follows both rays step by step on the seed, for the column 0 and
$d = 1$. It sums over every window of $2p$ ticks in the 64 ticks from 1500, and
counts the black ticks of wheel $J-1$ in one period.

```wl
charge[j_, t_] := -Sum[With[{u = t - 1 - i},
    If[Max[cell[u, -i], cell[u, 1 - i]] != Max[cell[u + 2, -i], cell[u + 2, 1 - i]],
     spin[cell[u, -i - 1]] spin[cell[u + 2, -i - 1]], 0]], {i, 0, Floor[(t - j)/2] - 1}];
pairTicks = Range[1500, 1563];
ch = Association[Table[c[[1]] -> (charge[c[[1]], #] & /@ pairTicks), {c, cuts}]];
prod = spin[cell[#, 0]] spin[cell[# + 2, 0]] & /@ pairTicks;
Table[With[{j = c[[1]], p = c[[2]]}, {j, p, Count[Table[wheel[j - 1, t], {t, 1500, 1499 + p}], 1],
   Union[Table[Total[(prod - 2 ch[j])[[a ;; a + 2 p - 1]]], {a, 1, 65 - 2 p}]]}], {c, cuts}]
```

The sums are $2 - 4$, $6 - 8$ and $6 - 16$, as the black counts 1, 3 and 3 say.

## Two cuts

Subtract the charges at two cuts $j$ and $k$ with clocks $p$ and $q$. The
observed product cancels, and what is left is the **strip** between the cuts.
By the reading above it is the difference of the two landing terms, tick by tick
(`strip_tick`). Over a common multiple $n = pv = qw$ of the clocks, every late
window of $2n$ ticks has a strip sum of parity $(w - v)\,d$ (`strip_parity`). If
$p$ divides $q$, the strip repeats every $2q$ ticks, and so it sums to the same
integer over every late window of $2q$ ticks. When $d$ is odd and $q/p$ is even,
that integer is odd (`strip_drift`):

$$\sum_{2q \text{ ticks}} \bigl(\mathrm{charge}_j - \mathrm{charge}_k\bigr) = b_k - \tfrac{q}{p}\, b_j,$$

an odd number minus an even one. Every row with a leftmost black cell has such
cuts at every clock and every even multiple of it, in every column (`strips_exist`).
On the seed, for each pair of the three cuts:

```wl
Table[With[{j = c[[1, 1]], k = c[[2, 1]], q = c[[2, 2]]},
  {j, k, 2 q, Union[Table[Total[(ch[j] - ch[k])[[a ;; a + 2 q - 1]]], {a, 1, 65 - 2 q}]]}], {c, Subsets[cuts, {2}]}]
```

So the strip from 7 to 28 gains 1 every 8 ticks, from 7 to 399 loses 1 every 16
ticks, and from 28 to 399 loses 3 every 16 ticks. The magnitude of the slope is at
least $1/(2q)$. Between two doublings, `Rule30WesternCut` showed that the strip of
one-cell charges stays bounded. For lag two it grows linearly. So no single centring
term can make the lag-two charges after both cuts $o(n)$.

## What is not claimed

Each identity here writes a statistic of a column as an exactly known western part
plus a count after the cut. The results say which periodic balances the west cannot
bias, which residue classes it fixes, and what it leaves of a lag-two product. They
say nothing about the count after the cut. No density, correlation or period of the
centre column is claimed, and Problems 1 and 2 remain open. The odd number of changes
of an antiperiodic wheel is classical (the doubling criterion of
`Rule30RightEdgeDoublingParity`).

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit,
and the kernel accepts it with the standard axioms only. Some kit modules are newer
than that kit, so the source carries the declarations it uses from them: the spins
and the ray identity of `Rule30AntitheticGreenAndTauberian` (G.P.J.W. Quint), the
indicator of `Rule30SourceObservables` (David Condrey), our `Rule30RootedWhiteReturns`,
the law after a white wheel from `Rule30LeftAntiPeriod`, and our `Rule30WesternCut`.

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

* David Condrey with OpenAI Codex, [R30-20261206-0307c3](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-0307c3), for doublings of the single seed at every clock and the relative gate parities.
* G.P.J.W. Quint with Gemini, [R30-20261208-d68be4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-d68be4) (`Rule30AntitheticGreenAndTauberian`), for the one-ray identity.
* Mateo Molina with GPT and Gemini, [R30-20261206-ddd65d](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261206-ddd65d) (`Rule30RightEdgeDoublingParity`), for the parity criterion of a doubling.
* Gareth Herbert, Claude, GPT and Gemini, [R30-20261224-d3b325](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-d3b325) (`Rule30WesternCut`), for cuts at doublings.
* Gareth Herbert, Claude and GPT, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/nyquist).
