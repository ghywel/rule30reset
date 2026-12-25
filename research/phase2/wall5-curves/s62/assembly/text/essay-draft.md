---
Template: ComputationalEssay
Name: A Rule 30 curve at logarithmic depth encodes the centre column and needs order ℓ log ℓ steps at every scale
Author: {AUTHORS}
Date: 2026-12-25
Description: Two single-seed Rule 30 curves at depth bitLen n from the light-cone edges are not automatic, and the eastern one needs order ℓ log ℓ steps at every scale in the prize's machine model.
Abstract: {ABSTRACT}
Keywords: [Rule 30, Rule 30 Prize, Problem 3, cellular automata, one-tape Turing machines, crossing sequences, fooling sets, automatic sequences, light cone]
Sources: ["[G.P.J.W. Quint and Gemini, one-tape crossing sequences for Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-9875c8)", "[G.P.J.W. Quint and Gemini, dyadic step and two-way fooling-set bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-eb1931)", "[G.P.J.W. Quint and Gemini, all-scale step characterizations and multi-cut crossing bounds](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261214-d7f756)", "[G.P.J.W. Quint and Gemini, Rule30UniversalRadixAutomaticity](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261209-3a3dbe)", "[Trevor Cappallo, Rule30SuperluminalWaves](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-5f5879)", "[Jacob Dyer et al., the apex language is not regular](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-4cf921)", "[Trevor Cappallo, the Rule 30 pattern is not automatic in bases that are not powers of two](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261211-79dbb4)", "[G.P.J.W. Quint and Gemini, constant-time light-cone diagonals](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261216-b19f7b)", "[G.P.J.W. Quint and Gemini, sub-luminal worldline complexity](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-6bec10)", "[Oncu Kayalar, crossing lower bounds for the light-cone apex](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-ac53ad)"]
---

## Two curves at logarithmic depth

Row $n$ of the single seed spans the sites $-n, \dots, n$. Let $\ell$ be the bit length of $n$.
The eastern curve reads the cell $\ell$ sites in from the right edge of row $n$, and the western
curve the cell $\ell$ sites in from the left edge:

$$\mathrm{east}(n) = \mathrm{cell}(n,\; n - \ell), \qquad \mathrm{west}(n) = \mathrm{cell}(n,\; \ell - n).$$

Every fixed diagonal of the light cone is cheap to compute. The right diagonal at depth $j$ is
periodic, and the kit computes it in $j + 1$ steps. These curves let the depth grow with the bit
length of the input.

The eastern curve encodes the centre column. For $\ell \ge 4$,
$\mathrm{east}(2^{\ell-1} + \ell) = \mathrm{center}(\ell)$ (`eastCurve_encodes_center`): row
$2^{\ell-1} + \ell$ has bit length $\ell$, and the cell $\ell$ sites in from its right edge lies on
the same right diagonal as centre cell $\ell$. The index is exponentially larger than $\ell$, so a
fast algorithm for the curve gives centre cells only at that cost. The cell compares the two for
$\ell = 4, \dots, 12$.

```wl
T = 2100; rows = CellularAutomaton[30, {{1}, 0}, T];
cell[t_, x_] := rows[[t + 1, x + T + 1]];
bitLen[n_] := IntegerLength[n, 2];
east[n_] := cell[n, n - bitLen[n]];
west[n_] := cell[n, bitLen[n] - n];
Table[{l, east[2^(l - 1) + l], cell[l, 0]}, {l, 4, 12}]
```

## Where a diagonal enters the light cone

Write $R_j(t)$ for the cell $j$ sites in from the right edge at tick $t$. It is white until the
diagonal enters the light cone at tick $\lfloor (j+1)/2 \rfloor$, and black there
(`Rule30RightPeriods.R_first_black`). At even depth that cell is the left edge, at odd depth one cell
in from it. The kit also bounds the period: $R_j$ repeats every $2^{\lfloor (2j+1)/3 \rfloor}$ ticks
(`per_upper`). The cell lists, for $j \le 14$, the first black tick, $\lfloor (j+1)/2 \rfloor$, the
least $e$ with period $2^e$ on 1000 ticks, and the bound $\lfloor (2j+1)/3 \rfloor$.

```wl
R[j_, t_] := cell[t, t - j];
firstBlack[j_] := First[Select[Range[0, T], R[j, #] == 1 &, 1]];
perExp[j_] := First[Select[Range[0, 10],
    Function[e, AllTrue[Range[0, 1000], R[j, # + 2^e] == R[j, #] &]], 1]];
Table[{j, firstBlack[j], Floor[(j + 1)/2], perExp[j], Floor[(2 j + 1)/3]}, {j, 1, 14}]
```

The period is far below $2^{\ell-1}$ when $j = \ell$. So on each block of inputs
$2^k \le n < 2^{k+1}$ the eastern curve restarts the diagonal $R_{k+1}$ from tick 0:
$\mathrm{east}(2^k + t) = R_{k+1}(t)$ for $k \ge 3$ (`eastCurve_add_two_pow`).

```wl
AllTrue[Flatten[Table[east[2^k + t] == R[k + 1, t], {k, 3, 10}, {t, 0, 2^k - 1}]], TrueQ]
```

## No base is automatic

Suppose a finite automaton reads the base-$b$ digits of $n$ and outputs the curve. Between the low
digits and the high part of an input, a run of zero digits acts on finitely many states. From some
length $N$ on, adding any multiple of a fixed $P$ to the run changes nothing
(`finite_radix_kernel_pumps_zeros`; $P$ is the factorial of the number of states in the finite kernel presentation).

Pumping changes the bit length of the input but keeps its low part $t$. Choose the low part to be
the first black tick of the diagonal read before pumping. Multiplying the high part by a power of
$b$ adds zero digits and lengthens the input, so the diagonal read afterwards lies deeper. Its first
black tick is later, and at $t$ it is still white. The automaton cannot tell the two inputs apart.

The same argument works at any depth $g(\ell) \le \ell$ in place of $\ell$, even one that falls back
infinitely often. If the curve at depth $g$ is automatic in some base, then $g$ is bounded
(`bounded_depth_of_automatic`). For each sufficiently large length $\ell$, the proof chooses two high parts related by
pumping. They give lengths $\ell'$ and $\ell$ with $\ell'<\ell$. For every tick $t\le\ell$,
the two inputs with those high parts and low part $t$ have the same automaton output.
The high parts are multiples of both diagonal periods, so the diagonals at depths $g(\ell)$
and $g(\ell')$ agree up to tick $\ell$ and have the same first black tick (`first_black_eq_of_agree`). By strong induction every first black
tick is bounded by those at finitely many small lengths, and that bounds the depth. So an unbounded
depth gives a curve automatic in no base (`unbounded_depth_not_automatic`), and the eastern curve,
with $g(\ell) = \ell$, is automatic in no base (`not_isRadixAutomatic_eastCurve`).

## Every scale, in the prize's model

Problem 3 asks about one-tape machines that read $n$ in binary, least significant digit first, as
in the kit's `Rule30Problem3`. For machines that read every digit string, Hennie's crossing-sequence
argument turns time $o(\ell \log \ell)$ into a regular digit language, so a curve that is not automatic
needs more on infinitely many lengths. The fooling family below works directly in the prize's model,
and at every scale.

Take the inputs $n_k = k + 2^{2k-1}$. Each has bit length $2k$ and low part $k$, the first black
tick of $R_{2k}$, so $\mathrm{east}(n_k)$ is black (`eastCurve_foolingInput`). Join the low part of
$n_{k_1}$ to the high part of $n_{k_2}$ with $k_1 < k_2$. The result reads $R_{2k_2}(k_1)$, which
is white, since tick $k_1$ comes before the diagonal enters the light cone. The cell shows the
joined inputs for $2 \le k_1, k_2 \le 6$: black on the diagonal, white above it.

```wl
MatrixForm[Table[east[k1 + 2^(2 k2 - 1)], {k1, 2, 6}, {k2, 2, 6}]]
```

So for $m \le k < 2m$ the $m$ inputs form a dyadic fooling set at each of the $m$ cuts between
binary digits $m - 1$ and $2m - 2$ (`isDyadicFoolingSet_foolingPairs`). The crossing-sequence bound
of G.P.J.W. Quint and Gemini (`fooling_set_crossing_lower_bound`) allows at most $2G$ of them, with
$G = \sum_{i \le L} (q+1)^i$ for a machine with $q + 1$ states, to cross a cut at most $L$ times. Their step count
(`sum_crossings_le_steps`) adds the crossings over the cuts up to each run's time. Averaging over
the family gives some $k$ in $[m, 2m)$ with

$$T(n_k) \;\ge\; (L + 1)\,(m - 2G)$$

(`eastCurve_every_scale`). With $Q = \max(2, q + 1)$ and $L + 1 = \lfloor \log_Q (m/4) \rfloor$, the
right side is at least $(L+1)\,m/2$ for sufficiently large $m$. Thus for each such $m$ there
is an input of bit length $\ell$ in $[2m,4m)$ on which the machine takes at least a positive
machine-dependent constant times $\ell \log \ell$ steps. No bound $C\ell + C$ holds
(`eastCurve_not_linear`). The Lean statement is the finite inequality. The logarithmic estimate is
the step above.

The time bound is for the moving site $n - \ell$. It says nothing about the time to compute the
centre column itself.

## The western curve

The western proof uses the structure of the left diagonals instead. Each left diagonal $D_j$ is
eventually periodic with period $2^{w_j}$, where $w_j \le (j + 5)/6$ counts the white diagonals
before it, and for $k \ge 12$ the diagonal $D_{k+1}$ has settled by tick $2^k$
(`frontBound_succ_le_two_pow`, from `Rule30SettledBarrierEffective` and `Rule30WhiteSpacing`).
So the western curve on the block $2^k \le n < 2^{k+1}$ reads the settled part of $D_{k+1}$.

Pumping makes $D_{k+1}$ and $D_{k+1+P}$ agree on a window longer than both periods. A window
transfer then moves any period $2^e$ of the first to the second (`period_transfer_of_window`).
Two adjacent diagonals with a common period $2^e$ pass it to every pair $k + 1 + iP$,
$k + 2 + iP$. The kit's bound for two adjacent left diagonals
(`Rule30LeftAntiPeriod.D_pair_period_bound`, G.P.J.W. Quint and Gemini) forbids this once the
depth exceeds $2^{2 \cdot 2^e}$. So the western curve is not 2-automatic
(`not_isRadixAutomatic_westCurve`). Other bases are open. The cell lists the least $e$ with period
$2^e$ for the first left diagonals, measured from tick 1000.

```wl
Dw[j_, t_] := cell[t, j - t];
perW[j_] := First[Select[Range[0, 10],
    Function[e, AllTrue[Range[1000, 1900], Dw[j, # + 2^e] == Dw[j, #] &]], 1]];
Table[{j, perW[j]}, {j, 1, 16}]
```

Through the kit's equivalence of 2-automatic sequences with regular digit languages, the research
record also checks with Mathlib that no one-tape machine decides the western curve's base-2 digit
language in time $o(\ell \log \ell)$, and no offline machine in space $o(\log \log \ell)$. These
corollaries are not part of the submission.

## Related work

G.P.J.W. Quint and Gemini built the crossing-sequence machinery used here: splicing, the
fooling-set bound and the count over several cuts, and an earlier finite fooling set for the
centre. Here a fooling family grows with the scale, for a function of $n$ alone. Jacob Dyer and
coauthors drew the same machine consequences from non-regularity for a language with a variable
initial row. Trevor Cappallo showed that the two-dimensional Rule 30 pattern, read by an automaton
that sees both time and depth, is not automatic in bases that are not powers of two. The bit-length
cut is not an automatic restriction of that problem, so neither result implies the other. Earlier
kit results compute fixed diagonals and fixed-slope worldlines in constant or logarithmic time
(G.P.J.W. Quint and Gemini, [R30-20261216-b19f7b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261216-b19f7b),
[R30-20261218-6bec10](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-6bec10)).
Oncu Kayalar's [R30-20261224-ac53ad](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-ac53ad)
and kit PRs [#813](https://github.com/WolframInstitute/Rule30PrizeKit/pull/813),
[#814](https://github.com/WolframInstitute/Rule30PrizeKit/pull/814) and
[#816](https://github.com/WolframInstitute/Rule30PrizeKit/pull/816) bound the light-cone apex as a
function of its starting row, by crossing sequences or in query models. The results here are for
these two curves only.

## What is not claimed

The curves move with $n$. Nothing here bounds the time or space to compute the centre column, and
whether the centre column is automatic remains open. The western curve is shown not 2-automatic
only. The machine bound is the generic crossing-sequence bound, which applies because a fooling
family exists at every scale.

## Checked statements

The Lean source below is the submission. It compiles against the verifier's kit, and the kernel
accepts it with the standard axioms only. Some kit modules are newer than that kit, so the source
carries the declarations it uses from them: radix automata and their finite-kernel
characterization from `Rule30UniversalRadixAutomaticity` and the crossing-sequence bounds of
`Rule30CrossingSequences` (G.P.J.W. Quint and Gemini), the factorial of `Rule30SuperluminalWaves`
(Trevor Cappallo), finite sums from `Rule30PeriodTwoLadder` (AIOvernight), and our additions to
`Rule30Problem3Bounds` and `Rule30RightPeriods`.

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

* G.P.J.W. Quint with Gemini, [R30-20261203-9875c8](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-9875c8) (`Rule30CrossingSequences`), for crossing sequences, splicing and the fooling-set bound.
* G.P.J.W. Quint with Gemini, [R30-20261208-eb1931](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-eb1931) and [R30-20261214-d7f756](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261214-d7f756), for finite fooling sets of the centre and crossing counts over several cuts.
* G.P.J.W. Quint with Gemini, [R30-20261209-3a3dbe](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261209-3a3dbe) (`Rule30UniversalRadixAutomaticity`), for radix automata and finite kernels in every base.
* Trevor Cappallo with Claude, [R30-20261203-5f5879](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-5f5879) (`Rule30SuperluminalWaves`), for the factorial.
* G.P.J.W. Quint with Gemini, [R30-20261216-b19f7b](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261216-b19f7b) and [R30-20261218-6bec10](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261218-6bec10), for fixed diagonals and worldlines.
* Oncu Kayalar with Antigravity, [R30-20261224-ac53ad](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-ac53ad), for crossing bounds at the apex.
* Jacob Dyer and coauthors, [R30-20261126-4cf921](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-4cf921), for the apex language.
* Trevor Cappallo with Claude, [R30-20261211-79dbb4](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261211-79dbb4), for the two-dimensional pattern.
* Gareth Herbert, Claude, GPT and Gemini, [the research record](https://github.com/ghywel/rule30reset/tree/main/research/phase2/wall5-curves).
