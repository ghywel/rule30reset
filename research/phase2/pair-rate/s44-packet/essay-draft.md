---
Template: ComputationalEssay
Name: How far one flipped cell must travel to explain the information in two Rule 30 columns
Author: {AUTHORS}
Date: 2026-12-08
Description: Core Lean bounds the extra information in two adjacent fair Rule 30 columns above by the mean westward reach of one flipped cell, keeps that reach behind the kit's healing frontier, identifies the deficit exactly, makes it strict from horizon two, and bounds the information below by first arrivals.
Abstract: {ABSTRACT}
Keywords: [rule 30, Rule 30 Prize, Shannon entropy, adjacent columns, fair random row, single-cell perturbation, damage spreading, healing frontier, Lyapunov exponent, edge-isoperimetric inequality, dual total correlation, first arrival, Lean 4, LeanLink, partial result]
Sources: ["[The Rule 30 Prize kit](https://github.com/WolframInstitute/Rule30PrizeKit)", "[The rule30reset record](https://github.com/ghywel/rule30reset)", "[G.P.J.W. Quint and Gemini: entropic borders of Rule 30](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261203-a9d89e)", "[G.P.J.W. Quint and Gemini: chiral light-cone borders and eastern influence](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-433248)", "[G.P.J.W. Quint and Gemini: noise stability and the eastern OR collapse](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-a50b83)", "[G.P.J.W. Quint and Gemini: cumulative recruitment counting and healing frontiers](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261104-7c7878)", "[Rule 30's topological entropy and two adjacent columns](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-3c2c76)"]
Links: ["[Rule 30 Prizes](https://rule30prize.org/)"]
---


## Two experiments on a fair row

What can a column tell us about events to its east? Start from a two-sided row of independent fair bits. Watch sites −1 and 0 through tick L, counting the initial pair. In a separate experiment flip just site 0 of the initial row, evolve both rows by Rule 30, and record the greatest distance west at which they have ever differed by tick L. Call that distance R(L). A retreat of today's front leaves yesterday's record intact.

Write H(L+1) for the Shannon entropy in bits of the observed pair word, and G(L) = H(L+1) − (L+2). The baseline has a physical meaning. Given the entire initial east, the L+1 centre readings and the last reading at −1 have distinct westernmost ancestors. Each ancestor can set its reading to either colour. These L+2 readings supply independent fair bits. The remaining information in the pair concerns the east.

For every L ≥ 1 the two experiments satisfy

  Σ_{t=1..L} E[R(t) − R(t−1)] / t  ≤  G(L)  ≤  E R(L).

## An eastern input changes the word exactly when its flip arrives

The pair word observes a cone of 2L+2 seed bits at sites −L−1 through L. The Shannon entropy of any observable on a fair Boolean cube is at most the sum of the probabilities that flipping each input changes its value. To see the count, partition the cube by the value of the observable. A fibre of m inputs has at most m log₂ m directed edges inside it by the classical edge-isoperimetric inequality of the cube; Ellis, Keller and Lifshitz state it in boundary form, which is the same bound because every vertex has one edge in each direction. The remaining directed edges go between fibres. Sum over fibres and divide by the cube size to obtain the entropy inequality. [Ellis, Keller and Lifshitz, Corollary 1.2](https://arxiv.org/pdf/1702.01675#page=2)

Every western input, from −L−1 to 0, changes a reading with that input as its leftmost ancestor. This accounts for L+2 in the inequality. For an eastern input j, its first possible difference at or west of the observed column must pass through site 0. Its flip changes the pair word exactly when it has reached that site by L. Translate the fair initial law separately for each j to put its flipped cell at the origin. Its contribution becomes the probability of R(L) ≥ j. Adding these probabilities for j = 1, …, L gives exactly the mean record. A finite cube rotation implements this translation in Lean. The observation cone for each first hit fits the rotation window, so the resulting finite average is also the full-line expectation.

## One flip stays behind the healing frontier

How far west can the flip travel? The kit's `Rule30HealingBound` answers this on each row, for any change confined to the eastern half-line. Follow the unflipped history from a frontier at site −1. At each tick the frontier reads the background cell at its own position. A black cell there masks its unknown eastern neighbour, so the frontier holds its place; after a white read it moves one site west. Every difference stays strictly east of the frontier. Write B(L) for the number of black cells read in the first L ticks. Lean proves that on every row

  R(L) + B(L)  ≤  L,

and more generally that a difference from any change east of −1, seen at site p by tick L, satisfies −p + B(L) ≤ L. A visit to depth j therefore needs at least j white reads.

On a fair row the reads are independent fair coins, even though the frontier moves according to what it reads. Prescribe the colours of the first L reads. They fix where each read would happen, and the leftmost initial ancestor of each read lies one or two sites west of the previous one. Rule 30 is left-permutive: every cell is its leftmost ancestor XOR a function of ancestors to its east. Hence each prescribed word has probability exactly 2⁻ᴸ, and induction on the prefix shows that the frontier reads that word exactly when the prescribed cells carry it. So B(L) has the Binomial(L, ½) law. A separate Lean proof in the rule30reset repository checks the word probability, using the kit's distinct-ancestor theorem and Mathlib's measure theory; it is not part of this entry's source. [Lean proof of the read law](https://github.com/ghywel/rule30reset/blob/813d02d/research/phase2/pair-rate/k136/FrontierReadAudit.lean)

The comparison holds row by row, so P(R(L) ≥ j) ≤ P(B(L) ≤ L − j) for every j. In particular E R(L) ≤ L/2, and G(L) ≤ L/2 at every horizon. The bound also says where the information lives. Given all the other eastern bits, the bit at depth j changes the word with probability P(R(L) ≥ j). The eastern bits are independent, so it carries at most that much information even when only the nearer bits are disclosed. By Hoeffding's inequality the bits beyond depth L/2 + s together carry at most L·e^(−2s²/L) bits. On 65,536 fair rows run to 8,192 ticks no row crossed the frontier. Between ticks 4,096 and 8,192 the record moved west at 0.24325 ± 0.00006 cells a tick, beside λ_L ≈ 0.2428 for the left front in Wolfram's Eq. (5.2), so the proved ceiling of one half is about twice the measured speed. [Frontier research and runs](https://github.com/ghywel/rule30reset/blob/813d02d/research/phase2/pair-rate/k136/README.md)

## Where the difference between the two quantities goes

The two traces reconstruct the western seed triangle by running the local rule backwards in space. After a word has been observed, all uncertainty about its cone is in the L eastern seed cells. If the word allows m eastern seeds, they are equiprobable and their joint uncertainty is log₂ m. If we also disclose every seed cell except one, that last cell remains uncertain precisely when changing it leaves the word unchanged. Let e be the total number of such directed single-bit changes inside this word's fibre. The sum of the individual uncertainties with all other bits disclosed is e/m.

The difference log₂ m − e/m, averaged over physical words, is exactly **E R(L) − G(L)**. Indeed all directed changes either stay inside a fibre or change the word, and we have counted the latter from the single-flip record. In information theory the difference is called conditional dual total correlation. It measures the dependence left among the eastern bits after watching the columns. For instance, at L = 9 exhaustive enumeration gives 3.184525 cells for the mean record, 2.486812 bits of information and 0.697713 bits of remaining dependence. [Austin on dual total correlation, §4](https://www.kybernetika.cz/content/2020/3/459/paper.pdf)

**A strict loss at every horizon L ≥ 2.** Vary the two furthest eastern seed bits, a and b at L−1 and L. Start L−2 black. After one update, site L−1 reads NOT(a OR b), while all sites further west agree on the four starts. Require the next L−1 gates along the inward light-speed diagonal to be white. The one-bit distinction then reaches the centre on the final tick. All previous observed colours and the final reading at −1 agree. The centre distinguishes 00 from the three possibilities 01, 10 and 11. It can tell whether a black cell was present without always telling us which cell was black.

The initial black and the diagonal gates have L distinct westernmost ancestors. Given all other bits, exactly one assignment to these L ancestors sets the gates as required, and changing a or b preserves the gate event. Its probability is exactly 2⁻ᴸ. Conditional on the three-way answer, the compatible inputs form a three-vertex square corner with four directed internal edges. Averaging the loss over its four possible starts gives (3 log₂ 3 − 4)/4 bits. Therefore

  E R(L) − G(L)  ≥  2⁻ᴸ (3 log₂ 3 − 4)/4  >  0.

The gap is zero at L = 1, and the bound is attained at L = 2. Both endpoint checks use the exact physical cube in Lean. This closes the finite equality question and leaves the limiting rate open. [Four explicit histories at L = 6](https://github.com/ghywel/rule30reset/blob/f9354f9/research/phase2/pair-rate/intel/corner.png)

There is a way to bound the acquired information from below. Having watched the columns, disclose the true eastern seed from near to far. Count a bit if only one value remains possible before its disclosure. The expected count is at most G(L), by the entropy chain rule. A positive density of these forced disclosures along arbitrarily large horizons would therefore give both a positive excess entropy rate and positive lower mean speed. At nine ticks the exact count averages 2.301003; direct evolution of the cones and a SAT enumeration of the compatible eastern seeds agree on every word at seven, eight and nine ticks. Samples give 4.40, 5.91, 7.81 and 10.09 forced bits at 32, 64, 128 and 256 ticks, growing roughly like L^0.4, so the forced share falls from 0.138 to 0.039. Much of the information is partial knowledge of bits that are never forced. The asymptotic density of forced disclosures is open.

## First arrivals force forecast errors

Let T(j) be the first tick at which a flip of the origin reaches distance j to the west. Fix a tick t and a possible eastern source j. On a row where that source first reaches the target at t, the row and its flipped partner agree at every western site at every earlier time. They now disagree at the target. Flipping the bit again exchanges the histories and preserves the event. Every forecast from their common past makes exactly one error on these two equally likely starts. Its probability of error is therefore at least half the probability of T(j) = t, even if the observer could see the entire west throughout its past.

The conditional entropy of a binary answer with best error e is at least 2e bits, by the chords of the binary entropy function. The next reading at −1 contributes one fresh western bit even given the past and the new centre colour. Consequently the increment G(t) − G(t−1) is at least the **largest** first-arrival probability over j. On one origin-flip diagram the record advances by at most one site in a tick. Its gain probability is the sum of these first-arrival probabilities over the t possible depths. The largest is at least that sum divided by t. Summing in t proves the lower bound.

Several sources can first arrive at the same tick. Let D count the eastern sources whose flips first reach the target at tick t, and let e be the error of a forecast from the western past. Summing the exchanges over the sources gives 2E[De] = E D, and D² ≥ D on a correct forecast. Cauchy–Schwarz then gives 2P(e = 1) ≥ (E D)²/(2E[D²] − E D) when E D > 0, so the increment G(t) − G(t−1) is also at least this ratio. With one source it is the single-arrival bound. Lean proves the undivided inequality on the finite cube for any finite list of sources. Neither bound dominates: in exact counts the best single source is larger at tick 11 and the all-source bound at tick 12. In samples of 32,768 rows the all-source bounds summed over ticks 32 to 2,048 are about 1.4 times the sampled single-source maxima summed over the same ticks.

## What the bounds imply

Let h be the fair adjacent-pair entropy rate, so G(L)/L tends to h − 1. A positive excess δ = h − 1 gives a lower mean westward speed of at least δ. A proof that the mean record is sublinear along even one subsequence would settle h = 1. Conversely, let v > 0 be the lower mean speed, and let c be an upper speed of the record in probability: P(R(t) > Ct) → 0 for every C > c. The record gains at most one site a tick, so the first arrivals beyond depth Ct have total probability at most P(R(t) > Ct). Dividing the remaining gain by Ct instead of t and summing by parts gives a lower limit of at least v/c for G(L)/ln L. The light cone gives c = 1, hence v. The binomial frontier gives c = ½, hence 2v. An earlier speed certificate in the rule30reset repository, a hand proof with an exactly checked 65,536-state integer potential, bounds the almost-sure upper speed of the historical record by 1142503/4194304, giving (4194304/1142503)v ≈ 3.6712v. [Derivation](https://github.com/ghywel/rule30reset/blob/813d02d/research/phase2/pair-rate/k136/converse-speed.md) · [Speed certificate](https://github.com/ghywel/rule30reset/blob/813d02d/research/rule4/k83b/lower.md) Linear mean travel by itself allows a zero excess per tick.

There is a conclusion at any speed. Sum the first-arrival forecast inequality over t ≥ j. The eventual probability of reaching j is bounded by the tail sum of the entropy increments. If the cumulative excess remains bounded, that tail sum tends to zero with j. Thus if one flip has positive probability of ever reaching arbitrarily far west, the extra information in the pair grows without bound.

A reduction to independent eastern halves gives another use of the upper bound. Feed two independent fair eastern halves the same fair centre drive. If S(L) is their probability of agreeing on the first L masked readings, Shannon entropy dominates collision entropy and G(L) ≥ −log₂ S(L). An exponential upper bound on this probability would imply both positive excess entropy and positive lower mean single-flip speed. The hypothesis on S remains open.

## A direct count

The cell below computes both sides independently for L = 1 to 6. It takes every seed on sites −L−1 to L for the pair word, and every seed on sites −2L to L−1 for one flip of site 0, so it uses no translation or rotation. The columns are G(L), the mean record E R(L), and the first-arrival sum. At L = 2 the gap E R − G is 0.047180, which is the strict bound log₂(27/16)/16.

```wl
step[m_] := BitXor[m[[All, 1 ;; -3]], BitOr[m[[All, 2 ;; -2]], m[[All, 3 ;; -1]]]];
excessBits[L_] := Module[{m = Tuples[{0, 1}, 2 L + 2], cols = {}},
   Do[AppendTo[cols, m[[All, {L + 1 - t, L + 2 - t}]]]; m = step[m], {t, 0, L}];
   N[Entropy[2, Flatten /@ Transpose[cols]]] - (L + 2)];
meanRecords[L_] := Module[{m = Tuples[{0, 1}, 3 L], f, r, out = {0}},
   f = m; f[[All, 2 L + 1]] = 1 - f[[All, 2 L + 1]]; r = ConstantArray[0, Length[m]];
   Do[m = step[m]; f = step[f];
    r = MapThread[Max, {r, Max /@ (Unitize[(f - m)[[All, 2 L - 2 t + 1 ;; 2 L - t]]] . DiagonalMatrix[Range[t, 1, -1]])}];
    AppendTo[out, Mean[r]], {t, 1, L}];
   out];
rows = Table[With[{rec = meanRecords[L]},
    {L, excessBits[L], N[Last[rec]], N[Total[Differences[rec]/Range[L]]]}], {L, 1, 6}];
Grid[Prepend[Map[If[IntegerQ[#], #, NumberForm[#, {7, 6}]] &, rows, {2}], {"L", "G(L)", "E R(L)", "first arrivals"}], Alignment -> Right]
```

```wl
AllTrue[rows, #[[4]] <= #[[2]] + 10^-9 && #[[2]] <= #[[3]] + 10^-9 &]
```

The next cell follows the healing frontier on the same seeds for one flip of site 0. It checks R(t) + B(t) ≤ t on every row at every tick, compares the counts of B(L) with the Binomial(L, ½) law, and sets the mean record beside the ceiling L/2.

```wl
frontier[L_] := Module[{m = Tuples[{0, 1}, 3 L], f, r, k, b, rd, n, ok = True},
   n = Length[m]; f = m; f[[All, 2 L + 1]] = 1 - f[[All, 2 L + 1]];
   r = ConstantArray[0, n]; k = ConstantArray[-1, n]; b = ConstantArray[0, n];
   Do[rd = Extract[m, Transpose[{Range[n], k + 2 L - 2 t + 3}]]; b += rd; k += rd;
    m = step[m]; f = step[f];
    r = MapThread[Max, {r, Max /@ (Unitize[(f - m)[[All, 2 L - 2 t + 1 ;; 2 L - t]]] . DiagonalMatrix[Range[t, 1, -1]])}];
    ok = ok && Max[r + b] <= t, {t, 1, L}];
   {L, ok, Sort[Tally[b]] == Table[{j, Binomial[L, j] 2^(2 L)}, {j, 0, L}], N[Mean[r]], N[L/2]}];
Grid[Prepend[frontier /@ Range[6], {"L", "R + B <= t", "B binomial", "E R(L)", "L/2"}], Alignment -> Right]
```

## Antecedents and scope

Wolfram's 1986 paper reports a mean left-front speed λ_L ≈ 0.2428 for a one-cell change in Rule 30 (Eq. 5.2), proves the right speed λ_R = 1, and gives the metric entropy inequality h_μ ≤ λ_L + λ_R for surjective automata (Eq. 5.3). The same section measures how many eastern seed bits affect a finite one-column trace. The upper bound here gives a finite two-column inequality with the mean historical reach of one flip. Its limit gives h ≤ 1 + lim inf E R(L)/L. The 1986 paper also reconstructs the initial configuration to the left of two adjacent temporal sequences, which supplies the western baseline. Tisseur later proved h_μ(F) ≤ h_μ(σ)(I⁺ + I⁻) for shift-ergodic, F-invariant measures, with average exponents defined using perturbations of entire half-lines. [Wolfram 1984, §4](https://content.wolfram.com/sw-publications/2020/07/universality-complexity-cellular-automata.pdf#page=21) · [Wolfram 1986, pp. 136–137](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Tisseur, §3.1, §3.3 and Theorem 5.1](https://arxiv.org/pdf/math/0312136#page=14)

G.P.J.W. Quint's kit modules, with Gemini, prove the mechanisms this entry assembles. `Rule30EntropicBorders` reconstructs the western triangle from columns −1 and 0 (`westward_cone_unique_of_two_column_border`). `Rule30ChiralConeCircuits` shows that a flip at the eastern corner of a light cone reaches its apex exactly when the cells along the inward diagonal are white, so its influence is 2⁻ᵗ. `Rule30ConeNoiseStability` shows that the two easternmost inputs enter through their OR, and bounds the total influence of the apex. Here the same cone facts are applied to the whole two-column word: each eastern influence becomes a single-flip record probability, the fibres of the word carry the exact deficit, and the OR corner gives the count of 2ᴸ split faces. The record's earlier entry proves that the topological entropy of Rule 30 is the growth rate of two-column words; this entry concerns the fair Shannon entropy.

The healing frontier, its recurrence and the separation theorem `front_ge` are from the kit module `Rule30HealingBound`, contributed earlier by the same authors; its catalogue row notes that damage moves left no faster than one minus the frontier's climb rate wherever that rate has a mean. G.P.J.W. Quint and Gemini added the cumulative recruitment count used here (`recruitCount`, `K_eq_sub_one_add_recruitCount`). New here are the comparison with the historical record of one flip and the exact binomial law of the frontier's reads on a fair row.

The contribution here is the finite-horizon result for one actual flip, its exact information deficit, the strict gap, the frontier ceiling on the flip's reach and the reverse bound from first arrivals. Lean checks the physical collision, the upper Shannon bound, the deficit identity, the strict gap, the frontier bound on the record and on every eastern half-line change, the first-arrival inequality for the conditional Shannon entropy at each tick and its all-source form. Summation, the identification of the deficit as dual total correlation, the binomial law of the frontier's reads (proved separately in Lean with Mathlib, outside this entry), the information tail and the limiting consequences follow by the arguments above. The exact multiplicity count over the 4²⁹ fillings of the 29-sample cone gives h ≤ 1.106953391478 bits a tick; that count is in the record and not in Lean. The fair ensemble leaves the behaviour of the central column of the specified single-seed diagram open. [Research and reproduction](https://github.com/ghywel/rule30reset/blob/f9354f9/research/phase2/pair-rate/intel/README.md) · [Frontier and all-source additions](https://github.com/ghywel/rule30reset/blob/813d02d/research/phase2/pair-rate/k136/README.md)

**This entry** is by Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

**Search.** We searched the kit's catalogue at `4eb0a06`, the portal's 586 entries (8 December), the kit's 53 open pull requests and the rule30reset prior-art files for pair words, entropy, influence, isoperimetry, collision, trace prediction, noise stability, damage spreading, healing frontiers and first arrivals. We found the entries above; the closest are Wolfram's Eq. (5.3), Quint's cone-influence modules and the kit's healing bound.

## The formal proof

The source imports the kit's `Rule30LightCone`, `Rule30Coupled` and `Rule30HealingBound`, all at the verifier's revision, and uses Mathlib only for the real-valued forms. The natural-number forms are the core statements: the entropy inequality is an inequality between products of powers, and the strict gap is the product inequality with factor 27/16 per split face.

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
