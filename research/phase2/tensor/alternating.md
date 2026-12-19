# An alternating centre would expose the same change at nine sites

**Conditional result.** Suppose the single-seed centre alternates from
a black tick $T$ onwards. Set $t=T+2k$. Sample its western neighbour
on white ticks, $s_k=\mathrm{cell}(t+1,-1)$. Write $g=s_{k+2}$
and $d=s_{k+2}\oplus s_{k+3}$, so $d$ records a change in that sample.

[Alternating.lean](Alternating.lean) proves the following readings in
`copies`. A bar denotes a colour swap.

| Site | $+1$ | $-1$ | $-2$ | $-3$ | $-4$ | $-5$ | $-6$ | $-7$ | $-8$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Tick after $t$ | 5 | 5 | 5 | 4 | 2 | 4 | 1 | 1 | 0 |
| Reading | $\bar g$ | $g$ | $\bar g$ | $g$ | $\bar g$ | $g$ | $\bar g$ | $\bar d$ | $d$ |

Thus each of the first seven sites reveals $d$ by comparing its listed
reading with the one two ticks later. The eighth and ninth sites each
need just one reading. All nine give the **same** binary stream after
these operations, as proved in `nine`.

The calculation uses the kit's
[period-two structure](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
through site $-3$ and its
[western reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30WesternTrace.lean),
which already controls the parity of falls through $-8$. The extra
observation here is the exact equality after the indicated shifts and
comparisons. Inverting the rule repeatedly gives Boolean expressions
in four successive $s$ bits. Since no consecutive pair is $00$, the
OR terms simplify. For example, site $-5$ at $t$ reads
$0\oplus(\neg s_{k+1}\lor s_k)=s_k$. The lemma `bits` checks the
cancellations through site $-8$.

Why is the common stream hard to predict by a linear recurrence?
If $s$ were eventually periodic, then site $-1$ would be too, since
the intervening ticks are all black. Jen's uniqueness theorem rules
that out alongside a periodic centre. By the kit's
[linear complexity criterion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30WhitePhaseComplexity.lean),
even after dropping any fixed number of samples, the shared change
stream has binary linear complexity strictly above $N/2$ for
arbitrarily large $N$ (`gateLive`, `changesHigh`). This measures the
complexity of one signal repeated in space. It does not count nine
independent sources or rule out period two.
