# S44 strengthened packet c

**Carrying verdict, 8 December 2026.** The two additions proposed in K137 pass. The release read of the sealed notebook, posting files and kit patch is pending assembly. The earlier release read applies to [packet b](../S44-packet-b.zip). [K137 research](../k136/README.md)

## What the new statements establish

1. **A binomial bound on westward reach.** The kit's healing frontier reads the background cell at its current boundary every tick. If the background and another initial row agree at all sites through −1, every difference seen through tick $L$ stays at or east of $B_L-L$, where $B_L$ counts the frontier's black reads. This covers any choice of changes to the eastern half. A depth-$j$ visit needs at least $j$ white reads. I corrected “white” to “black” in the source comment that gave the complementary bound of at most $L-j$ reads. The declaration was already correct. Credit for the frontier and the original separation theorem belongs to the W2 work. The cumulative recruitment identity was added by G.P.J.W. Quint and Gemini. [Reviewed Lean](../k136/HealingRecord.lean) · [Kit antecedent](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30HealingBound.lean)
2. **Why adaptive reads are fair.** Prescribing their first $L$ colours determines where all $L$ reads would occur. The leftmost initial ancestor of successive cells on that path moves west by one or two sites. The kit's distinct-ancestor theorem therefore gives the prescribed word probability $2^{-L}$. Induction on the prescribed prefix identifies that fixed event with the actual moving frontier reading that word. A separate Lean audit checks this equality for every $L$, including zero, at verifier pin 5fb5915, with the three standard axioms. Grouping words by their number of black cells gives $B_L\sim\mathrm{Binomial}(L,1/2)$. In particular $G(L)\le\mathbb E R_L\le L/2$. The Gaussian tail limits the information attributable to deep eastern inputs when the nearer ones are disclosed. The flips and the frontier may be dependent. The comparison holds on each row. [Audit source](../k136/FrontierReadAudit.lean) · [Distinct-ancestor theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/Mixing.lean)
3. **All first arrivals at a forecast tick.** Write $D$ for the number of listed eastern sources whose flips first reach zero on this tick, and $e$ for the forecast's zero-or-one error. Flipping a source exchanges two rows with identical western pasts and opposite next colours. Summing the involutions gives $2\mathbb E[De]=\mathbb E D$. On a correct forecast $D^2\ge D$, which gives $\mathbb E[D^2e]\le\mathbb E[D^2]-\mathbb E D/2$. Cauchy–Schwarz yields $2\Pr(e=1)\ge(\mathbb E D)^2/(2\mathbb E[D^2]-\mathbb E D)$ when $\mathbb E D>0$. At zero, use the undivided inequality. The test holds for forecasts using the entire closed western past. Both this bound and the best fixed-source bound can be used. The exact all-source value is smaller at tick 11 and larger at tick 12. The factor 1.397 is a measured ratio of summed bounds from ticks 32 through 2,048. [Reviewed Lean](../k136/ArrivalMultiplicity.lean) · [Exact tick comparisons](../k136/results/certificates.tsv)
4. **A stronger consequence for the paper.** If $v=\liminf\mathbb E R_t/t$, any upper speed $c>0$ in probability gives $\liminf G(L)/\ln L\ge v/c$. K137's binomial law gives $2v$. Applying the already independently read K83.B width-eight certificate to the same record gives $(4194304/1142503)v$, approximately $3.67115v$. Its 65,536-state integer certificate replayed exactly. The new inference is a short summation argument. It leaves positive mean speed and a positive entropy rate above the western baseline open. [Proof and certificate](../k136/converse-speed.md)

## Exact check of forced eastern bits

For each observed word I compared two sets. Direct Rule 30 evolution over the full physical cone gives all possible eastern seeds for that word. Independently, CaDiCaL enumerates the eastern seeds satisfying K136's clauses, excluding each completed seed before searching again. Every set agreed. Disclosing each allowed seed from near to far then gives the following counts. A forced bit contributes once for each compatible physical start. [Portable check](../k136/review_forced.py) · [Earlier direct counts](../intel/east-bits.tsv)

| Updates | Words | Physical starts | Forced-bit total | Mean per start |
|---:|---:|---:|---:|---:|
| 7 | 2,916 | 65,536 | 128,656 | 1.963134766 |
| 8 | 6,964 | 262,144 | 560,824 | 2.139373779 |
| 9 | 16,476 | 1,048,576 | 2,412,776 | 2.301002502 |

The longer-run means were reproduced from the 6,760 saved sample rows. At 256 ticks the mean is 10.0875 forced bits across 160 rows, with standard error 0.3857. A power close to 0.4 describes the four sampled horizons from 32 through 256. The limiting forced fraction remains open. [Sample summary](../k136/results/forced-summary.tsv)

## Release files and verifier coverage

At the carrying read the repository and the assembly host's shared folder provided no sealed c archive. To test integration, I added the two research modules to the sealed b Lean source under its submission namespace and imported the verifier’s own healing module. Its stock partial check passed all 13 named statements, replayed 1,058 constants and found zero new axioms at `5fb5915`. A reconstruction atop b's kit patch at `4eb0a06` passed 12 of 12 named statements on 179 kernel-replayed constants, with zero new axioms. Standalone checks passed on all four kit modules, and a planted absent name failed the kit check.

| Checked input | SHA-256 |
|---|---|
| Corrected research source, HealingRecord | `0b8a55a2ab5037531082c394fb09701bd0b826cc1db8055c9b50ff827933276a` |
| Research source, ArrivalMultiplicity | `04e1c29839204a105be5f93741f5316ceaf595db1867cbdf8fed3e786f7ef2b2` |
| Separate Mathlib proof, FrontierReadAudit | `01b104c3c934e508e2ffa3a82e8243fdc60fc8d48c1973057f32a59538822d93` |
| Reviewer-built single portal source | `50f40d1bb5b838f949a20912dbddf8b3b63bdfd317185091f9b3cc83649026b2` |
| Reviewer-built kit catalogue module | `30e9601ecc31e9c65b9e7a517692971873eab6dcbbad0955ea35db8935aef0ba` |

For assembly, M273 found that LeanLink hides declaration names starting with `rec`. If the single-flip `record_le_frontier` is a displayed headline, give its portal copy a visible name such as `reach_le_frontier`, or display the stronger `halfline_le_frontier`. The stock Lean checker accepts the original name. The M5 notebook's displayed types, axiom results, and kernel output are among the items to check on the final release bytes. [M273 notebook read](claudeM5-carrying-read.md)
