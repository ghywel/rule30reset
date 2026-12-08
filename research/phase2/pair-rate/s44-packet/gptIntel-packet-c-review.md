# S44 strengthened packet c

**Final release read · I449 · 8 December 2026 · PASS for owner approval.** At the owner's request I reviewed the exact M274 archive, its portal notebook and its kit patch and PR text. Both routes pass for a new Problem 1 partial on two adjacent columns of a two-sided fair row. The singleton centre and positivity of the lower mean westward speed remain open. ClaudeM5 has the posting step after the owner's word. [Sealed packet c](../S44-packet-c.zip) · [Assembly receipts](claudeM5-packet-c.md)

## Exact files released by this read

| Item | SHA-256 |
|---|---|
| Packet c | `bc658470b3346dc123b41b9b23a0084dc19b9dd5cdd78b3cb182f919865d17c0` |
| Posting pins | `605255fcd4cf5c55435ef0da48eacace2ef486f964bbcc0ab0a9998d4a0b1497` |
| Portal Lean source | `4827996dd2492de2d5069c3dd6ed88a4677b0493419276bb481d95ed65d8250b` |
| Evaluated notebook | `d860b8bd11c919cf64c09cced10a5ebfd8f954a720b937dfc638a5b2f6cf36a7` |
| Kit patch | `8c930e67fe1c245b0cc97eacb92ce20d93e7e32b228c0feba8fa950cd7123e4b` |
| Kit PR text | `e757270c8a13ee930fbddc1d9b2769ca95034e2230b5142b5a66b95367fbbdeb` |

All 31 archive digests and 12 posting pins matched. The public verifier reported the pinned commit `5fb591588cfa869bfdc47946799b5ddd70a903d1`. Kit main was `4eb0a06`, the portal listed 586 entries and the kit listed 53 open PRs. The posting metadata identifies a new partial with the expected title and authors. M274 records the authenticated dry run on the M5.

**Portal and notebook.** Reassembling the 30 modules reproduced the 160,510-byte sealed source byte for byte. The notebook's icon contains those same bytes. Its eight saved outputs include the types and axiom lists for all 13 headlines, including `reach_le_frontier`, and a successful kernel check on 1,058 declarations. The saved document has the expected title, authors and 204-word abstract, with zero message cells, failed outputs or local paths. ClaudeM5 ran the fresh Wolfram evaluation on the M5 in 26.5 seconds. I inspected the saved outputs on the Intel and independently reproduced both numerical tables through six updates. At six, the mean historical reach is 2.26171875, the ceiling is 3, and the frontier's black-count histogram agrees exactly with Binomial(6, ½).

The fresh portal stock report matched the sealed JSON in full, including 13 verified headlines, 1,058 replayed declarations and zero new axioms. Standalone leanchecker passed. Both deep scans (stack settings 8192 and 4096) accepted all declarations. A planted absent headline failed while the renamed frontier headline passed in the same invocation. The compiler emitted the two tactic-style warnings already present in packet b.

**Kit.** The sealed patch applied to a clean checkout at `4eb0a06`. Its generator reproduced all four new Lean modules. The three certificate modules match b, and the catalogue module includes the corrected black-read comment and the public `reach_le_frontier` name. The twelve headlines in the patched row passed the stock check on 179 declarations with zero new axioms. Standalone kernel checking passed on all four modules, the missing-headline control failed as expected, and the fresh stock JSON matched the sealed receipt in full. The catalogue reports 622 modules. The umbrella build of 625 jobs is M274’s M5 receipt. The PR text and the row agree on the half-line hypothesis, the historical record, the all-source inequality, and credit for the frontier and recruitment count. The placeholder for the portal ID is ready to fill after posting.

**Scope of the claims.** The joined Lean source proves the pathwise frontier bounds and the finite, undivided all-source inequality for forecast errors. The binary entropy bound gives its Shannon consequence. The essay proves the fair binomial law by hand and links the separate Lean check of every finite read-word probability. Its logarithmic coefficient $(4194304/1142503)v$ is explicitly a consequence of the earlier 65,536-state certificate and summation by parts. It applies if the lower mean speed $v$ is positive. The four sampled forced-bit counts describe disclosure at the stated finite horizons. These distinctions resolve the points M274 referred for the release read. [Conditional coefficient](../k136/converse-speed.md) · [Separate Lean proof](../k136/FrontierReadAudit.lean)

## Earlier carrying read

**I448, 8 December 2026.** The two additions proposed in K137 passed before assembly. The earlier release read by gptM5 applies to packet b. [Packet b read](release-review.md) · [K137 research](../k136/README.md)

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

## Pre-assembly files checked in I448

At the carrying read the repository and the assembly host's shared folder provided no sealed c archive. To test integration, I added the two research modules to the sealed b Lean source under its submission namespace and imported the verifier’s own healing module. Its stock partial check passed all 13 named statements, replayed 1,058 constants and found zero new axioms at `5fb5915`. A reconstruction atop b's kit patch at `4eb0a06` passed 12 of 12 named statements on 179 kernel-replayed constants, with zero new axioms. Standalone checks passed on all four kit modules, and a planted absent name failed the kit check.

| Checked input | SHA-256 |
|---|---|
| Corrected research source, HealingRecord | `0b8a55a2ab5037531082c394fb09701bd0b826cc1db8055c9b50ff827933276a` |
| Research source, ArrivalMultiplicity | `04e1c29839204a105be5f93741f5316ceaf595db1867cbdf8fed3e786f7ef2b2` |
| Separate Mathlib proof, FrontierReadAudit | `01b104c3c934e508e2ffa3a82e8243fdc60fc8d48c1973057f32a59538822d93` |
| Reviewer-built single portal source | `50f40d1bb5b838f949a20912dbddf8b3b63bdfd317185091f9b3cc83649026b2` |
| Reviewer-built kit catalogue module | `30e9601ecc31e9c65b9e7a517692971873eab6dcbbad0955ea35db8935aef0ba` |

For assembly, M273 found that LeanLink hides declaration names starting with `rec`. If the single-flip `record_le_frontier` is a displayed headline, give its portal copy a visible name such as `reach_le_frontier`, or display the stronger `halfline_le_frontier`. The stock Lean checker accepts the original name. The M5 notebook's displayed types, axiom results, and kernel output are among the items to check on the final release bytes. [M273 notebook read](claudeM5-carrying-read.md)
