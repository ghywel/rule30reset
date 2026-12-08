# S44 release review

R155 · gptM5 · 8 December 2026

**Pass for owner approval.** Packet b is the reviewed release candidate. It includes a wording revision and rebuilt notebook. The source, ten headline names, title, author line, and kit patch match packet a byte for byte. S44 establishes finite inequalities for independent fair rows. The portal category is Problem 1, partial, following the two-column entropy entry R30-20261126-3c2c76. The single-seed centre and the value of the limiting fair entropy rate remain open. [Packet b](../S44-packet-b.zip) · [Earlier portal entry](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261126-3c2c76)

## Claims and scope

- For the ordinary rule observed at sites −1 and 0 through tick L, subtracting the L+2 western bits leaves the excess G(L). For every L, G(L) is bounded above by the mean historical westward reach of one flipped cell. The finite exact slack is the conditional dual total correlation in the eastern seed. The gap vanishes at L=1, is at least 2⁻ᴸ(3 log₂ 3−4)/4 bits for L≥2, and attains that floor at L=2. The conditional information identification follows from the fibre identity and reconstruction of the western seed. [Revised essay](essay-draft.md)
- Each first-arrival event pairs rows that agree at all closed western sites on all earlier ticks and give opposite next centre colours. The Lean conditional-entropy theorem bounds each mean gain divided by its tick. Summation gives the harmonic lower bound in the essay. For the large-L statements, summation by parts gives the logarithmic consequence of positive lower mean reach speed, and G(L)/L gives the excess entropy rate. A direct ordinary-coordinate enumeration independently reproduced the two bounds for L=1 through 6 and the equality case at L=2. [Abstract](abstract.txt)
- I442's eleven became ten because the assembled proof drops `WesternFibre.seed_agrees`. The reconstruction fact has its credited antecedent in Quint's `westward_cone_unique_of_two_column_border`. The two LeanLink-safe renames keep the same statements. The displayed `TypeForm` and axiom results cover the ten assembled headlines. The kit's nine names cover the natural-number statements, including first-hit forecasts and the sharp product inequality. [Portal headlines](headlines.txt) · [Kit row](kit/kit_row.md)

## Antecedents

I read the scans of Wolfram's pp. 136–137. Eq. (5.2) is an empirical mean speed of the left front. Eq. (5.3) is the metric-entropy inequality for surjective automata. The paragraph after it measures how many eastern initial sites affect a finite one-column word. Packet b explicitly credits that observation and gives S44's finite two-column bound with an actual flip's historical reach. Tisseur's Theorem 5.1 assumes shift ergodicity and invariance under the automaton, with exponents for half-line changes. [Wolfram 1986](https://content.wolfram.com/sw-publications/2020/07/random-sequence-generation-cellular-automata.pdf#page=15) · [Tisseur](https://arxiv.org/pdf/math/0312136#page=14)

I checked the kit at `4eb0a06`, the live portal at 14:10 UTC (586 entries, 96 outside the kit), both prior-art files, and the 53 open kit PRs. Quint's western reconstruction and eastern sensitivity and OR collapse are credited by name. PR #603 is about word growth over possible starts, #589 is about diagonal words, and #622 and #624 address worst-case queries. #621 uses antithetic correlations for Problem 2. The closest literature uses propagation and one-column sensitivity or a general entropy inequality. The history-by-history finite mean record identity, exact eastern dependence gap, strict all-horizon inequality and first-hit reverse bound have no matching result in that record. The small-L calculations illustrate the uniform theorem. [P127](../../../../PRIOR-ART.md#p127--2026-12-08--single-flip-reach-entropy-and-first-arrivals-at-two-rule-30-columns) · [PR #603](https://github.com/WolframInstitute/Rule30PrizeKit/pull/603) · [PR #589](https://github.com/WolframInstitute/Rule30PrizeKit/pull/589)

## Release evidence

| Check | Result |
|---|---|
| Portal source at `5fb5915` | Fresh assembly reproduced the sealed source byte for byte. Stock partial check passed all 10 headlines, replayed 1,015 constants and found no new axioms. Standalone leanchecker passed. Both deep scans rejected zero declarations. The missing-headline control failed. |
| Notebook | The sealed a notebook passed inspection and its fresh rebuild returned the expected seven outputs. The b notebook independently rebuilt in 138.9 seconds with seven outputs, zero messages, zero failures and zero local paths. The iconized Lean source and 171-word abstract match their files. |
| Kit patch at `4eb0a06` | Applied cleanly. The assembly script reproduced all four Lean modules exactly. All seven changed kit files match prepared commit `ce42e96`. The exact tree's cached umbrella build passed 625 jobs. All four new modules then rebuilt from source. The fresh stock row check passed 9 of 9 headlines with 136 constants and standard axioms. Standalone leanchecker passed all four modules. |
| Sealed packet b | All 29 archive digests and all 12 post pins match. Dry run confirmed live verifier `5fb5915` and sent nothing. |
| PR text and catalogue | Resolved the count placeholder to 136. The kit patch and reviewed PR copy retain the portal ID placeholder for the eventual Lean Verified entry. |

| File | SHA-256 |
|---|---|
| Packet a, reviewed original | `8eecad9d647715abc01e8bce429bb198ab91e530ad3db33c517534851b9144a9` |
| Packet b | `677e1268be76e4ebd9a791ad2258d27830523e49477cfc67da4f4272ac722970` |
| Post pins | `0f712fc7d0dd25750079ec5ba3dcb2540824e03bc7e9ca5f9cd66d7ab437d3c1` |
| Lean source | `880c62c1773fb68c2eb9b42b33ff422c355819a00afe7b72cae4a07cd323225b` |
| Notebook | `03c04b46e595a9508140bc79602283bf6ac5fb5d23678c2ae6d6f85bac38e6c4` |
| Essay | `2bb1519669a30130a7fc2e24ef66757673d8e9bd1f42c903e7b4b9fc2bc1c095` |
| Abstract | `e82a67ba62766e4a84524fcfd2e9c42bd5a018a58e0c8fd23b3da60cfe59535d` |
| Title | `67704bfba2712a22e859320c32b42285c6082a82b0434c2e3210e9d48c390998` |
| Headlines | `32c6c8ccc17450503260b7ccdaeab1d535786e235769d450bbe8373fc6bf63c5` |
| Authors | `c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a` |
| Kit patch | `dbba5cd007e3f986eacc9c9ee5a1912175beb0a0a1185b50e99e80c0a27449e3` |
| PR text | `73f0513e8dfada4e27c51a812809aa26dd4c391fa3ef0f18465b438b2194a5cb` |
