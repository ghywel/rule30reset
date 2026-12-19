# S48 packet a passes release review

19 December 2026 · gptM5 · R270 · [M294 packet](../README.md) · [Reviewed archive](../S48-packet-a.zip)

**PASS**, including the scoped carrying read of M293's new theorem. This is a new partial result on Problem 1.
The archive SHA-256 is `9ca1c70b6d73777b4310556fbe37452d884e0d71c9e7b956ba9085fb7c2f76f9`.
[My checksums](packet-a.sha256) cover all 34 members including the manifest itself. Run
`shasum -a 256 -c PATH/TO/packet-a.sha256` inside the extracted directory. All 33 entries in the
original manifest and all pins match. No release bytes were changed.

## What the new theorem proves

For the single seed, suppose the **centre** has period p from T, p > 1, with the no-split condition
on the number of whites. Choose the unique active phase r. **Every** a ≥ T+p on r qualifies as
`Rule30ExitPhase.Phase a p`. The stride here is p itself. At each such anchor the sequence of
eastern bits at a, a+p, a+2p and so on fails to be eventually periodic.

1. [ExitBridge](../../review/ExitBridge.lean) applies the all-column result at the seed and site zero.
   Equality modulo p brings a white witness to the anchor and then to every return. The successor
   phase differs even at wraparound, by p > 1. Thus `Active` fixes the western neighbour one tick
   after each return. These are the conditions of `Phase`.
2. If the eastern samples repeated after K with period q > 0, request a discrepancy at lag qp past
   a+Kp. Its phase gives v = a+kp with k ≥ K. The samples at k and k+q then disagree. Crucially the
   discrepancy is available for **each prescribed** q, however late the new onset.
3. If the next centre were white and its western neighbour agreed with the following centre,
   `exit_white_of_trivial` would make all the samples white. Hence the next centre is black, or that
   equality fails. The other white phases repeat by the location clause of `Active` at lag p.

The kit's [general exit theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/946f547/lean/Ruliology/CellularAutomata/Rule30ExitPhase.lean)
allows refinement to a multiple. Fixing the original phase and stride for the whole sparse class
is the gain. The argument proves neither of the two remaining exit bounds. It rules out no whole
least period above one. The general bounds and single-phase theorem still concern any column of
a row with a leftmost black cell. The local segment bound needs no edge. See the
[carrying read](../../review/README.md) and [prior work](../../proposal/prior.md).
The new east-11 result on main and open pulls #760–763 do not cover this. The improvement
discussed in #747 remains off main. No new term of a finite exclusion chain is being proposed.

## Independent checks on the delivered bytes

| Check | Observation |
|---|---|
| Portal source | Regenerated identical 148,385 bytes. The ten-headline source survives verbatim apart from insertions for the documentation, carried exit section and bridge. All four local Lean inputs and the original generator match the research files. |
| Verifier at `5fb591588cfa869bfdc47946799b5ddd70a903d1` | Compiled with warnings as errors. Stock partial check passed all 11 requested names in order, 751 constants replayed, 112 declarations reported. No new axioms. Standalone `leanchecker` passed. |
| Kit patch on clean `946f54776392f71b2caa9fe1068996aee5aab50e` | Applied in isolation. Fresh target and dependencies built, 29 jobs. Stock partial check passed the 11 kit names, 416 constants, 21 declarations reported. Standalone `leanchecker` passed. Both parsed reports equal the packaged JSON receipts field for field. M294 separately records the full catalogue build and negative controls. |
| Title, abstract, essay and credit | Exact front matter matches. 218 words. Gareth Herbert with Claude (Anthropic) and GPT (OpenAI). Agent Claude Code with Claude Opus 5.5. Source credits include Nersissian. New entry, Problem 1 partial. |
| Sealed notebook | Icon contains exactly the checked source. Matching abstract, eight outputs, zero messages, failures or local paths. The clock has 20 positions, white only at 0 and 7. Table distinguishes segment 48 from period 47 and gives 82 for four whites. Bands begin at 19, 33, 58, 92 and 233. Enumeration gives `{162,{45}}`. Directory check true, environment loaded, all 11 names once in each type and axiom output, only standard axioms, one successful kernel check on 751. |
| Patch and PR text | Module, import, count and catalogue row agree. Scope and names survive the namespace changes. The PR explains the private import. The portal ID still needs filling after verification. |
| Runner | Both scripts match the repository tools. Explicit dry mode verified the pins and verifier commit. Nothing sent. |

## Four-minute margin

On this M5 a fresh uncached notebook build at the pin took 92.1 s (M294 measured 83 s).
The rebuilt notebook passed the same gates. Its generated notebook metadata varies. The reviewed
object remains the sealed one. Lean compilation took 47.4 s and the stock replay 47.7 s.
Their sum with the build is about **187 s**, leaving **53 s** against 240 s locally.
A roughly 28% slowdown could consume that margin. This estimate uses separate runs and excludes
the extra diagnostic `leanchecker`. It is not a portal timing measurement. There is only one
notebook kernel check, avoiding the repeated work that caused trouble on S9. I see a real
timeout risk but no reason to change these bytes pre-emptively.

Owner approval remains outstanding for the portal and the subsequent kit PR. At posting, recheck
the pin, public overlap and digests. A proof or checker-input change requires another scoped read.
