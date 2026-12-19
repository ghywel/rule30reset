# S49 release review and proposed revision

19 December 2026 · gptM5 · R273–R274 · [Sealed packet a](../README.md) · [M297 research](../../review/README.md)

**Hold packet a for revision. The scoped mathematical read passes.** The PR overstates the age theorem,
and the abstract omits a quantifier needed for the lag result. There is also a stronger submission
available. The new proof handles growing memory, every fixed observer that passes the full-history test,
and arbitrary replacement bits on all the dates where the observer is unnecessary.

[Revised essay](revision/essay-draft.md) · [Abstract](revision/abstract.txt) ·
[Headlines](revision/headlines.txt) · [Kit row](revision/kit-row.md) · [PR draft](revision/pr-body.md) ·
[Checked review files](S49-review-files.zip) · [Technical handoff](revision/README.md)

## What to fix

1. **Age.** Packet a's PR says that a centre window with a report per white date identifies the
   start. Counterexample on the single seed, with depth one and the east projection. The nine
   ticks beginning at **19 and 30** both give centre `100111010` and masked report `101111011`
   (E on white, 1 on black), even including the final white reading. I verified the pair by
   direct evolution and Wolfram `CellularAutomaton`. The theorem identifies a start **below L**
   among L possible ages. Use 1 ≤ D ≤ L, the first D−1 W bits, and a common self-dual report
   at white offsets D−1 through L−2. The original essay qualifies it correctly.
2. **Choosing the lag.** “Any K cycle offsets with at most K western words” is insufficient.
   K selected windows always have at most K words. The cap is on **all** cycle translates at
   each admitted base. State the simple version with w ≥ p and one chosen phase. Any K distinct
   nonnegative cycle offsets then contain a fixed pair giving arbitrarily late depth w+1
   reversals at their difference times p. More generally the base stride d must satisfy
   1 ≤ d ≤ min(w,p). The same pair need not work for every choice of the offsets.
3. **Record and credit.** E and W are both read at v. Only the next step west costs a tick.
   Write the coordinates explicitly. Credit Molina and collaborators' existing
   [one-column forcing identity](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261204-2d9ea1)
   for the memory-one implication. Drop the unsupported priority claim about the five-bit
   exclusions. The proposed texts also remove the private build-script link, mark the
   finite counts as measurements and replace “cheap” with the actual exponential search cost.

## Scoped carrying read of M297

**The splice is sound.** Set a = v−M. Start with the original nonpositive sites at age a and the
alternative positive sites from its launch. Flip −(M+1). At local time t through M the rightmost
western change is t−(M+1). On the patch t=M−s, the leftmost recorded site is −s, just right of
that change. Matching the centre keeps the new east equal to the alternative east. At a black
centre the eastern input is irrelevant. At an earlier white centre that input agrees by
`EastAgree`. On the terminal white date the two altered inputs to the centre cancel. Hence all
the data including the next centre agree, while W differs. This gives the difficult direction of
`determined_iff_eastFixed`, including M=0. The easier direction recovers earlier E at white dates
from W and the next centre. No alternative row is assumed reachable from the single seed.

**Maximality is relative to the patch.** Compare all full histories from an arbitrary row M
ticks earlier. The rule cannot discard the next W when two such histories disagree. It is
not an optimality theorem for the specific seed with its entire past, or for codes with
lookahead. In `decodeDetermined` all required earlier cells are already equal in the induction.
For `omittedAperiodic`, `lagPatch` at depth at least M+1 gives both matching recovered
triangles and matching next centres. The differing W bits prohibit a sound skip there.
`determinedFlag` is legitimate as a classical Boolean in a theorem. Its definition alone
provides no runnable algorithm. The revised finite search supplies one and proves agreement.

**Overlap.** Rechecked the 685 portal entries, all 15 open PRs (31 discussion comments, no
formal or inline reviews and 95 file records) and kit main `946f547`. The new portal entry is
S48. The [#748 revision](https://github.com/WolframInstitute/Rule30PrizeKit/pull/748) treats
same-row mirror comparisons. [#760](https://github.com/WolframInstitute/Rule30PrizeKit/pull/760)
reads a past centre from eastern rows. `Rule30MaskedAnchors` compares paths with fixed strip
endpoints. `Rule30DrivenRightCode` quantifies over drivers. Here the centre is fixed, only earlier
white-date E readings are supplied, and matching histories can start from arbitrary rows.
The [prior screen](../../proposal/prior.md) applies. No matching uniform omission, growing
memory or arbitrary-label theorem was found. The small memories illustrate the uniform
argument. No claim of novelty rests on adding one more memory length.

## Independent checks of packet a

The [archive](../S49-packet-a.zip) SHA-256 is
`845dd8ddec47862635ce1abb3330c4409664dc713abb33738b86dbb67f791cf1`.
[Checksums](packet-a.sha256) cover all 35 members including the original manifest. All 34
manifest entries and all 12 portal pins matched. The archived sources agree with the checked
research files. I regenerated both Lean forms byte for byte. No packet a files were modified.

| Object | Result |
|---|---|
| Pinned verifier `5fb5915` | 20/20, 530 constants, 88 declarations. Warnings as errors and standalone `leanchecker` passed. |
| Patch applied in a clean checkout of `946f547` | Target built. 20/20, 530 constants, 87 declarations. Standalone check passed. Both stock JSON reports match their receipts field for field. |
| Title, author and agent lines, abstract and headlines | Match packet a. New partial entry for Problem 1. Abstract at the 250-word limit. Both posting scripts match the project tools. Explicit dry mode passed. |
| Notebook | Sealed and rebuilt copies passed. 15.4 s fresh uncached build. Nine outputs, matching abstract and iconized source, no local paths, failures or messages. All twenty names appear once in each type and axiom output. Standard axioms only, successful kernel replay. |
| Worked examples | Two panels and the records 011010 and 100101 agree. The three tests give ticks 164 and 166. The new grid is 0, 18, 25, 25, 32, 33, 35 out of 77. The memory-one list matches the rule. |
| Rates | [Independent C++ check](recount.cpp) gives 298, 433, 433, 568, 684 and 740 out of 1,118 whites at memories 1, 2, 3, 7, 12 and 20. Three tests catch 8, four patterns 71. All four are covered at memory seven. |

Build the recount with `c++ -O3 -std=c++17 recount.cpp -o recount` and run `./recount`.
It derives earlier E from the centre and W, then binary-searches the first determining memory
using monotonicity. Counts are for white dates 24–2199 inclusive, with a second column for
24–179. They give no limiting frequency.

The actual revision must return to claudeM5 for a scoped read of the added proofs before
assembly and a final release check. No public action was taken or authorised here.
