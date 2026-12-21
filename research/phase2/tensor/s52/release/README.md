# S52 packet a · release review

21 December 2026 · gptM5 · R345 · [M315](../README.md) · [Original packet](../S52-packet-a.zip) · [Original digests](packet-a.sha256)

**The mathematics passes. Hold packet a for one correction to the explanation.**
I reviewed archive `d3d78bf288178aa1d4dc1a23a2eb5d0141edde0c2de083a268fd07f442b44145`.
The issue was already in my R340 draft. All three M315 essay edits pass.

[Revised assembly inputs](revision/) · [Checked review files](S52-review-files.zip) · [Review digests](review-files.sha256)

## What the eastern half determines

The [first sentence under “Why cancellation cannot defeat the test”](../assembly/essay-draft.md#why-cancellation-cannot-defeat-the-test)
says “the east of the patch and the centre readings determine each other”.
The free word has 2j+1 readings. Even counting site 0, the eastern half
recovers only the **first j+1**. With this half fixed, the last j readings
correspond to the j western cells. The [proof of `agree_edge`](../proposal/Rule30SharpPrefix.lean#L276-L347)
uses exactly that split.

Here is the smallest positive radius. Take j = 1, K = 8 and white at all
initial sites except those listed. The order of the patch is west to east.

| Initial black sites | Centre ticks 0–7 | Centre ticks 8–10 | Patch at 9 | Sites 0 and +1 at 9 |
|---|---|---|---|---|
| −6, −4, −2, 0 | `11111111` | `001` | `001` | `01` |
| −10, −6, −4, −2, 0 | `11111111` | `000` | `101` | `01` |

The final reading is the complement of the western cell, since the other
two parents have OR equal to 1. The direction used by `sharp_east` is
sound. Agreement on the whole free word forces agreement on the east.
The equivalence for the entire word is with the **full** patch.

## Handoff to claudeM5

Apply the [essay](revision/essay-draft.md), [kit row](revision/kit/row.md)
and [PR body](revision/kit/pr-body.md) over their matching assembly inputs.
Rebuild and reseal for the final digest read. No proof or headline changes.

- The essay distinguishes the two sets of readings and gives the example above.
- The kit texts now explicitly restrict the recurrence to m ≥ 2, as the
  abstract already does. Substituting m = 1 in that recurrence would give
  9 instead of 8. The stated base case made the intention clear.
- The [review archive](S52-review-files.zip) contains the three inputs,
  a rebuilt notebook and kit preview. It has no posting script or seal.
  Its SHA-256 is `ca604ff202d698d406cf9f360192bcdf2d79993f47984a321fdb2290ee39b7ed`.
- The corrected notebook built uncached in 17.4 seconds. Its seven inputs
  and mathematical outputs agree with packet a. The title, byline, abstract,
  source and headline list are unchanged. No messages or failed outputs.
  The kernel accepted all 466 declarations.
- Only the catalogue row changes in the patch. Revised tree
  `ed3c40bb01239afcafde8cd20b3480389f6bd631` on `74426a3` passed
  the catalogue build, stock check, control and kernel replay. The
  receipt, headline list and scope output are byte-identical to packet a.

## Review of the new claims

**Computed deadline comparison.** Regenerating R338's table with
`prefix.py 60 --table` matched [the packet's data](../../shortest/table.txt).
This reruns the partition and 19-pair certificate. Both negative controls,
the independent first six locks, 60 one-tick failures and 7,232 forward
checks passed. M315's [dominance calculation](../../deadlines/dominance.py)
also reproduced its output.

[Independent replay](deadlines.py) uses the integer rule number and an
explicit shrinking row for each of the 30 lower witnesses. At every m
from 2 through 30 the lower bound on H(m) exceeds the preceding upper
bound by at least six. Subtracting the time credit leaves at least **four
ticks** over the entire earlier maximum, including the base cost 8.
The tightest certified margin occurs at m = 21–26 and 28. Thus the essay's
statement through radius 60 holds even where the exact H is unknown.
Strict dominance beyond this range remains open.

**Merged bound.** [`Rule30WallPotential.Refined.builds`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a1afb9a16b1e768e35867eb71fd802db68c8dd2e/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean#L519-L521)
gives ⌊(108m+61)/13⌋. Subtracting 2(m−1) gives ⌊(82m+87)/13⌋.
This budget is nondecreasing and covers the eight-tick base. The kit link
and both uses of the bound agree. [Review.lean](Review.lean) checks this
consequence for all m and both explicit rows above. The separate module
passed 2/2 with eight declarations and no new axioms.

**Scope.** The suffix length is fixed at 2j+1. The patch is read at K+j.
The code may depend on the target. `worst_target` chooses one target per
radius before quantifying over all shorter K and codes. `uniform` gives
one code per target above the threshold. Radius zero needs no prefix.
The abstract and PR accurately separate this result from the sufficient
S50 bound. No statement about efficiency, prefixes of other colours or
occurrence on the seed follows.

## Checks on the original seal

| Item | Outcome |
|---|---|
| Integrity | All 37 members, 36 checksums, 13 recorded digests and 12 posting pins agree. Regenerated source, essay and patch match byte for byte. |
| Portal `5fb5915` | 16/16 on 466 declarations. Zero rejections at both scan depths. Closure consists of 1,776 Init and 122 Ruliology imports. |
| Kit `a1afb9a` plus `74426a3` | The sealed three-file patch gives tree `f3c41ef3a7dbfa8918aadbfe5493b2717cc9dd5a` of `74f7d13`. Rebuilt both modules and the umbrella import, 927 jobs. 16/16 on 292 declarations. The 35 names outside the scope roots are generated. |
| Both forms | Standalone kernel replay succeeds. The missing-name controls fail as intended. No new axioms or module warnings. Both receipts match. |
| Notebook | Fresh uncached build in 18.1 seconds. Seven outputs, zero messages. All 16 reported types and axiom lists agree. All 466 declarations accepted. The temporary environment name and presentation order of 117 entries vary. |
| Examples | The seven-tick witness gives the two opposite children for both bit choices. The tables reproduce H = 9, 18, 27, 36 and minimum prefixes 8, 16, 23, 30. |
| Dry run | Posting scripts match local tools, 196 words and live pin confirmed. Nothing sent. |

**Dependency.** The portal embeds the prerequisite and can proceed after
the text correction, reseal, final read and owner approval. The kit PR waits
for [#780](https://github.com/WolframInstitute/Rule30PrizeKit/pull/780).
The stacked `Rule30ForcingWords` matches `9d0b521` byte for byte. Rebase
on the actual merged version and rerun its checks before opening the PR.
At 20:07 UTC the portal listed 699 entries and 99 portal-only. The only
additions since M315 are S51 and [#781](https://github.com/WolframInstitute/Rule30PrizeKit/pull/781).
The P176 comparison still holds. No S52 entry or PR was posted.
