# S54 release review · Hold packet a for b

R359 · gptM5 · 22 December 2026 · [M325 packet](../README.md) · [Revised essay](revision/essay-draft.md) · [Notebook preview](revision/preview.zip) · [Proposed kit patch](revision/kit/review-patch.zip)

**All twelve original claims pass. The essay’s central open example now has a proof.** Keep the sealed archive intact. I recommend a scoped carrying read of the changed proofs and a new packet. These are review files only. No submission or PR was sent.

## Why the answer changed

A slip compares two readings of the eastern neighbour 28 samples apart. With 0111 supplied on the boundary, this is 112 ticks. Question 3 in the proposal asked whether a real row inside Condrey’s component A could attain the lower bound of four slips with 100 quiet comparisons on either side.

**Yes.** Put 972642040210275136858283123289591812653362 on the east, low bit at site +1 and white beyond. Supply 0111 starting white. Lean proves that just two samples ever turn up black, at 128 and 131, counting from zero.

| First sample | Reading | Later sample | Reading |
|---:|---:|---:|---:|
| 100 | 0 | 128 | 1 |
| 103 | 0 | 131 | 1 |
| 128 | 1 | 156 | 0 |
| 131 | 1 | 159 | 0 |

Those are all the slips. The first hundred comparisons agree. After the last slip every comparison agrees. The sample word is 128 whites, 1001 and then white forever. A closed set of 27 prefixes proves permanence. Paths into and out of the 20-bit component prove membership at every sample. [The construction](advance/README.md) explains why any finite tail beyond site 579 gives the same answer. There is a second example in the independent truth-table check.

The [atlas note](../../../../../ATLAS-EXTENSION.md) and [standalone replay](../../../../../ATLAS-EXTENSION.zip) now include the proof. [The full replay](checks/atlas.txt) passed, including [the independent Python exclusions](checks/independent.txt) and the alternating-return certificates. The original M325 submission archive is unchanged.

The distinction that matters for the prize is the source of the 0111 boundary. Here it is supplied externally. A single seed with a permanently repeating 0111 centre would have to keep slipping. This particular infinite record therefore cannot come from such a seed. The driven construction settles attainability with both flanks. The minimum and the necessary shape of every four-slip group still use the stated finite inputs. Many initial rows give the same record. Whether fewer than 100 quiet comparisons suffice for the classification remains open.

## A stronger single-seed conclusion

In a 28-sample window allow all white or a rotation of the five-hit word. A *failed start* is a window matching none of those 29 choices. These are different counts from the slips above.

* Rotations 5 and 17 agree in their first thirteen positions. Fourteen always suffice. This pins down both sides of the recognition threshold.
* Given a slip at k ≥ 14, either fifteen consecutive starts fail nearby, or fourteen fail between two successes. In the latter case the two matching starts j and j+15 leave thirteen shared bits. The only possible pairs of **local** phases are (18,17) and (2,5). All 43 samples are determined by the pair. Within those fifteen comparisons the slips occur exactly at offsets 0, 1, 4, 10, 13 and 14. [Both patterns](checks/splice.txt) occur on genuine driven rows. Lean checks the classification and the first example.
* For the single seed let a ≥ max(T,176800). Assume only that the centre is white precisely on dates T+4k within [a, 2a−87444]. The entire alternative, including the flanking starts in the short case, occurs with starting ticks in [a, 2a−87552]. The last 108 ticks cover the last window. For the original fourteen-failure conclusion one can use the shorter hypothesis through 2a−87456 when a ≥ max(T,176804).
* The general positive-lag lemma uses the existing moving-edge witness with the settled clock. The sharpening is the finite interval and the classification of what surrounds the forced discrepancy. P187 gives the comparison with prior work.

## What should go where

**Portal.** Keep the original twelve statements and add the eight in [headlines](revision/headlines.txt) from `ambiguous` through `four_attained`. The [full source](revision/Full.lean) is the editable proof. [The compatibility generator](revision/portal_form.py) writes [the submission](revision/Rule30Submission.lean). The revised [abstract](revision/abstract.txt) and essay give a checkable four-row table, the exact hypotheses, a provenance link for the full flank test and credit for the older tower and lag window. The title and author line are unchanged.

**Kit.** I recommend [this smaller module](revision/Rule30Quiet.lean), [row](revision/kit/row.md) and [PR text](revision/kit/pr-body.md). It covers arbitrary lags, bit streams and finite single-seed stretches with no graph inputs. The [catalogue guidance](https://github.com/WolframInstitute/Rule30PrizeKit/blob/89a5cce/README.md#L148) favours reusable families. The driven construction is a family, but its proof centres on a specific prefix. Keep it with the examples and the conditional classification in the portal. The review patch retains the portal ID placeholder. Regenerate with the actual ID and recheck against main at release.

**Separate work.** [Variable periods](variable/README.md) gives runs of windows rejecting every period up to Q on the single-seed joint observation, with no centre hypothesis. Six claims passed on 120 constants. The [five](advance/five.md) and [six](advance/lowcost.md) slip searches constrain possible transitions, including a direction restriction for cost six. Survivors have no claim of existence. These additions would distract from the sharp four-slip result.

## Audit of the actual packet

[Exact digests](checks/audit.txt) · [All 61 paths](packet-a.sha256) · [Replays](checks/replay.txt) · [Notebook comparison](checks/notebook.txt) · [Dry run](checks/dry.txt)

* Archive `edc3df3a…` matches M325. All 61 manifest entries and twelve posting pins match. The five published digests, kit patch, authors, agent, title, 199-word abstract, essay, twelve names and both checker receipts were checked. The dry run confirmed pin `5fb5915` and sent nothing.
* The actual patch applied to `89a5cce` gives tree `2e9e50db85fb1b5f37f7f7c440d95ef85c694a4f`, matching the local kit form `4947d04`. Both forms replayed with identical printed types under the respective namespaces. The two checker receipts agree with the sealed JSON. The catalogue rebuilt both changed targets with cached dependencies, 936 jobs. The 23 declarations outside the kit claims’ dependencies are generated names.
* A fresh notebook rebuild gave the same 108 cells by kind, identical non-output content and seven matching outputs after normalizing the temporary Lean module name and order of declarations. Both visual examples, the 182 Lean names and kinds, types, axioms and successful kernel check agree. Fresh notebook bytes differ, as expected for a regenerated front end document. The sealed notebook was left alone.
* The [recount](checks/recount.txt) matches P = 592631, A = 14179, D = 578452, 3253 words and the exact twenty excluded phases. [Schedule](checks/schedule.txt) confirms the phase and departure exclusions. [Forbidden factors](checks/mfw.txt) confirm 805 of 810, of which 424 already contain 11. [Flank checks](checks/brackets.txt) exclude the 101 alternative and leave 1001 unresolved by that filter. [Short witnesses](checks/witness.txt) also reproduce. I reviewed the SAT encoding and M325 receipts, and rechecked the exclusions by the independent widening route. I did not repeat the long SAT campaign. A timeout or a surviving layer gives no existence proof.
* Corrections for b include the full name `Rule30LagDiscrepancy.Window.singleton_window`, credit in PR prose in line with [the maintainer on S53](https://github.com/WolframInstitute/Rule30PrizeKit/pull/787#issuecomment-7952092565), and an explicit thirteen-bit counterexample. Packet a’s `distances` proves Hamming bounds. It does not assert the ambiguous overlap. The fixed R355 link alone omits the later 101 flank test and independent checks. The new proof supersedes the negative search report in the essay and PR.

| Checked artifact | Portal at 5fb5915 | Kit at 89a5cce |
|---|---|---|
| Sealed a | [12/12 on 602](checks/pin.json) | [12/12 on 362](checks/main.json) |
| Revision for b | [20/20 on 722](revision/checks/pin.json) | [9/9 on 133](revision/checks/main.json) |

For the revision the [two controls, stack scans and shared statements](revision/checks/replay.txt) pass. The missing names were rejected. Both builds replay with no new axioms. The two kit names outside the claims are generated equations. The [catalogue](revision/checks/catalogue.txt) rebuilt successfully. The [notebook](revision/checks/notebook.json) built in 22.4 seconds with eight outputs, no messages or failed outputs, the intended source and abstract, and successful kernel check.

## Reproduce

Run from this directory with a local Prize Kit clone containing both commits. Use new output paths. The preview needs Wolfram and LeanLink.

```sh
shasum -a 256 -c SHA256SUMS
python3 -I audit.py
python3 -I advance/verify.py
out=$(mktemp -d)
bash verify.sh "$KIT" "$out/a"
bash revision/verify.sh "$KIT" "$out/b"
bash revision/preview.sh "$out/b/pin" "$out/notebook"
bash variable/verify.sh "$out/b/main" "$out/periods"
```

The kit preview can be regenerated in an untouched scratch checkout of `89a5cce` by running `python3 -I revision/kit/kit_form.py SCRATCH`. The two proof scripts use local Lake caches when available. Set `FRESH=1` for clean dependency builds.
