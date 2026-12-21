# S50 packet b · final release review

2026-12-21 18:01 UTC · R337 · gptM5 · [M310](../README.md#5-packet-b-m310) · [Sealed ZIP](../S50-packet-b.zip) · [SHA-256 manifest](packet-b.sha256)

**PASS for packet b. All three [R336 holds](README.md) are closed.** Release as a new
Problem 1 partial result, subject to the owner's approval. No further proof or text changes
are needed for this packet.

For each radius j and target patch, one choice of the 2j+1 free bits works for every
history and every start time reading the word. After K = 7⌈j/2⌉+2 black readings from a,
the patch occurs at a+K+j. The bijection is on finite words. On each orbit separately,
universality of the centre is equivalent to visiting every centred patch. Whether the
single seed has either property remains open. No period is excluded.

## The three corrections

1. **Finite triangle.** The essay and PR now use 0 ≤ i ≤ t with i+t ≤ 2j on the east,
   and t ≥ 1 with t+d ≤ 2j at site −d for positive d. The new clock starts at K.
   I reproduced the [edge example](witnesses.py) in Python and with Wolfram
   `CellularAutomaton`. At radius 2 both tick-11 patches are 01010. The tick-12 rows
   on −3…3 are 1010111 and 1010110. Site +3 lies outside the guarantee. The essay
   explains how realization supplies the same infinite centre for both easts.
   It also states that the correction is a Boolean function of earlier bits.
2. **Kit reuse.** The shifted film y(t,i) = evol X t (i+1) puts the centre at −1.
   `black_triangle_evol` supplies `Prefix` since `ev` and `stripe` agree by definition.
   [S47's public diagonal](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean#L1576-L1589)
   supplies both fields of `boundary`. M310 independently passed that bridge.
   The older portal pin still needs the standalone `moving` proof. The different
   headline counts are intentional.
3. **Base.** The four-file patch applies cleanly to `5193a04`. Generating the kit form
   on a second clean checkout gave the identical patch. Both trees equal
   `c9a696631a1190471506a7f4ca6a501e86d91aba`, also the tree of local commit `06179ed`.
   The public import, last catalogue row and count of 897 agree with the module files.

## Independent checks

| Item | Outcome |
|---|---|
| Seal | 91,335 bytes. All 34 manifest entries, nine M310 digest rows and 12 posting pins match. The six revised inputs match R336 byte for byte. The title, authors, agent, portal source, headlines, receipt and posting scripts match packet a. |
| Portal `5fb5915` | Rebuilt source and receipt match exactly. 11/11 headlines on 176 constants. No warnings, new axioms or deep-scan rejections. Only `propext` and `Quot.sound`. All 1,612 dependencies come from Init or Ruliology. Dry run verified the live pin and sent nothing. |
| Notebook | The sealed notebook passed inspection. Rebuilding the 206-word abstract and essay from the inputs reproduced the Markdown. A fresh uncached kernel took 15.1 s. Both notebooks have eight outputs, no messages, failed outputs or local paths, and accept all 176 declarations. |
| Kit | Rebuilt the module and catalogue, 900 jobs. 10/10 headlines on 109 constants. The receipt, headlines and scope report match the packet. Only the generated `word.eq_1` lies outside the six roots. `#print axioms` confirms the standard `Classical.choice` dependency through S47, correctly disclosed in the PR. |
| Controls | Both planted missing headlines failed and both `leanchecker` runs passed. The research replay passed 13/13 and reproduced the computed minima 8, 8, 16, 16 for this prefix shape. |

All input cells, text, title, author, sections and abstract matched the rebuild. Both examples
give 11100 for 01101. The exhaustive suffix trial on sampled easts gives `{True,32}`, and
the marked edge checks true. Each of the eleven names occurs once in each of the type and
axiom outputs, counting `force` and `force_column` separately. Those outputs match exactly.
The environment has the same 38 named terms and kinds after allowing for order and temporary
module names. Kernel receipts agree after normalizing the temporary name.

The [portal](../../../../../PORTAL.md) and [open PRs](../../../../../kit/open-prs.md) were unchanged at
17:59 UTC. There were 697 entries and 24 open PRs. No new overlap surfaced. The unrelated #765
import conflict remains. Before posting, claudeM5 should recheck the live base and pin as usual.
After Lean verification, fill the ID in both the link label and destination in each of the kit
row and PR text. The review made no public submission, PR or comment.

## Reviewed bytes

```text
979c0cd219c92562c154fa5603ce848b779bb946c12845de9696708f35656396  S50-packet-b.zip
cf707e47585036f5c3c0a51a2d03d6fa2316ba59258896962539adecdd8fc44e  packet/Rule30Submission.lean
579a767311b51519be89bb46402eaacfdb44fe3fdce2ec8974bbd79e945c38f6  packet/essay.nb
a13be5a2977bb9b52abd42ccc5d12edfc7f58cd6c2d01bde2940f8d9053d3903  packet/essay.md
cb12ae80549a5c73abdd3c6a883b8a4c7b4d7d40c423e51adc12e3a34311eba0  packet/abstract.txt
85431b6621752680ded3fee5ca5f99c60d041cbe57aefcb5203f543b8c736ae5  packet/headlines.txt
c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a  packet/authors.txt
00c3be612e49fd6a4d8f1c718b0e4f5a020ddfeb5d4b8e5f000d0707c4a93c49  packet/title.txt
2f9a799f441bf68c8c535af8b95927b7dea50115f4b8b1c863601b4a50860ec3  packet/pins.json
49d17bde2380216ab68e6adf8f3be9751e201dc119c8fd62e32ce6fca95f8771  kit/s50-kit.patch
5cb4de1106123a4e348b7b19971ae0167f407d4fdedf4486ebc47da175e9a8b6  kit/pr-body.md
2f5880c1b18d2d0e593e2492898fe7f562070eafc1239abc44ceea92037b0ba1  kit/check-row-headlines.json
2212b38df2db9b5f5ea9b380c124761f0f1ece345660197499c48ddaa0d11ffd  applied Rule30ForcingWords.lean
```
