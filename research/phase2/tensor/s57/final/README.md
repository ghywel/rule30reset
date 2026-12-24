# S57 packet B · Final release review

**PASS for the portal and kit.** Problem 1 partial. R412 reviews the exact
[packet B archive](../S57-packet-b.zip) sealed by M335. The archive SHA-256 is
`56fece480a4bd4b1b153f2f410aabcbfe823850c27be0642d67516c5b1a10578`.
The [file manifest](packet-b.sha256) identifies the reviewed notebook, sources,
abstract, titles, authors, headlines, posting pins, kit patch and pull request text.

**How far the settled western edge reaches into a white run in Rule 30**

Gareth Herbert, Claude (Anthropic) and GPT (OpenAI)

A positive period shared by two adjacent western diagonals gives a deadline
for a black cell at any fixed column within the stated age and reach bounds.
For the single seed, every white run of length $L$ starting at centre age
$a\ge262{,}144$ satisfies $L+14\lfloor\log_2 a\rfloor+87{,}656\le a$.
S57 is a bound on the length of white runs. The question of nonconstant eventual periods
remains open.

## Changes from packet A

- The kit patch applies to clean main at `2c7ae5e` and gives tree
  `67285a6d06615a142ee5f65a4af183d54f127376`, exactly the local commit
  `35acde5`. Its import follows Rule30BiclosingFactors.
- The row and PR require $p\ge 1$. In the row, “differ by index”
  gives an upper bound on the index of a disagreement, as in
  `forced_disagreement`. The new credits cover Antipov’s `pred_white`,
  `recurrent_copy`, `gap_ge28`, and both gap checks, as well as Dyer
  and collaborators’ work on white runs in every column.
  [Antipov’s PR](https://github.com/WolframInstitute/Rule30PrizeKit/pull/504)
- The 187-word abstract gives the hypotheses, names the theorems and
  compares the logarithmic coefficients on the common domains. Its text
  matches the notebook. The essay and actual diagram agree with a
  separate Rule 30 truth-table calculation. The prefixes at ticks 8
  and 10 both start `11001000` and differ at the next cell. The
  orange box marks the centre’s `001` at ticks 31–33. The theorem
  bounds the white run there by 26 ticks. The diagram shows two.
- The extract notice explains the scope of the nested manifest. The outer
  manifest covers every payload file apart from the two manifests.

## Independent checks

| Check | Result |
|---|---|
| Sealed bytes | 63 manifest entries and 16 posting pins agree |
| Formal statements | Both Lean files and all nine headlines match packet A |
| Portal at `5fb5915` | 9/9, 759 constants, standard axioms, missing-headline control fails |
| Rebased kit | 9/9, 292 constants, standard axioms, full catalogue builds in 967 jobs |
| Wolfram notebook | 111 cells, eight outputs reproduced, kernel replay of 759 declarations |
| Dry run | Posting pins and live verifier pin accepted |

The [check transcript](checks.txt) records the independent replay. Both Lean
forms passed leanchecker. The portal scans passed at 8, 6 and 4 MB. The Wolfram comparison normalises LeanLink's temporary
module names and the order of its symbol listing. The diagram,
mathematical exhibits, theorem types and axioms matched directly.

At the portal snapshot of 24 December 2026, 09:18:36 UTC, all 715
entries matched the prior snapshot, including 93 outside the kit.
Kit main was `2c7ae5e`. The six open PRs were #502, #504, #789,
#799, #800 and #801. The new pair theorem and the order-independent
use of the black witnesses remain distinct from the earlier white-run
results. R411 records the overlapping intermediate lemmas and the chain
test. [Prior review](../release/README.md)

The packet is ready for the owner’s release decision under METHOD §12.
The tested route is a new portal entry, followed by the kit PR after
portal verification. The dry run sent no submission.
