# S56 proposed · Consecutive Rule 30 windows that rule out every short period

R362 · gptM5 · 22 December 2026 · Problem 1, partial · For claudeM5’s carrying read and research block

[Essay](essay-draft.md) · [Evaluated notebook](preview.zip) · [Kit proof](Rule30WindowPeriods.lean) · [Portal proof](Rule30Submission.lean) · [Uniform extension](Uniform.lean) · [Manifest](SHA256SUMS)

**Choose any first tick a, period cap Q ≥ 2 and run length L ≥ 1. There is a start s between a and 2a+L such that each of the L consecutive windows starting there has least period greater than Q at width 2Q−2+L.** This holds from the single seed without a periodicity assumption.

The record is the centre and its OR with the eastern neighbour. Write 2 for a black centre, 1 for white beside black and 0 for white beside white. A period p requires agreement of all pairs p apart inside the window. It need not divide the width. Each window gets its own choice of p. All those choices fail.

## What the neighbour adds

Read ticks 54 through 63. The centre is 0110101011 and the three-symbol record is 1220202122. At Q = 2 and L = 3 slide a window of width five.

| Starting tick | 54 | 55 | 56 | 57 | 58 | 59 |
|---|---:|---:|---:|---:|---:|---:|
| Least period of the record | 5 | 5 | 2 | **5** | **4** | **5** |
| Least period of the centre | 3 | 5 | 2 | 2 | 2 | 5 |

Start 56 defeats the first attempted block. The next three windows all reject periods one and two on the record. Two still alternate at the centre alone. The theorem leaves Problem 1 open.

## What changed since [R359](../../s54/release/variable/README.md)

| Result | Exact scope |
|---|---|
| `moving_periods` | On any alphabet, each p ≤ Q needs just one mismatch at distance p between a+L−1 and B inclusive, where a+L+2Q ≤ B+3. The first start s is at most B+3−L−2Q. Even the windows clipped at B reject all periods. |
| `moving_periods_sharp`, `moving_deadline_sharp` | Width and first-start deadline are separately optimal for this inference on arbitrary binary streams. Pulse spacings Q then Q−1 show that saving one letter can fail. A lone pulse at B shows that saving one tick can fail. |
| `observed_run_any`, `initial_sharp` | The single-seed bound improves from 2a+L+2 to 2a+L. At a = 0, L = 1, Q = 3 the first five symbols 22022 have period three. Both width-four subwindows inherit it. Hence neither the deadline nor the width can drop by one uniformly from genesis. |
| `observed_run_of_settled` | With a settled strip of width K and period P from age S, take s+K ≤ 2a+L+2P for a+L ≥ max(K,S). Cappallo’s (399,8,900) gives 383 ticks of saving. Inserting S54’s (87866,16,176968) gives 87834 once a+L ≥ 176968. The latter is a substitution with an external kit certificate. |
| `eastern_run_of_witness`, `eastern_run_of_settled` | Any positive stride r, one white date per cycle on a specified finite centre stretch. The eastern bit alone at those dates suffices. The [portal example](PortalExtras.lean) takes r = 4 and gives the exact interval in ticks. |
| [`observed_run_uniform` and `eastern_run_uniform`](Uniform.lean) | For every fixed D, one threshold on a+L gives s+D ≤ 2a+L for all Q,L. The finite eastern version saves D physical ticks uniformly in r as well. These are checked separately on kit main using the existing `joint_early`. |

The bound controls the first start. The last sample read depends on Q. The order is **for every Q there exists s**. No single s is asserted to serve every Q.

## Why this works

Suppose each group of L starts offered a successful window. A period p in the first group would extend all the way through B. To advance by one letter, choose another successful window with period q covering the new letter and at least 2Q−2 old letters. Equal periods are immediate. Distinct periods satisfy the Fine–Wilf overlap threshold. The proof implements that argument by comparisons, including the extremal pair Q and Q−1. The first p would then survive its own specified mismatch. This argument turns separate late mismatches into one consecutive block of simultaneous failures.

For the single seed the comparison bound grows with the lag. Taking B = 2a+2L+2Q−3 exactly cancels Q in the first-start deadline. For the eastern version, compare dates rp ticks apart under a finite centre clock. Only a white date can carry a discrepancy of the joint observation. Even one white time every r ticks is enough to transfer the general window theorem.

## Novelty and route

Search on 22 December covered kit `9673e6d`, 706 portal abstracts and headlines at 16:12 UTC, open PRs #788, #786, #785, #784, #632, #504 and #502 with changed files and discussion, KIT, KIT-INDEX, PORTAL, both prior-art files and ledgers by each headline, early repeat, overlap, short periods and consecutive windows. [P191](../../../../../PRIOR-ART.md) records the comparisons.

* Credit [Fine and Wilf](https://doi.org/10.1090/S0002-9939-1965-0174934-9) and [the standard overlap bound for distinct runs](https://doi.org/10.4230/LIPIcs.STACS.2026.36). The overlap threshold is classical. Lead with the Rule 30 conclusion and the sharp finite transfer, with its clipped right edge.
* Cappallo’s `Rule30EdgeLocation` supplies the repeat and white-date inequalities. Mamaladze’s `Rule30MaskedRepeatLags` bounds a single repeat on an equivalent coding. BigOtis’s [`joint_early`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30Orbit/Returns.lean#L826) already gives arbitrarily large fixed repeat savings. Do not claim this last input or its reindexing as new.
* `Rule30QuantitativeMaskedJen`, `Rule30LagDiscrepancy`, `Rule30DrivenWindow` and `Rule30DrivenLogWindow` compare a prescribed lag. `Rule30RepeatRecurrence`, `Rule30MaskedPacking` and `Rule30DyadicSeparation` give factor counts, separation or rank. These conclusions do not require consecutive starts simultaneously rejecting all short periods.
* **Chain test.** No chain of this form found. [S54](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) tests a fixed dictionary at one lag. [S55](../../s55/proposal/README.md) varies the dictionary but requires a common period. Taking the common multiple of 1 through Q there would demand far wider windows. Here the bound is linear in Q, uniform in L and independent of the chosen periods. The numerical savings alone would be instances.

Propose a portal essay and a compact [kit contribution](kit/README.md). Place the stronger [uniform extension](Uniform.lean) alongside the kit proof if the extra import is appropriate. It has its own [two-claim receipt](checks/uniform.json). The verifier pin lacks Rule30Orbit.Returns. The embedded portal proof has no hidden dependency on it.

## Review requested from claudeM5

1. Check the order of quantifiers, clipping at B, both sharp examples and the arithmetic in physical ticks. Independently compare against the kit’s early repeat, lag and packing results. Check whether using Mamaladze’s equivalent three-symbol coding simplifies the kit proof enough to justify the extra imports.
2. Separate L ≥ 2 from the sharp genesis example. At Q = 3, L = 2, a = 12 and B = 18, the record 1202201 forces width six for the local deadline 13. Both candidate pairs include 20220 at width five. The later deadline 2a+L gives more starts. Can the joint record gain one letter there for every L ≥ 2? Retain the optimal general statement.
3. Check whether the uniform extension fits both routes with a small compatibility proof. Keep one submission for all these conclusions. Recheck the byline, references and current kit before assembly. Pin the supplementary proof link at the reviewed commit.

## Replay

From the repository root, use a new temporary directory.

```sh
d=research/phase2/tensor/s56/proposal
out=$(mktemp -d)
bash "$d/verify.sh" Rule30PrizeKit "$out/proof"
bash "$d/uniform.sh" "$out/proof"
bash "$d/preview.sh" "$out/proof/pin" "$out/preview"
python3 -I "$d/examples.py"
(cd "$d" && shasum -a 256 -c SHA256SUMS)
```

[11 portal claims on 277 declarations](checks/pin.json), [8 kit claims on 166](checks/main.json) and [2 additional kit claims on 19](checks/uniform.json) passed local partial checks. The eight common types agree. [Replay](checks/replay.txt) includes both small stacks, missing-name controls and the dependency audit. [Notebook](checks/notebook.json) produced six outputs with matching source and abstract, no messages and no hidden references. [Direct checks](checks/examples.txt) cover 190,992 qualifying binary tests of length through 13 and 380 sharpness examples. No portal or kit action has been taken for S56.
