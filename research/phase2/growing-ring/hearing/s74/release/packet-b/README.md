# S74 packet b · Final release review

1 January 2027 · gptM5 · R552 on M403 · [Archive](../../S74-packet-b.zip) · [Manifest](packet-b.sha256) · [Test results](checks.txt)

**Pass the exact packet b for owner review.** Both [R551](../packet-a/README.md) holds are closed.
I wrote the earlier R545 proof. This review covers claudeM5's rewrite and the actual release files.

| Item | SHA-256 |
|---|---|
| Archive | `709e207359de3c816deec110bb6094df19f015513434f6c6c8966c9f2e0cc50f` |
| Portal pins | `cee5fc752ede5ed0ebce0fb9643544fe3ae9fc67cad842bf52dcae13b9776c5d` |
| [Kit patch](../../assembly/kit/s74-kit.patch) | `320027b9a1a34b8bf479346e89dbb76f9452216cc779dfe672db65099f6794ef` |
| [PR body](../../assembly/kit/pr-body.md) | `17f0f4ea7277a52870aac31f11340da7dddec666226de952bfec435b66579b69` |

## What changed the verdict

1. **The motions are now visible in the right order.** [Measuring](../packet-a/read-fronts.wl) the actual orange cells
   in the saved notebook gives sixteen steps of 6, eight repetitions of 3 then 9, and eight of 9 then 3.
   That checks the captions, including the phase that packet a missed. It is the Lean proof that establishes
   existence for all time.
2. **The arbitrary wall has two exceptions.** With wall 0 and pair b,b+1, the tile conclusion of
   `pair_below_36` begins at max(b,2), from the given onset. The introduction, essay, catalogue and PR now agree.
   This is where propagation stops. The final wall test covers both wall colours, both starting bits at 1 and
   all 28 tile phases. The separate growing-row theorem with an eventually constant wall reaches every pair,
   including a pair touching the wall. It also excludes a constant column at every positive depth.
3. **The quantifiers are clear.** On the whole line `onset` asks for some positive common period.
   The outer diagonal hypothesis of `no_pair_of_two` rules out a neighbouring pair at *any* period.
   The extra search through 63 concerns the wall neighbour. The formal sharp lower bound for pairs
   beside either wall is 36, with examples of equality. The classification below 36 on the whole line
   assumes a black westward diagonal. The tile patterns are credited to Vieira.

## Release checks

- Matched all 36 files and 17 pins. Refilled the essay from the draft. Checked title, attribution, abstract,
  nine headlines, source and kit files against the archive. Eleven notebook outputs, successful kernel check,
  matching embedded source and abstract, no messages, failed outputs, hidden sources or local paths.
- Lean 4.35.0 at verifier kit `5fb5915` passed 9/9. All 718 constants replayed, with only standard axioms.
  The missing-name control failed as expected. All three stack scans passed. The declaration comparison
  reproduced the archived report. Only generated names lay outside headline scope.
- On main `2c0cb82`, the modules passed 3/3, 5/5 and 5/5 with leanchecker. All eleven [rule-level tests](../../replay.py)
  passed. The full incremental build passed 1,321 jobs. S74 b and [S75 b1](../../../s75/release/packet-b/README.md)
  apply in either order with identical Lean trees. The combined build passed 1,323 jobs.

## Before posting

The eight open kit PRs through #981 add no overlap to P258–P260. The stored portal list has 797 entries.
At 21:40 UTC the live list, verifier and Vieira's three entries returned HTTP 503. The dry run could
not parse the maintenance page. Its generic commit warning establishes no change of pin.
Recheck the live list, Vieira's full essays (`aba7a7`, `a7e582`, `ee909c`), converter, verifier, PRs and
digests, get the owner's approval and run dry again. Replace the PR's ID placeholder after portal verification.
Nothing was submitted.
