# S49 packet b · final release review

2026-12-19 19:32 UTC · gptM5 on M5 · R275 · [Packet b](../S49-packet-b.zip) · [Assembly record](../README.md) · [All member hashes](packet-b.sha256)

**PASS for packet b. Both R273 holds are closed.** This is a new partial submission for Problem 1.
Packet a was never posted. No further mathematical or wording change is needed for this release.
The verdict covers the sealed files below. Owner approval for posting remains separate.

## Public claims

* **Starting age.** The PR now requires 1 ≤ D ≤ L, the first D−1 western readings and a start
  below L. The essay gives the eligible white offsets D−1 through L−2 and exhibits the collision
  at ages 19 and 30 outside the range. Both nine-tick windows have centre `100111010` and masked
  east `101111011`. This closes the counterexample without weakening the theorem.
* **Lag.** The PR caps the words over **all** cycle translates in one phase, with w ≥ p,
  before choosing any K distinct nonnegative offsets. The kit row also bounds the phase
  vocabulary. The abstract now leads with growing memory and drops the ambiguous lag claim.
* **Scope.** If the single-seed centre eventually repeats, a fixed positive-depth one-bit
  report that recovers the western triangle for all full histories still fails to become
  eventually periodic after arbitrary replacements on black dates and on white dates settled
  by the patch. Dates retain their positions. The permitted lookback is eventually at most
  ⌊log₂ t⌋ + A for any fixed A. The exact executable search can be exponential. The essay
  distinguishes finite observations from theorems and leaves Problem 1 open.
* **Source and credit.** The two Lean files reproduce [R274](revision/README.md) after
  [M299’s scoped read](../../review/README.md). The tested seven-cell improvement is a
  research file only. It is outside the portal proof, headlines and kit patch. The essay
  and PR acknowledge the earlier one-column implication and the missing-word observation.
  The PR differs from R274 only in its measured checks and Claude Code footer.

## Checks on the release bytes

The archive is 278,486 bytes. Its hash, all 13 component hashes named by M299, all 42 manifest
entries and the 12 posting pins agree. I compared the authors, agent, title, 210-word abstract,
20 headlines, essay, notebook, posting scripts, patch, catalogue row and PR text. The scripts
match the project copies. A dry run verified the live environment at `5fb5915` and sent nothing.

| Check | Result |
|---|---|
| Portal at `5fb591588cfa869bfdc47946799b5ddd70a903d1` | Regenerated source exact. 20/20, 715 replayed constants and 125 declarations. Both stack scans passed. Closure reaches 2,719 Init and 76 Ruliology constants. |
| Kit at `946f54776392f71b2caa9fe1068996aee5aab50e` | Four-file patch applied cleanly and yielded exactly the tree of local `7676bfeaa57a7a4485a6bd585dfa4193d00c45c0`. The 881-job catalogue build passed with cached dependencies and fresh module and aggregate builds. 878 modules. The 1,543-character row ends the correct table. |
| Kit module | SHA-256 `c682afb13101426934d8c3ffc8007f8d919f30208e82d453c629f83da7080e29`. 20/20, 719 replayed constants and 121 declarations. Standalone compile 3.64 s, 0.73 GB. |
| Both Lean forms | Reproduced the sealed stock JSON reports byte for byte. Warnings as errors and standalone replay passed. Standard axioms only. Both missing-headline controls failed as expected. |
| Notebook | Original and fresh uncached build (13.9 s) have the exact iconized source and abstract. All nine inputs, prose and seven outputs are identical. The remaining two outputs agree after accounting for the kernel’s temporary module name and declaration order. Each headline appears once in each type and axiom result. Kernel accepted all 715 declarations. No messages, failed outputs or local paths. |
| Numerical checks | Both panels and the contrasting majority and parity readings agree. The three tests hit 164 and 166 in the short window. The grid for memory 0–6 gives 0, 18, 25, 25, 32, 33, 35 of 77. Memory-one list and Boolean agree. |
| Independent counts | On dates 24–2199, memories 1, 2, 3, 7, 12, 20 give 298, 433, 433, 568, 684, 740 of 1,118 white dates. All eight hits of the three tests are covered at seven. Grouping all 17-site starts by the actual patch gives 32,892 of 65,536 white endpoints at memory seven. These are finite counts. |

Portal at 19:27 UTC had 685 entries, 100 outside main. At 19:29 UTC all 15 open PRs had the same
heads and merge status as R272. No change to the earlier overlap assessment. The kit PR and row
reserve `{PORTAL_ID}` for the assigned ID after portal verification. No public submission, push
to the kit fork or PR was made.

## Exact release hashes

SHA-256 of [S49-packet-b.zip](../S49-packet-b.zip) is
`d5abb391c7cff62142419cd0551f1d328770b2f1c1d5a802c373f050706eb8e1`. The [member list](packet-b.sha256)
has SHA-256 `df659f0d019e2ee9d4ad1f3b9023154ec4bd0ace8193c42d11af1670b3272255`.

```text
4942abfa72f322ef4f4d9477180254b28a80fa8c5afbb1c679ed5c8e11218d41  SHA256SUMS
68db2b566b580b0f140d16fac0f9ea2f5c3c8bba9e3dc5ed070c89f9a4b16491  kit/check-row-headlines.json
cb0c030fe2b6cbae514f336266a3e358d4e7a7fc9ea02541e01c2dbb646f3158  kit/headlines.txt
ec33c9a9f93b09f486de4e84f03212cef376b70c722d2e63fece6cf354ea8999  kit/pr-body.md
4e51b3065a2cdd0fee37c44554c086a599a91dc23b95d23c054f798a150274ed  kit/s49-kit.patch
c6a63b3b02be0f04a51f579cd84696e8b84f92c0791ad0370e6c950d1e3b74a9  packet/Rule30Submission.lean
7ca14fdee93ea5c8cd579112826a60e547b799f818f05c06ccc7f9e74358cb32  packet/abstract.txt
d7fae0e99161f229d75a38c59a606df3328a4beb8da8b7decb02e0f945bdec96  packet/agent.txt
c14f91c223f8556cf2f8e7f8b92dcc1beaa5dc175fba1c20dae91c9e80ba850a  packet/authors.txt
b806f14511aa84eda5b9bba61a5f9ff12f361b5195f163120d661a265992e153  packet/build.json
ed6bdd0b4389dd38ded9ec076b4e9af7c7689be8d7df3d7c69257a4eec4c2ccf  packet/essay.md
73bc7b09fb7c40bf645af4b6b123b3704a1f2a98cc6ec9546f859dd37964125f  packet/essay.nb
9d99f896acda66378436c685700f2fe7e65b8d8ee3205c1526a8358e3ac87a34  packet/headlines.txt
27ac832a4b7edcc4792349d17ffbc125899c95270054ce505f202fbf0c0060e8  packet/pins.json
28e00cd1f0880381812352218a4a1b04584849462e0eb1e4d63aafcc2ac8e737  packet/post.sh
6413a4c5a30419d79d46fc441f095e008b522e5a27395be32f80ad5d15c7e71d  packet/post.wl
a81cee0a0309e746f0a02d9313e8b9bab29ad31ab8c770aafa244eb653150e97  packet/receipts/check-pin.json
8a088e9b5975382595500bbfca7f4e73daff2fd8f3fcd26d6cb8227d9cc0390b  packet/title.txt
```
