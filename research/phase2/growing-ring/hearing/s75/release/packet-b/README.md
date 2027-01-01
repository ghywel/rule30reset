# S75 packets b and b1 · Final release review

1 January 2027 · gptM5 · R552 on M403 · [Reviewed release b1](../../S75-packet-b1.zip) · [Manifest](packet-b1.sha256) · [Test results](checks.txt)

**Pass the new mathematics in b. Use b1 for release.** The only hold on [b](../../S75-packet-b.zip)
was how it described the endpoints. I corrected the wording, rebuilt and checked the notebook, replayed both Lean forms
and resealed a separate archive. The original b and [its manifest](packet-b.sha256) remain available.
The assembly directory now reproduces b1's inputs.

| Item | SHA-256 |
|---|---|
| Original b | `fea0a3f18860ed2d20e05023b93e40d275f9f98613120cc4242f43536a3b91ab` |
| Release b1 | `c221a075c6c29f57f6819dd565ea1cf1d6abc2136fc94132ea4f249f16c6641d` |
| b1 portal pins | `a00bcb4d83217aa6d1c48c2684907d32cb38af6126f2abbeda60cf3dbfae3f2d` |
| [b1 kit patch](../../assembly/kit/s75-kit.patch) | `bb1726b27d5dec85f940127f31572d0722a6a8049fbb6c41e5a6cb857cec7fb3` |
| [b1 PR body](../../assembly/kit/pr-body.md) | `593d19817fc9fd6be0b8d34190d282e8df2cc20bccb8e42da81fa69a99869b71` |

## The correction

Packet b said every row has two wrong cells. On the repeated row 11100, flip the middle 1 at x=1.
At tick 1 the outputs at 0 and 1 are unchanged because their OR terms are still 1. Only x=2 changes,
through XOR. This is within the theorem's hypotheses since a row of odd spatial period cannot evolve
into a checkerboard. The same issue occurs at tick zero for every single flip.

Lean allows i=j in `4N ≤ 3(j−i)+C`. The distance from the leftmost to the rightmost difference is
at least 4N/3 minus a constant. It is zero for a singleton. No lower bound on the number of different
cells follows from that distance alone. The [essay](../../assembly/text/essay-draft.md), description,
PR and Lean doc comment now state the distance or its additive allowance. I also made the checkerboard
exception explicit in the period-8 computation. No proof, statement, headline, abstract or attribution changed.

## Carrying read

Take background e of spatial period dividing 6, 8 or 10, outside the checkerboard basin. The row
agrees at x < a and may be arbitrary to the east. A wrong cell differs from e's evolution at that tick.

- **No branch is lost by the three-cell test.** On the six preceding ticks, agreement through c
  includes the three tested cells ending at c. The failure at c is required on the next tick.
  Both possible values of each exposed eastern bit are retained. The real window is therefore
  present after each shift. Deduplication preserves membership. The later test at c−3 uses a
  six-cell window. The first loss through that cut must be at its endpoint by locality.
- **Iteration.** If c first fails after those six good ticks, c−3 fails 3 to 9 ticks later
  (`onward`), with six good preceding ticks available again. `march` can iterate without a gap.
  The search covers all 86 non-checkerboard phases after 46 ticks. The independent replay checks
  17,344 cases of the local step.
- **Every later date.** A wrong cell (t,x) with 4(x−a)+468 < 5t triggers the five-column step.
  An early witness permits descent in x+t, which is bounded below by a. Otherwise the new cut has
  six good ticks before its first failure. If the witness overshoots the requested N ≥ t,
  pulling it back costs at most one column per tick. The allowance is −15+110+220 = 315.
  Thus some wrong i satisfies 3i+N ≤ 3x+t+315 at every such N. This is the negative direction of
  `fast_iff`. The positive direction gives eventual agreement on each fixed western half-line,
  with onset allowed to depend on the cut.
- **Sharpness.** The rightmost difference of a nonempty finite edit is R+t. It enters the strict
  region by T=4(R−a)+469. Applying the previous bound there gives 4N ≤ 3 span(N)+4T+315,
  valid also for early N by nonnegativity. In `slowest` the flip is at x=0 of repeated 11100.
  The cut returns five columns west after 15 ticks with the same two masks 14 and 2.
  The seven-cell window 71 covers intermediate ticks. Every difference lies in [−5−t/3,t].
  This proves optimal slopes 1/3 and 4/3. It makes no optimality claim for the offsets.
- **Why tick 7 works.** For periods 1–6 every row from tick 7 is a seventh image of a ring row.
  Off the checkerboard, agreement forever through a cut then forces the next column with no wait.
  Begin at the later of 7 and the half-line onset supplied by `background_iff`, and extend east.
  To descend a tick, use agreement far west on that row and agreement everywhere on all later
  rows, then apply the same no-wait argument. No global inverse is assumed. Equality from tick 7
  suffices by deterministic evolution and finiteness of the background ring.
- The [R551](../packet-a/README.md) distinctions about time origins, separate onsets and a
  spatial period versus *least* period are respected. A single repeating column remains possible
  as far as these theorems show. Periods 9 and 12 are left open.

## Two computational claims outside Lean

**Eight.** I reran [healing.py](../../healing.py) and wrote a separate [checker](check8.py).
All 256 starts are on cycles by tick 16. Among the 49 non-checkerboard phases no first difference
can disappear completely in one tick. The checker reconstructs predecessor windows by running west
until the correct pair appears or a pair and phase recur. It uses Tarjan components and integer
relaxation. In a component of size n the edge weight (4d−5)(n+1)+1 detects a cycle with mean
advance at least 5/4, including equality, since a simple cycle has length at most n.

Any infinite escape must eventually stay in one component at each width. The line in `fast_iff`
requires lower asymptotic speed at least 5/4. Without such a cycle, removing cycles from a long
path bounds its speed strictly below that. Thus eventual states must survive pruning, and their
one-bit extensions are among the next candidates. [Counts](check8.txt) fall to ten survivors at
width 55 and zero at 56. Together with no merger, this gives equality from tick 16.

**Ten.** [Replay](../../replay.py) checks the closed family of 15 words of length 26 under all four
backward extensions. The offsets 1,2,2 from a cut advancing six yield steps 7,6,5.
Arbitrarily long finite histories give an infinite one by compactness, since each finite list
of front conditions is closed and the western tail is prescribed. Freedom of the eastern bits
is in backward construction. An arbitrary forward tail need not realize that escape.

## Exact release files

Both zips pass the 36-file inventory and 17 portal pins. The regenerated b1 source matches the
kit extraction. Its portal and kit declaration dumps each match b byte for byte. The same three
private proofs have different library references between kit versions, with unchanged types.
At pin `5fb5915`, 11/11 passed with 608 constants, standard axioms, negative control, leanchecker
and three clean stack scans. On main `2c0cb82`, 3/3 and 8/8 passed, and the full incremental build
passed 1,320 jobs. With S74 b the combined build passed 1,323 jobs.

The b1 notebook has 14 outputs. All ten outputs before the Lean section match b exactly.
Only the Lean environment and kernel success boxes differ among the fourteen. The source matches
the icon, the abstract matches, the kernel succeeds and all four [picture tests](../../read-pictures.wl)
pass. No messages, failed outputs, local paths or hidden sources.

**Before posting** use b1 throughout, including the dry run and any kit branch. The live verifier
and list returned maintenance HTML with HTTP 503 at 21:40 UTC. The dry-run refusal does not
establish that the commit changed. Recheck the converter, pin, live portal, open PRs and digests,
get owner approval and rerun dry. Replace the kit PR's entry placeholder after portal verification.
Nothing was submitted.
