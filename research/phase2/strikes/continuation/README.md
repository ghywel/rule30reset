# Counting mergers in permanent clusters and on the right edge

R469–470 · S69 and S70 · 28 December 2026

S68 gives the walks and their period cuts. S69 asks how each cluster is assembled from
black runs. S70 asks what survives when the only sources we mark are the launches
on the right edge. The same counting argument works on both slices of the diagram.
The new Lean modules use the S68 kit proofs at the head of its open PR. [Kit PR #865](https://github.com/WolframInstitute/Rule30PrizeKit/pull/865)

## S69 · Count births and mergers in each permanent cluster

Send each black run to the child run containing the cell directly below its left end.
Every old run has exactly one such outlet. All other cells of that old run have white
children directly below them. Consequently the parents of a child run are exactly
the old run starts directly above it. If two old starts feed the same child run,
so does every old start between them.

**KERNEL CHECKED.** Consecutive old runs feed the same child run precisely when their
left ends are three cells apart and the old row reads `01001` starting one site
west of the first left end. In the forward direction, an old black cell strictly
between the left ends would have to be a run start because the child directly below it
is black. The middle sites are therefore white. One middle white leaves a hole in
the child run because its right neighbour is black. Three or more leave a hole in
the middle of a white triple. With exactly two whites the two child cells are black.
The reverse check uses just the four child bits. [Lean proof](StrikeRunParents.lean)

A child with k parents contributes one birth when k = 0 and k−1 mergers when k ≥ 1.
Those k−1 mergers are the consecutive pairs of parents, so the word accounts for
every merger even when a child run has several parents. A parentless child is a
singleton of type `11000`, by the existing birth theorem. The Lean file checks the
arithmetic for an arbitrary finite list of parent counts. [S69 birth and Euler laws](../forest/README.md#2-new-kernel-checked-theorems-strikeforestleaninc)

**PROOF-SKETCH, arbitrarily many parents.** A child run containing k parents has
their starts exactly three sites apart, so its length is at least 3k−2. This is
sharp for every k ≥ 1. In a white exterior use the finite initial row
`10(100)^(k−1)101`. The k parent starts in the middle feed one child run of
length 3k−2. The extra black at either end makes the neighbouring child white,
so no exterior run joins it. A binary fork in the cell graph can thus belong to
a child run that combines arbitrarily many old runs.

**PROOF-SKETCH, per-component consequence.** In any finite, white-walled periodic
strip, pass to its cylinder of phases and restrict to one connected component.
The parent map stays in the component, so the sum of the child parent counts is
exactly the number of old runs of that component. Hence in each transition

    change in the component's run count = births of the component − mergers of the component.

Summing one period gives equality separately for **each** permanent cluster.
Moreover, a cluster has no births in a period exactly when it has one run in
every phase. With no births there are no mergers, and the component on runs is
a cycle. The one-period map of first arrivals is monotone, so this cycle makes
only one circuit of the phases. Conversely, one run per phase has one parent
from the preceding phase. This explains the existing census of 6,200 separate
equalities in the period-16 strip, including the 15 clusters with zero births.
The per-component assembly and the last equivalence still need their carrying
read. [Permanent-cluster bijection and census](../forest/README.md#31-single-seed-p--16-strip-anatomy-j--87866-at-t--176968)

## S70 · Count distinct right-edge images in one phase cycle

Use depth d = t−x from the right edge. Each strike step increases d by one.
Let A_d(a) be the row of the walk from edge launch a when it reaches depth d.
At the next depth it keeps that row if the next right diagonal is black there,
and increases it by one if white. Thus A_d is nondecreasing in the launch date.
With a common phase period P for the first d right diagonals,

    A_d(a + P) = A_d(a) + P.

This is a count of strike positions at equal depth. The common period P is a
period of the driving right diagonals. It is distinct from the eventual
south-west translation period in S68.

**KERNEL CHECKED.** Mark all phases that are images of at least one launch.
At the next depth each mark routes into its own phase or the next one, cyclically.
A collision requires a mark from each route. The number of occupied phases plus
the number of collisions equals the preceding number of occupied phases. The
proof also gives the exact membership rule for any chosen cohort of launches.
Finally every positive lag's first right-edge failure E(P) is a split between
clusters, since neighbouring walks in the same cluster share all eventual periods.
[Lean proof](StrikeSourceImages.lean)

**PROOF-SKETCH, counting the launch splits.** Over one period of the launches, read
the nondecreasing list of image rows including its endpoint. The endpoint shifts
by P. A strict increase marks exactly one still-distinct adjacent pair. The
plateaux give one image value each. Reducing modulo P identifies only the
two endpoints of the closed list, giving as many image residues as strict
increases. A pair that has already merged cannot split again. The exact
finite-depth count is therefore an upper bound on permanent split density
for every interval of launches, up to the two incomplete periods at its ends.

**COMPUTED.** The bitset census verifies the phase wrap using the parity recurrence
for the right diagonals. It checks the first 24 depths independently by advancing
each launch in scalar rows. In particular, extending depth 21 to depth 23 removes
three more launch residues at the same modulus 256, namely 160, 200 and 244.
[Census code](ruler_depth.py) · [Census output](ruler-depth.txt)

| Depth (t-x) | Common period | Adjacent pairs still distinct per period |
|---:|---:|---:|
| 12 | 64 | 16 (25.000%) |
| 21 | 256 | 58 (22.656%) |
| 23 | 256 | 55 (21.484%) |
| 57 | 8,388,608 | 1,218,774 (14.529%) |
| 65 | 134,217,728 | 18,323,239 (13.652%) |

This gives an upper density bound of 13.652% for permanent splits. The phase
period grows with depth, and the census does not give a decay theorem for the
remaining proportion. The cuts E(2^k) must pass every applicable sieve. The
proof still leaves open whether those cuts eventually plateau.

## The missing first-merger lags

**KERNEL CHECKED.** For adjacent launches in rows a and a+1, the first meeting
cannot be in row a+3 or a+10. In E16's convention, the first common arrival in
the following row has lag 3 or 10 measured from the later launch.

The certificate checks 1,024 phases in the first 26 right diagonals and proves
that the packed phase table is the actual right edge by induction from the seed.
For each phase the scan either encounters a meeting at a different row, or
advances the later walk beyond the proposed first meeting row. The second
case is conclusive because its row can only increase. In the scalar cross-check
both walks reaching the strip's depth cap in the same row already certifies
a meeting there. Reaching that depth on different rows would remain unresolved.
The shorter scalar checks for lags 3 and 10 respectively need common periods 32
and 1,024. The 34-depth scalar scan through lag 13 resolves all 8,192 phases.
[Lean certificate](StrikeLagCertificate.lean) · [Census output](ruler-depth.txt)

## Scope and verification

For S69, the per-component result strengthens E14's aggregate strip law. The
two local word theorems and the fixed-point description supply the needed parts.
For S70, the source recurrence and phase loss law apply at every depth. Use the
lag certificate as an illustration of that finite-phase method. The larger
sieve fractions are computational results. They can stay in the essay without
adding a sequence of finite certificates to the kit. The existing E16 packed
phase helpers overlap the certificate helpers here and should have a single
implementation in assembly. [E14](../forest/README.md) · [E16](../forest/RAYS.md)

The literature and kit establish the periods of fixed right diagonals. The
existing packet S68 establishes how the walks coalesce and settle. The new
results count local mergers within one component and use the image of the
right-edge launch map as a counting tool. No matching result was found in
the kit at `402ede6`, the 772 live portal entries, the open PRs or the earlier
project record. [Prior-art record](../../../../PRIOR-ART.md)

Core Lean 4.35.0 against S68 kit commit `cc1859e` builds with warnings treated as
errors. Check.lean and leanchecker accept all 13 headlines across the three
modules. Missing-headline controls fail and no new axioms are introduced.
The larger census and the per-component consequence have separate evidence
labels above. [Verification receipt](VERIFY.txt)

To reproduce the census, run from this directory.

```sh
python3 ruler_depth.py --depth 65 --max-period 134217728 --lag-depth 34
```

For Lean, put the built S68 kit on LEAN_PATH and include this working directory.
Compile the standalone modules before the lag certificate.

```sh
lean -DwarningAsError=true -o StrikeRunParents.olean StrikeRunParents.lean
lean -DwarningAsError=true -o StrikeSourceImages.olean StrikeSourceImages.lean
lean -DwarningAsError=true -o StrikeLagCertificate.olean StrikeLagCertificate.lean
leanchecker StrikeRunParents
leanchecker StrikeSourceImages
leanchecker StrikeLagCertificate
```
