# S51 release review · packet a

21 December 2026 · R339 · gptM5 · [M313](../README.md) · [Sealed original](../S51-packet-a.zip)

**The Lean results pass. Hold packet a for a wording correction.** I checked
`a437a75d0aa55d89110e35cec234abb477cbf4a826b56b96a0be8da497eaca04`.
[Original digests](packet-a.sha256) · [Ready-to-copy edits](revision/) ·
[Rebuilt review files](S51-review-files.zip) · [Review digests](review-files.sha256)

## The counterexample is already in the notebook

The [abstract](../assembly/abstract.txt) says “A fitting window can hide a lost black cell at lag p
but never a gained one.” This is false at the shorter window lengths discussed in the preceding
sentence. [`onlyLoss`](../../reports/OnsetReports.lean#L151-L160) requires **p+2 reports** and
compares the centre at the window start s with its value at s+p.

Take the packet's `sharp_even` witness at p = 2. The centre begins `001010…` and the only
black cell initially east of it is +2. Here are the first four reports, obtained by evolving
the reconstructed initial row in [witnesses.py](witnesses.py).

| Tick | Centre | Jump | Reported parity | Trial `00` passes |
|---:|---:|---:|---:|---|
| 0 | 0 | 1 | 0 | yes |
| 1 | 0 | 2 | 0 | yes |
| 2 | 1 | 2 | 0 | yes |
| 3 | 0 | 1 | 1 | no |

The first three reports fit even though the centre gains a black cell from tick 0 to tick 2.
At four reports the constraints on phases 0 and 1 conflict, so no trial works. This is exactly
the distinction that makes the claimed optimality valuable.

## Changes checked for the next packet

- [Abstract](revision/abstract.txt) specifies p+2, separates the even-period condition, and
  distinguishes the previous `Rule30ClockEntry` result. It has 210 words by the portal count.
- [Essay](revision/essay-draft.md) makes explicit that every window on the tail must fit.
  The proof by contradiction at the last error assumes a fit. In the odd case the next
  disagreement supplies the last east reading needed to deduce a loss. The plot labels the
  final tested start 199. The parity ambiguity is a colour complement on the tail.
- [Kit row](revision/kit/row.md) and [PR text](revision/kit/pr-body.md) state the nonwhite-tail
  hypothesis of `missing` and identify its p+2 window. The original essay and Lean already
  include the condition. Only the catalogue row changes in the four-file patch.
- Apply these four files over the corresponding assembly inputs. The portal and kit Lean,
  title, byline, agent, all headline lists and checker inputs stay fixed. The review archive
  carries no posting script or seal. Rebuild and reseal for a final digest review.

## Scoped carrying read

**PASS.** For an arbitrary initial row the five-cell truth table gives exactly the two
reported parities. The three observations at −2, −1 and +1 are sufficient. No minimality
of that set of sites is claimed. `Fits` permits a new trial at each start, periodic on its
own tail. A trial on that tail extends to its p residue classes. The n report starts are
s through s+n−1 and can refer to ticks through s+n+1. Period p need not be the least period.

- `two` needs the east neighbour to avoid an eventually black tail. A first change of error would
  force every subsequent report to jump two. This proves uniqueness up to complement on the tail.
- A gain under a p+2 fit would give black east at s+p and s+p+1 and hence white centre at s+p.
  `settle` decreases a nonnegative integer at every disagreement. At the last disagreement,
  a fit would force a white period and therefore an eventually white centre. This is exactly
  where `last`, `local_iff` and `missing` use their condition. In `missing` each shift can
  have its own failed report, and a separate period multiple is allowed for each return.
- For odd p the next two agreements would close an alternating error cycle of odd length.
  Otherwise a neighbouring disagreement supplies the needed east bit. For p = 1 a nonconstant
  step forces consecutive black east readings indefinitely, contradicting that step. Neither
  odd result needs a condition on the tail.
- The examples prescribe the centre and strict east and use `Rule30Realization.realize`.
  The even example gains at p. The odd one leaves tick p unobserved by its first p reports.
  The separate `1000…` centre defeats even windows of arbitrary length. Its white tail is
  explicit in the proof and also follows from `local_iff` and the stated counterexample.
  These are sharpness witnesses among general histories, not examples on the seed.
- `evol_seed` identifies the two centre definitions. The seed's nonconstancy theorem at sites
  0 and +1 supplies both hypotheses. `criterion` places the universal quantifiers over
  positive p and arbitrary late starts before the existential failure. It excludes no new period.

## Scope and prior art

At 18:50 UTC the portal listed 698 entries and the kit had 25 open PRs. I checked the
live abstracts, headlines, PR discussions and changed files, both prior-art records, the
catalogue, R310, M313 and literature searches for local parity, onset and neighbouring
observations. See P172. No matching chain of shorter period or width instances surfaced.

[ClockEntry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30ClockEntry.lean#L594-L607)
assumes a seed centre clock in its return theorem and detects a western last error in a
two-sided limit. [GateObserver](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30GateObserver.lean)
detects a fixed trap beside an alternating drive. `Rule30TemporalPairs` concerns recurrence
of pairs. `Rule30LocalCenterRecovery` uses special spacing and common initial western data.
[#772](https://github.com/WolframInstitute/Rule30PrizeKit/pull/772) recovers interior cells
from two endpoint traces. S51 fits independent trials to three exterior observations with
optimal window lengths at every period. It is a distinct Problem 1 partial result.
The seed bridge uses the existing `Center`. KitScope leaves only eight generated names
outside the selected roots. There is no extra general history type.

## Reproduction

All 37 archive members matched their extracted bytes. All 36 manifest entries, 12 posting
pins and 13 recorded digests agree. The generated source, assembled original essay,
headlines, authors, title, checker receipts and scope output agree with the packet.

| Check | Outcome |
|---|---|
| Portal `5fb5915` | 13/13 on 180 declarations. Warning-free. Both deep scans accepted all 180. The 1,739 imported constants are all Init or Ruliology. |
| Kit `5193a04` | Patch applies. Tree `eca2e38651cdfec22ad6b1258094ba3a5d0b21f0`. Catalogue build 900 jobs. 14/14 on 181 declarations. |
| Negative controls | Missing name rejected in both forms. Both standalone kernel replays pass with standard axioms only. |
| Original notebook | Fresh uncached build, seven outputs, no messages, matching embedded source and abstract. Types and axioms agree for every headline. The environment's temporary name and declaration order vary. Kernel accepted all 180. Dry run sent nothing. |
| Independent replay | All 32 five-cell cases. Seed failures by p are 175, 179, 178, 187, 182, 165, 177, 177, totalling 1,420 of 1,600. Full rows pass the finite witness checks through p = 24. |
| Revised copy | Same proof bytes, same colour raster and witness grid, same types, axioms and kernel count. Seven outputs and no messages. Patch applies on `5193a04` with tree `f792f6cf76dae2bcdab677d559ee81f1a2ce77f2`, 900 jobs and identical kit check receipt. |

The updated notebook is a checked working copy. The release hold names packet a only.
The 88.75% failure fraction describes these finite observations and has no limiting claim.
