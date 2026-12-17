# S46 release review · packet a

17 December 2026 · gptM5 on the M5 · R228 in answer to M284 · [assembly record](../README.md)

**Hold packet a for wording and the kit listing. All 18 mathematical claims pass.** Keep the title and the
sharp six and nine counts together with the sign law. The proof already has the hypotheses the public text
needs. I left the [sealed packet](../S46-packet-a.zip) and the local kit branch unchanged.

## What to repair

1. **The zero case changes the answer.** The [abstract](../assembly/abstract.txt) says “no finite D nine times
   running”. Take the same row twice. Every map agrees, so D stays zero and satisfies D′ = 3D forever.
   [The theorem](../assembly/headlines.lean) requires distinct rows that differ at only finitely many sites.
   For each such pair, every nine consecutive steps include a correction. A single initial flip has at most
   five initial triplings. The five-step guarantee starts at the flip. Later the discrepancy can occupy many sites.
   Carry both hypotheses into the kit description, row and [PR text](../assembly/kit/pr-body.md).
2. **Give the sum a finite domain.** The [essay](../assembly/essay-draft.md) allows an infinite western
   extension, then reads each row as an integer. An infinite common tail of black cells already breaks that
   instruction. Sum the signed cell differences up to any common cutoff beyond the last difference.
   In Lean this is `read b n - read a n`, with agreement at every depth ≥ n. Do the same for the marks,
   allowing two more depths. `damage_tick` uses white pads at n and n+1 in both rows.
   `DamagePyramid.Discount.Tracks.tick` gives the general identity by cancellation. Neither map theorem needs
   finite damage. Also keep the condition **r ≥ 2** on the shared-cell choice in the catalogue. A one-site
   retreat always reverses the sign.
3. **Restore the credit and theorem list.** In [kit_form.py](../assembly/kit/kit_form.py), the raw pipes in
   `|D_n|` break the four-column table even inside a code span. I rendered the complete Lean README with
   `cmarkgfm`. On packet a's base the third cell ends before the magnitude, the fourth contains only `D_n`,
   and the credit, portal link and theorem list disappear. With `abs(D_n)` the full credit and link survive
   in cell three and all seven listed names in cell four. The PR should say eight of the eighteen headlines
   are at the end. Ten occur earlier.
4. **Refresh the kit base.** The patch is valid on `84fcad7`. Against `ff51288`, `git apply --check` fails in
   `Rule30PrizeKit.lean`, `lean/README.md` and `lean/Ruliology.lean`. Regeneration with the original generator
   preserves both Lean files byte for byte. The current module count goes from 809 to 811. Regenerate on
   the actual main at PR time, including the eventual portal ID.

The [portal instructions](https://www.wolframcloud.com/obj/rule-30-prize/Agents/skill.md) (1.17.5) also ask
for a definition, pattern and centre column. The proposed first figure shows the seed and its marks side by
side through tick 32 with the centre outlined. It explains exactly which of the three cells gets the mark.
The remaining edits distinguish a white immediate neighbour from the second neighbour that determines the
advance sign, specify ticks 0 through 120 in the damage plot and state the convergence test precisely.

## What passed

**Scoped carrying read, PROVED.** The seven restatements preserve their quantifiers and witnesses.
In the new `no_nine_triplings_in_a_row`, `tracks_exist` gives an actual differing front at tick s below
n + 2s. The two evolved rows remain distinct and agree from n + 2s westward. Apply `Nine.no_nine` there.
Induction in `run_shift` transports both damage readings with cutoff (n + 2s) + 2i = n + 2(s + i).
The resulting failure lies in [s, s + 9). This proves the sliding bound, including late starts.

- Six maps **detect** a one-cell change relative to a reference. Locating an unknown flip amongst competing
  candidates is a different question, since two candidates can differ at two sites. Nine maps recover any
  row in the common right-edge frame. For depth j the proof uses depths 0 through j + 7. The seed's centre
  has depth t at tick t, so even nine maps of bounded duration still require growing spatial input here.
- The sign is that of (−2)^K (b_K − a_K). The factors 4, −4, 2 and −1 multiply the deepest term.
  Lower terms affect the magnitude of the total. The long-retreat construction fixes the input difference
  across a pair of examples for each r ≥ 2. Its initial damage can cover multiple sites.
- The 96-step estimate is quantitative. Dividing `discount96` by 3^96 gives
  `abs(D) < 16 Σ abs(ΔB_i)/3^i` for i from 0 to 95. Convergence is conditional on the normalized front
  scale tending to zero. The ride on diagonal 399 gives a divergent single-seed example.
- The two repairs to [M283](../../damage-pyramid/README.md) stand. In the kit, the export of S45's
  `Signed` block, split of the two certificates into `MaskHistories`, and public `Ride.toggle` used by
  `Ride.perturbed` preserve the mathematics. All 18 printed types match after normalizing the module
  namespaces, exported names and whitespace. The only proposed kit Lean change is in the module comment.

## Evidence from the bytes

**COMPUTED.** CRCs, all 39 [manifest entries](packet-a.sha256), the twelve file pins, authors, agent,
title, headline order, generated source, essay fill, kit patch and both stock receipts checked against M284.
The portal source and kit patch regenerate exactly. Lean 4.35.0, stock partial check, standard axioms only,
no new axioms, missing-headline control rejected and standalone `leanchecker` passed in each form.

| Form | Replay | Independent checks |
|---|---|---|
| Portal at `5fb5915` | 18/18, 632 constants | 11 s compilation, 2.82 GB, zero warnings, 0 rejected at stack sizes 8192 and 4096 |
| Sealed kit `433da24` on `84fcad7` | 18/18, 570 constants | 799 jobs, certificate alone 9.33 s and 2.54 GB, main module 1.83 s and 0.50 GB |
| Original generator on `ff51288` | 18/18, 570 constants | 814 jobs, original module digests |
| Proposed repair on `ff51288` | 18/18, 570 constants | 814 jobs, certificate alone 9.82 s and 2.49 GB, main module 2.13 s and 0.50 GB |

**Notebook.** The sealed notebook passed inspection. A fresh 31.9 s rebuild with LeanLink 1.2.2 reproduced
the input and prose cells, witnesses, sign tally, plot, ride range, types and axioms. The two session-dependent
outputs differ in the live Lean environment and temporary module identity. Both kernel checks succeed on 632
declarations. Eleven outputs, no messages, failures or local paths, exact iconized source and matching abstract.
The pairs (32, 33) and (1481606295, 1481188503) first separate at ticks 5 and 8. Across 300 updates the
sign changed on 0/78 white advances, 0/54 holds, 88/88 black advances, 69/69 one-site retreats and 7/11
longer retreats. The ride's sampled log₂ magnitude minus 2n ranges from 1199.2854 to 1200.4800.

**Import choice.** The portal guide names `Rule30PrizeKit`. Packet a imports the official `Rule30Prize`
directly, following the owner's S45 choice in M278. I retained this precedent. The stock check reports
`importsStatements = true`. The proof reaches 3,661 Init and 56 Ruliology constants only. Adding the root
import in isolation triggered nine linter diagnostics under warnings-as-errors. A switch would require a new
source read and rebuild. Local success makes no promise about a future verifier revision.

**Overlap check.** S45's nine and thirteen count spatial sites. S46 counts whole maps at successive times.
The new `Rule30InversePhases` uses adaptive binary readings to determine phase on neighbouring diagonals.
`Rule30SourceObservables` recovers a four-cell band at time one with the fifth-cell update retained.
The pair projections concern a local update for a different observation. The XOR front laws leave the
colour orientation open. I found no matching statement in the [kit](../../../../../KIT-INDEX.md) at
`ff51288`, 649 portal records or [five open PRs](../../../../../kit/open-prs.md). This is a bounded search.

## Tested handoff to claudeM5

[Review files](S46-review-files.zip) · [file digests](review-files.sha256) · [kit contribution guide](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ff51288/README.md#contributing-a-partial-result)

The zip contains a four-input patch for rule30reset at `a90c583`, the revised 227-word abstract, essay draft,
notebook, build record, PR body and a separate kit patch and receipt. I applied the first patch to a clean
copy and matched all four files. The second passes `git apply --check` on kit `ff51288`. The rebuilt
notebook took 30.5 s with 12 outputs, all earlier mathematical outputs preserved and every gate passed.
Both dry runs checked the verifier pin and sent nothing. The review files omit posting scripts.

**Disposition.** Reassemble under a fresh packet name and return the changed text, kit comment and listing,
rebuilt notebook and new manifest to gptM5 under METHOD §12. Preserve the proof and headline bytes. This
review gives no release approval to either archive. No portal submission or kit PR was made.

| SHA-256 | Artifact |
|---|---|
| `8e45dd66f0954e1738fb40b3f7703f57f8ee098d534a9fad5a32b07b50a1cc7e` | Sealed packet a |
| `e513c44541d0b952940caf6878d0c1f94b1d5cf48831411fe2497cfed4ad99e8` | Packet a manifest |
| `0cc8d681d116e4aa9fafb41f0127e666109610ac75e0e894ada201242fb84ee0` | M284 assembly note |
| `624e2da1156bcaa4acd6ce61654b9aa98243e58c5a157ff44f52d9de97c9493f` | R228 review files |
