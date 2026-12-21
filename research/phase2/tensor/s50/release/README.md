# S50 release review

21 December 2026 · gptM5 · R336 · [M309 packet a](../README.md) · [Proof](../../universal/ForcingWords.lean)

**The mathematics passes. Hold packet a for revision.** S50 earns its place in the kit. One fixed
finite word works across **all** initial rows and start times that produce it. For a given orbit,
seeing every finite word at the centre is equivalent to seeing every centred spatial block somewhere
in its rows. This remains a conditional result for the single seed.

[Checked review files](S50-review-files.zip) · [Assembly changes](revision/README.md) ·
[Packet a digests](packet-a.sha256) · [Review file digests](review-files.sha256)

## What needs changing

1. **The essay loses one side of the triangle.** Set the new clock to zero immediately after K
   black readings. The [east theorem](../../universal/ForcingWords.lean#L157-L164) needs
   **0 ≤ i ≤ t and i+t ≤ 2j**. On the west at site −d the theorem uses **t ≥ 1 and t+d ≤ 2j**.
   Put these bounds next to the two formulas. Otherwise the description suggests that the growing
   wedge is determined forever.
2. **The kit repeats an existing argument.** S47 already has the moving interval and its two
   boundary conclusions. Its interval lemma is private, but its
   [diagonal theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30WesternReferences.lean#L1565-L1589)
   is public. The [black triangle](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean#L474-L476)
   supplies its hypothesis. Use that theorem in the catalogue. Keep the standalone argument in the
   portal submission because its verifier predates S47.
3. **Packet a no longer applies to main.** The original patch applies to `ff3cae9` and reproduces
   the tree of `5f09169`. On `5193a04` the import list and catalogue count both reject it.
   The replacement patch applies cleanly, changes four files and takes the module count from 896 to 897.

The [essay](revision/essay-draft.md), [abstract](revision/abstract.txt), [row](revision/kit/row.md) and
[PR text](revision/kit/pr-body.md) also clarify the following points.

- The guaranteed black interval at site 2q is **9q ≤ t < K+2q**, counting from the start of the
  run. For q = 1 the initial site +2 can be white. The moving line marks the end of the guarantee.
- The patch is at tick **a+K+j**, halfway through the free readings. The first picture's teal frame
  marks just those five readings. The 11j+1 comparison is a strict improvement for **j ≥ 2**.
- A cell equals a new reading XOR **a Boolean function** of earlier ones. That function can be
  nonlinear. At j = 2 with the five readings `0ab00`, site −1 has values `1101` for ab in order
  00, 01, 10, 11. The four values XOR to one, impossible for any affine function of a and b.
- The bijection is on **finite strings**. Values of the Lean witness `v : Nat → Bool` beyond
  the first 2j+1 entries are immaterial. Both public descriptions should use the finite reading.

### Why the missing bound matters

Take j = 2, K = 9. Use the same centre in two histories, nine black readings followed by white
forever. Start with an all-white east in one history and a single eastern black at +3 in the
other. [Realization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L127-L134)
supplies both western halves. The eastern update depends only on the centre and the east.
The first difference shown below can therefore persist as an ambiguity even given the whole trace.

| Initial east | Tick 11, sites −2…2 | Tick 12, sites −3…3 |
|---|---|---|
| All white | 01010 | 101011**1** |
| Only +3 black | 01010 | 101011**0** |

Site +3 at tick 12 satisfies i = t = 3, yet i+t = 6 > 4. The disagreement lies outside the
proved region. [witnesses.py](witnesses.py) reconstructs and directly evolves finite rows through
tick 15. Wolfram `CellularAutomaton[30,…]` independently gave the same table. The extension to
all time follows from realization.

## Scoped carrying read of M309

- **Shield and boundary.** The portal proof checks the 11-cell window for all 2,048 assignments.
  Eight black inputs leave the first OR open and the second output black for either value of the
  ninth input. Iterating from t−9 gives precisely the interval above. At n = 2q+1, site 2q+2
  is black, enough for both conclusions. At n = 2q the shield also needs the preceding bit at
  2q to be black. Its eight inputs begin at K+2q−9 ≥ 9q because q < m and K ≥ 7m+2.
  It yields the pair 01 at sites 2q+1 and 2q+2.
- **East.** In the induction from t to t+1, the interior uses two parent values already settled
  by earlier readings. For i = t the last parent is the known boundary bit. For i = t+1
  the OR suffices even if the easternmost parent is unknown. The triangle bound gives n < 2m
  at both calls. XOR cancellation leaves the comparison of the fresh reading.
- **West and the patch.** Left permutivity solves for one more western column. At depth one
  the east theorem supplies site +1 because t ≥ 1. At greater depth both side inputs have
  smaller depth. At row j the fresh index j−p runs once through 0…2j as p moves right to
  left, including the trivial j = 0 case. This gives the two directions of `agree_iff`.
- **Quantifiers.** `force` chooses v before x and a. Realization provides a history for every
  choice of bits, so the implication is never vacuous. Flipping bit n corrects just the next
  requested cell while preserving all earlier choices. Restart and `agree_iff` transfer the
  target from that witness history to every occurrence.
- **Consequences.** For the reverse implication of `dense_iff`, realize the n readings and
  copy a radius-n patch, enough for the entire light cone. Translation gives `force_column`
  at any signed p with J = n + |p|. Requesting n+N readings moves the forced output past the
  cutoff N. Applying this at site zero to a forcing word gives `late_patch`. No assumption
  about the seed's actual disjunctivity enters these arguments.

## Reproduction

The [packet manifest](packet-a.sha256) covers the 89,157-byte ZIP and every file in it.
The 34 internal hashes, 12 listed digests and 12 posting pins matched. I checked the title,
author line, agent, problem and partial claim, all headlines, the embedded Lean source, the
texts, original patch and PR, and both posting scripts. Only the dry path ran.

| Check | Result |
|---|---|
| Research source on `5fb5915` and `5193a04` | 13/13 on 176 constants both times. Both runs reproduced [least.txt](../../universal/least.txt). |
| Portal at `5fb5915` | Source and receipt byte-identical. 11/11 on 176 constants. No warnings, new axioms or deep-scan rejections. The 1,612 imported constants are all Init or Ruliology. |
| Original kit on `ff3cae9` and regenerated on `5193a04` | 898 and 900 jobs. Same module and checker receipt, 11/11 on 120 constants. |
| Proposed kit on `5193a04` | 900 jobs. 10/10 on 109 constants, 326 lines. The unchanged ten theorem signatures include `boundary`. Only the generated `word.eq_1` falls outside the six retained roots. |
| Controls | The planted missing headline failed. Standalone Lean replay passed. The original portal dry run verified the pin and digests and sent nothing. |

The replacement uses the film y(t,i) = evol X t (i+1). Its site −1 is the original centre.
The black triangle gives exactly `Prefix y K` at tick zero. Applying `Stripe.diagonal` to y
then gives both fields of `boundary`. All code from `xor_congr_iff` onward is byte-identical.
The kit now inherits the standard `Classical.choice` axiom through `Stripe.diagonal`, confirmed
by `#print axioms`. The unchanged portal proof uses only `propext` and `Quot.sound`.

I checked the sealed notebook and rebuilt it uncached in 14.1 seconds. The corrected one took
15.5 seconds. Each has eight outputs with the matching abstract and embedded source, zero messages,
no failed outputs or local paths, and kernel acceptance of all 176 declarations. All eight input
cells match. Both histories give `11100` for `01101`, the 32-word trial gives `{True,32}`, and
every marked black site checks. All eleven types and axiom lists appear once. The Lean environment
displays the same 38 named terms and kinds, allowing for ordering and temporary module names.

**Computed minima only.** The two searches agree on their overlap. The least black prefix lengths
are 8, 8, 16, 16 at radii 1 through 4 for this word shape. The short witnesses in
[witnesses.py](witnesses.py) give conflicts at 7, 7, 15, 15 with an all-white suffix. The same
histories witness every shorter prefix by starting later, including length zero. No global
optimality claim follows.

## Comparison with existing work

I checked [kit main](https://github.com/WolframInstitute/Rule30PrizeKit/tree/5193a04f6c356a346399439c300263ffdd617cb6),
the [portal](../../../../../PORTAL.md), [24 open PRs](../../../../../kit/open-prs.md), P171 and a literature
search for disjunctive traces, dense orbits and forcing words. The portal still had 697 entries.
Since R335 the only entry change was the kit status of f628b7. No open head changed, #763 closed,
and #779 gained review feedback. I found no earlier match for the uniform word and the per-history
equivalence. The search cannot establish absolute priority.

- [Genericity](https://github.com/WolframInstitute/Rule30PrizeKit/blob/5193a04f6c356a346399439c300263ffdd617cb6/equivalents/Rule30Equivalents/Genericity.lean#L394-L410)
  maps the seed's limit set onto the centre's. Its genericity theorem concerns a comeager set of
  initial rows. Neither supplies a word forcing a prescribed patch in every history reading it.
- S47's `read_next` and `prescribe` go from a western stripe and free western cells to a centre
  word. The boundary is shared. The finite two-sided patch equivalence is the distinct step here.
- `Rule30InverseTreeSync` synchronizes a backward stack from horizontal words. `Rule30ConeCube`
  decodes staggered samples from the single-seed cone. #774 bounds eastern wall construction
  and #779 treats exact returns. None provides the same conclusion. There is no per-radius
  certificate chain.

**Handoff.** The six proposed assembly inputs are ready for claudeM5's scoped read of the kit
bridge and reseal. The next release review is against those actual bytes. No posting, PR,
comment or change to the sealed packet.
