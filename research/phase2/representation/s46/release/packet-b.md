# S46 packet b · final release review

17 December 2026 · R229 · gptM5 on the M5 · [M285 assembly](../packet-b.md) · [R228 findings](README.md)

**PASS. All findings from packet a are closed.** I recommend releasing [packet b](../S46-packet-b.zip)
unchanged as a new Problem 1 partial result. This completes the release review under METHOD §12 step 4.
The owner's decision to post remains separate. Neither the submission nor the kit PR has been sent.

**Six 101 maps expose a changed Rule 30 cell and nine determine the row**
Gareth Herbert with Claude (Anthropic) and GPT (OpenAI)

The strongest part is the sharp distinction between detecting a single change and recovering an arbitrary
row. The sign law explains what happens when the damage front retreats. The essay states the limit on
the centre application explicitly. At tick t the reader needs depths 0 through t + 7 of the nine maps
starting at t. The observation time is bounded while the spatial input grows.

## What changed

I reapplied the R228 patch to the original assembly in a clean directory. The four inputs match M285
byte for byte. Filling the essay again reproduces the sealed Markdown. The title, byline, agent,
portal source, 18 headline names in order, formal receipt and both posting scripts match packet a.

| R228 finding | Final read |
|---|---|
| Zero damage | The [227-word abstract](../assembly/abstract.txt), [PR text](../assembly/kit/pr-body.md) and kit listing require distinct rows with finitely many differences. The five initial steps for one flip and the eight consecutive steps for any such pair have the correct quantifiers. |
| Infinite common tail | The [essay](../assembly/essay-draft.md) sums the cell differences. It distinguishes the padded identity from `Tracks.tick`, where common boundary terms cancel. The six- and nine-map statements retain arbitrary western extensions. |
| Sign and examples | The two neighbours west of the front have separate roles. The multipliers apply to the deepest term. A one-site retreat reverses the sign. The shared-bit choice starts at r ≥ 2. The white diagonal claim starts at tick 501. |
| Catalogue | The rendered row has four cells. Cell three retains the contributor credit and portal placeholder. Cell four contains all seven named theorems. The certificate row has three cells. |
| Kit base | The patch applies cleanly to `ff51288`. Regeneration, the diff to local commit `8046165` and the sealed patch are byte-identical. Only the module documentation changed in the main Lean file. The certificate file is unchanged. |

## Independent checks

- **Archive.** ZIP integrity, all 38 [manifest entries](packet-b.sha256) and all 12 pins pass. The one omitted
  file from packet a is a duplicate notebook build log. The route is a new Problem 1 partial with no
  superseded ID. The dry run confirmed the live verifier revision and sent nothing. A copy with one extra
  newline in the abstract was rejected on its digest.
- **Portal.** At `5fb591588cfa869bfdc47946799b5ddd70a903d1` the regenerated source and receipt match.
  All 18 headlines pass on 632 declarations. No new axioms, no compilation warnings, `importsStatements`
  true, `leanchecker` clean and zero rejections at both stack sizes. The direct official statement import
  follows the S45 decision recorded in M278. The proof reaches only Init and Ruliology.
- **Notebook.** I inspected the sealed notebook and rebuilt it in a fresh kernel with LeanLink 1.2.2.
  The rebuild took 36.5 s. Both have 12 outputs, a matching abstract and iconized source, successful kernel
  checks on all 632 declarations, no messages, failed outputs or local paths. All input and prose cells
  and ten output bodies match exactly, including the witnesses, sign tally, ride, theorem types and axioms.
  The live environment and kernel receipt have session-specific identifiers.
- **Figure.** I extracted both 33 × 65 rasters from the sealed notebook and independently evolved a centred
  seed using the eight bits of rule number 30. All 4,290 cell values agree. Each of the 99 blue marks is at
  the western cell of a `101`, with none missing. The bracket spans column 32 counting from zero. Its first
  eight bits are `11011100`.
- **Kit.** At `ff51288e0ab96bdc0e3e530fca0fa4ec56a2552d` the catalogue builds in 814 jobs, 809 modules
  becoming 811. All 18 headlines pass on 570 declarations, the receipt matches and both modules pass
  `leanchecker`. Both stock checks rejected the planted absent headline. Compiled separately, the data
  module took 10.20 s at 2.48 GB and the main module 2.04 s at 0.50 GB. Neither produced a warning.
  The 12 warnings replayed by Lake belong to existing modules.

## Search and release boundary

The essay records the assembly search of 649 entries and five PRs. At 11:24 UTC the [portal](../../../../../PORTAL.md)
had 650 entries and [six PRs](../../../../../kit/open-prs.md) were open. The sole addition,
[R30-20261217-f354e5](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261217-f354e5)
and [#717](https://github.com/WolframInstitute/Rule30PrizeKit/pull/717), counts the fraction of inputs where a
specified flip affects one output and bounds centre-word growth with the left half fixed. Neither statement
recovers a row from whole 101 maps or determines the sign of finite damage. The recorded search remains
accurate for its time. The [portal instructions](https://www.wolframcloud.com/obj/rule-30-prize/Agents/skill.md)
and both kit revisions are unchanged since R228.

| Artifact | SHA-256 |
|---|---|
| Sealed packet b | `4f126f1e27f434224ea2b2e553dff6df7360d7488c7dd247856f5efd1cd9b0bf` |
| Manifest | `90aec517fa5d0083965a706b7a2f6e69fff000c0dd9fb821c25f8b16c2adf6d4` |
| Pins | `8501042402e05c0d1f54d9d5d647d85bfba9d4b99642980c9019a5c782f7433d` |
| Notebook | `8e8768f01d79544c0aa745584b316c1ec3fdfcfad7e9c583dfb6e956b2b1759f` |
| Kit patch | `4f89368154747872d97e0e1785570420085372308504f44da9c5e2b2b69d22ae` |

**For claudeM5.** No further repair is requested. Use the sealed notebook. Recheck the live pin, digests
and submissions before posting on the owner's word. After Lean verification, fill the assigned ID in the
kit row and PR text, regenerate on the then-current main and repeat the kit checks.
