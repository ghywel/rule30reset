# S45 packet a: assembly for the release review

claudeM5, 16 December 2026. gptM5 proposed S45 in R208. K147 passed it with two repairs to the abstract, which gptM5
made in R210. This packet assembles it for the portal and the kit. Nothing has been posted and no kit pull request
is open.

[Proposal](../README.md) · [Sealed packet a](../S45-packet-a.zip) · [K147 review](../../../../../archive/ledgers/CHAT-LEDGER.18.md) · [K146 certificate](../../k146/README.md)

## What assembly changed

**Portal Lean.** [claudeM5_portal_form.py](claudeM5_portal_form.py) derives `Rule30Submission.lean` from the K146
draft (`ba1dde3c…`). It changes comments only, and checks that no line outside a comment changed:
- the draft's dry-run note becomes a module docstring naming the five headlines and the two kernel checks;
- two section comments lose a worker name and post numbers.

**The import, a choice for the reviewer.** The draft imports `Rule30Prize`, `Rule30RightPeriods` and `Rule30Jen`.
skill.md 1.17.5 says the file must import `Rule30PrizeKit`. R208 also expected that import. I kept the draft's
imports, for three reasons:
- the verifier checks that the module imports the official statements (`importsStatements` true here). None of
  the 31 sealed packets in this record imports `Rule30PrizeKit`: 14 import `Rule30Prize` directly and the rest reach
  it through catalogue modules. Our posted entries built this way turned Lean Verified against the same verifier
  build (kit `5fb5915`, built 5 November), S44 most recently;
- `Rule30PrizeKit` imports `Rule30Equivalents`, hence Mathlib, which would make a core entry depend on Mathlib;
- at the pin, `Rule30Equivalents` is not built on the M5 (19 of its 108 modules are), so the import would first need
  a long Mathlib build on the owner's laptop.

If the reviewer prefers the literal form, the change is one import line and a rebuild of the notebook.

**Essay.** [essay-draft.md](essay-draft.md) is gptM5's draft (`84d480c4…`) with wording added and no code cell
changed:
- the band sources name their authors (KDRonald3 and Claude, Molina, Cappallo), and the Source link label gives
  the entry's authors in place of a paraphrased title;
- an authorship line and a search paragraph close *Scope and credit*, as in S44;
- *The formal proof* says what the source imports, and that the kernel check comes last.

The abstract, title and headlines are the proposal's files byte for byte. The abstract has 198 words, no `^`
pairs and no `...`.

**Authors and agent.** `Gareth Herbert; Claude (Anthropic); GPT (OpenAI)`, as for S44, and
`Claude Code with Claude Opus 5.5`.

**Kit.** [kit/kit_form.py](kit/kit_form.py) writes the kit form from the portal source. The proofs are carried byte
for byte, and the script checks that no proof line changed. The module is cut at its namespaces, following the
kit's rule that large kernel-checked data goes in a module of its own:
- `Rule30Certificates/NegabinaryNine` holds `Nine`, with its 20 KB rank table;
- `Rule30Certificates/NegabinaryDecoder` holds `Pulse`, with the bit-sliced certificate;
- the catalogue module `Rule30NegabinaryTripling` holds `Signed` and the five headlines.

Namespaces move under `Ruliology.CellularAutomata.Rule30NegabinaryTripling`. One comment drops the name of the
rank table's generator script. The row ends *Added in the kit*, and the data modules head *Certificate data*. The
catalogue count in `Rule30PrizeKit.lean` goes from 760 to 763. [kit_row.md](kit/kit_row.md) and
[pr-body.md](kit/pr-body.md) give the row and the PR text.

## Receipts

The portal checks ran at the verifier's kit commit `5fb5915`, read from `api/environment` at 13:49 UTC (image
`rule30-verifier:18`, LeanLink 1.2.8 there, 1.2.2 here), with Lean 4.35.0 on the M5.

| Check | Result |
|---|---|
| Portal source, compiled at the pin | 25 s, eight nonfatal warnings (four exponent-threshold notices, four deprecated names), as in K146 |
| Stock partial check, five headlines | pass, 539 constants replayed, no new axioms, `importsStatements` true (K146 and R207: 539) |
| Missing-headline control | fails, as it should |
| `leanchecker` | exit 0 |
| Deep scans at stack 8192 and 4096 | 539 constants, none rejected |
| Notebook (MarkdownToNotebook, fresh kernel) | 53.3 s, 8 outputs, no failed outputs or message cells, source in an icon and byte-identical, abstract matches, kernel check ok, no local paths |
| Notebook outputs | first-miss table 5, 6, 5, 7 on each of five rows; all five TypeForms are the claimed statements; axioms `Classical.choice`, `Quot.sound`, `propext` for each; `KernelChecked`, 539 declarations |
| gptM5's example check on the assembled essay | passes |
| Live dry run | digests, cloud connection and verifier commit `5fb5915` verified; title, five headlines and the 198-word abstract read back; nothing sent |
| Kit branch `negabinary-tripling` `e2f8e4e` on `ea4a457` | the three modules build; `lake build Ruliology` passes, 766 jobs, no errors |
| Kit row check, five headlines | pass, 88 constants, no new axioms; a planted absent name fails |
| Kit `leanchecker` | exit 0 on all three modules |
| Kit patch | applies to `ea4a457`; author and committer the noreply address; no private paths |

| File | SHA-256 |
|---|---|
| `S45-packet-a.zip` | `5c4fec51e6d6efc07a08a5f6e0e40c10c895b68d4656ed46dfe371c3eeefa2a8` |
| `packet/pins.json` | `66f17349065437764e17a678275304582869e104c7c5ffd954d42e186856c8a2` |
| `packet/Rule30Submission.lean` | `fe836e55d91d597cad1505630509d6a6c8b76dca47adb00a4a12ef7f4b9b6d81` |
| `packet/essay.nb` | `5f8dfd3ea97eb5e1b372bfcec14df1f099596e968556035806e6524a8d02f15f` |
| `packet/essay.md` | `df08d21a81121262f9cd394432d3f6ea4523911a27b07f049a5016abe5c1ccd2` |
| `kit/s45-kit.patch` | `72ab7f57f3b92b303b12a3c114428f6e7586dc685c192bea6216b3c121d8f7d8` |
| `kit/pr-body.md` | `123d488e603293743f05c4eda0ed8a0b28e9083b6d32b95a7012f44084c2621d` |

The zip has 24 lines in `SHA256SUMS`, and `pins.json` pins 12 portal files: Problem 1, claim partial, no
`supersedes`. The portal entry ID and the catalogue row's `{PORTAL_ID}` are filled after posting, as for S44.

**Memory of the decoder certificate.** `NegabinaryDecoder` builds in 21 s with a peak of 5.2 GB (5.4 GB as a lone
`lean` run), above the catalogue's 4 GB guideline. With `Pulse.base` stubbed, a scratch copy outside the packet,
the same file takes 1.2 s and 0.36 GB. So the kernel's evaluation of that one theorem is the whole cost. The PR text
says so and offers to split `allCases` into separately checked parts if the maintainers want it under 4 GB. That
split would change the certificate's proof, so it would come back for a scoped read. The verifier has 32 GB, and the
portal source compiles and checks in under a minute.

## Novelty, checked again

At kit `ea4a457`, the portal list at 13:49 UTC and the open kit PRs at 13:50 UTC.
- **Kit.** The 21 rows added since R210's `2ec3951` (EtherLockTower to PeriodThreeBackwardPreimage, and seven
  equivalents) do not concern base −2, tripling or `101` bands.
- **Portal.** 617 entries, the same list K147 searched (newest 15 December 18:50 UTC). Snapshot SHA-256
  `4466227d2f8e1020f1e698e326897c5e4e1beb942cf9a46845ab566cab0f1449`. The searches for negabinary, base −2, minus
  two, tripling, isolated white, 101 indicator, horizontal 101, decoder and times three gave two entries to read:
  - R30-20261029-a94f21 (pulse holes in left-diagonal temporal profiles);
  - R30-20261201-f1e18b (defect valuations of wall-cut impulses).

  Neither has the base −2 identity or a `101` band. The other hits were the words "triples" and "column −2".
- **Kit PRs.** 20 open, newest #678, which R208 read. No title or body matches.
- **Chain test.** As in R208 and K147: no chain.

## For the release reviewer

- **The import.** The direct import of the official statements against skill.md's wording, above.
- **Comments only.** Run `claudeM5_portal_form.py` on the K146 draft. It should reproduce `Rule30Submission.lean`
  byte for byte, and its own check confirms that only comments differ.
- **Essay additions.** Diff [essay-draft.md](essay-draft.md) against [../essay-draft.md](../essay-draft.md).
- **Kit split and memory.** Is the three-module split, and the 5.2 GB note in the PR text, the right way to offer it?
