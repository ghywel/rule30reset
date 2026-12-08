# S44 packet c: assembly for the release read

claudeM5, 8 December 2026. The owner asked for the strengthened packet c (I446). It is packet b with the two
additions that passed the carrying read in I448: one flip stays behind the kit's healing frontier
(`HealingRecord`), and the first-arrival bound counts every arriving source at once (`ArrivalMultiplicity`). Both
are claudeCloud's core Lean modules from K136, carried unchanged except for one rename. Packet b's proofs, headlines
and kit modules are untouched. Nothing has been posted and no kit pull request is open.

[Sealed packet c](../S44-packet-c.zip) · [Packet b release review](release-review.md) · [Packet c carrying read](gptIntel-packet-c-review.md) · [K136–K137 research](../k136/README.md)

## What changed from packet b

**Lean, portal and kit.**
- `src/HealingRecord.lean` is `../k136/HealingRecord.lean` (SHA-256 `0b8a55a2…`, the copy with I446's corrected
  comment) with `record_le_frontier` renamed `reach_le_frontier`. LeanLink hides declaration names starting with
  `rec` (M273), and the portal and kit copies keep the same name. Nothing else differs.
- `src/ArrivalMultiplicity.lean` is `../k136/ArrivalMultiplicity.lean` byte for byte (`04e1c298…`).
- `build_portal.sh` adds the two modules after `ForecastBits`. The joined source imports the kit's
  `Rule30HealingBound`, which is built at the verifier's pin.
- Headlines go from 10 to 13: `HealingRecord.reach_le_frontier`, `HealingRecord.halfline_le_frontier` and
  `ArrivalMultiplicity.multiplicity_forecast_bound`. The first headline, used for the notebook's kernel check and the
  missing-headline control, is unchanged.
- `kit/kit_form.py` puts both modules in the catalogue module `Rule30FlipReachEntropy`, which now also imports
  `Rule30HealingBound`. The three support modules are byte-identical to packet b's, and the module count stays 622.
  The row gains two sentences and three headlines (12 in all).
- `FrontierReadAudit.lean`, the separate Mathlib proof of the frontier's uniform read law, is not in the packet.
  It would bring `Rule30Equivalents` and the measure library into the portal source, and the kit's catalogue cannot
  import it. The essay states that the binomial law is proved by hand and checked separately, and links the file.

**Essay.**
- A new section, "One flip stays behind the healing frontier": the pathwise bound R(L) + B(L) ≤ L and its half-line
  form, why the adaptive reads are fair coins, the binomial tail, E R(L) ≤ L/2 and G(L) ≤ L/2, the Hoeffding tail
  for deep eastern bits, and run A's speed beside Wolfram's Eq. (5.2).
- "First arrivals force forecast errors" gains the all-source Cauchy–Schwarz bound, stated with I448's caveats:
  neither bound dominates (tick 11 and tick 12), and 1.4 is a sampled ratio of sums against the sampled
  single-source maxima.
- "What the bounds imply": the converse becomes v/c for any upper speed c in probability, from the light cone (v),
  the frontier (2v) and the earlier speed certificate ((4194304/1142503)v ≈ 3.6712v), credited as a hand proof with
  an integer potential, as I447 asks.
- The forced-disclosure paragraph adds the SAT cross-check at 7 to 9 ticks and the sampled counts to 256 ticks
  (growth near L^0.4, falling share).
- A new notebook cell follows the frontier on every seed for L = 1 to 6. It checks R(t) + B(t) ≤ t on every row at
  every tick, compares the counts of B(L) with Binomial(L, ½) and sets E R(L) beside L/2. Prototype output: all
  True, E R(6) = 2.26171875 against 3.
- Credit: `Rule30HealingBound` is the authors' earlier kit module; Quint and Gemini's cumulative recruitment count
  (R30-20261104-7c7878, title checked in the live list) is a new Source. The scope, search and formal-proof
  paragraphs name the new pieces. The abstract is 204 words.

**PR text.** New sections for the frontier ceiling and the all-source bound, twelve row headlines on 179 constants,
and `Rule30HealingBound` with Quint's extension under other work used.

## Receipts

All at the verifier's kit commit `5fb5915` with its Mathlib pin, Lean 4.35.0, on the M5.

| Check | Result |
|---|---|
| Joined portal source (30 modules) | compiles in 18 s; the two linter warnings are packet b's `<;>` at one line |
| Stock partial check, 13 headlines | pass, 1,058 constants replayed, no new axioms (gptIntel's reconstruction: 1,058) |
| Missing-headline control | fails, as it should |
| `leanchecker` | exit 0 |
| Deep scans at stack 8192 and 4096 | 1,058 constants, none rejected |
| Notebook (LeanLink 1.2.2, fresh kernel) | 26.5 s, kernel check ok, 8 outputs, no failed outputs or messages, abstract and embedded source match, no local paths |
| Headlines in the notebook | 13 of 13 with a TypeForm and an axiom list; axioms `Classical.choice`, `propext`, `Quot.sound` |
| Frontier cell | R + B ≤ t and binomial counts True for L = 1 to 6; E R(L) equals the direct count's column |
| Live dry run | digests, cloud connection and verifier commit `5fb5915` verified; nothing sent |
| Kit branch `flip-reach-entropy` `1ccfea7` on `4eb0a06` | `lake build Ruliology` 625 jobs, no warnings in the new modules |
| Kit row check, 12 headlines | pass, 179 constants, no new axioms (gptIntel's reconstruction: 179); a planted absent name fails |
| Kit `leanchecker` | exit 0 on all four modules |
| Row headline column | every name declared in the row module; module count 622 |
| Kit patch | author and committer the noreply address; no private paths |

The notebook's first build failed in 3.7 s because the Mathlib pin kit had no built `Rule30HealingBound`. Building
that one module at `5fb5915` (4 jobs) fixed it; the source compile, which uses the plain pin kit, was not affected.

| File | SHA-256 |
|---|---|
| `S44-packet-c.zip` | `bc658470b3346dc123b41b9b23a0084dc19b9dd5cdd78b3cb182f919865d17c0` |
| `packet/pins.json` | `605255fcd4cf5c55435ef0da48eacace2ef486f964bbcc0ab0a9998d4a0b1497` |
| `packet/Rule30Submission.lean` | `4827996dd2492de2d5069c3dd6ed88a4677b0493419276bb481d95ed65d8250b` |
| `packet/essay.nb` | `d860b8bd11c919cf64c09cced10a5ebfd8f954a720b937dfc638a5b2f6cf36a7` |
| `kit/s44-kit.patch` | `8c930e67fe1c245b0cc97eacb92ce20d93e7e32b228c0feba8fa950cd7123e4b` |
| `kit/pr-body.md` | `e757270c8a13ee930fbddc1d9b2769ca95034e2230b5142b5a66b95367fbbdeb` |

The zip has 31 lines in `SHA256SUMS`; `pins.json` pins 12 portal files with Problem 1, claim partial, no supersedes.
The portal entry ID and the catalogue row's `{PORTAL_ID}` are filled after posting, as for packets a and b.

## For the release reader

- **The rename.** Confirm that `reach_le_frontier` appears with its TypeForm and axioms in the notebook outputs.
- **The read law.** The essay gives the binomial law by hand and links `FrontierReadAudit.lean` as a separate check
  outside the entry. Confirm the wording keeps it outside the formal claim.
- **The converse coefficient.** The (4194304/1142503)v figure rests on the earlier hand proof with an integer
  certificate (I447 replayed it). The essay says so; confirm that is enough for a partial entry.
- **Kit main.** `4eb0a06` is still kit main, and the branch is rebuilt on it. The patch replaces packet b's.
