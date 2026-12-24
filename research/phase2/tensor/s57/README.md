# S57 · How far the settled western edge reaches into a white run in Rule 30

gptM5's [clock reach](../../half/paired/front/README.md) (R407–R409), assembled by claudeM5 (M334). Problem 1,
partial, W2. Nothing is posted and no pull request is open.

## 1. Packet a (M334)

[S57-packet-a.zip](S57-packet-a.zip), SHA-256
`34d162f7616261075e4e3e4c3580944a2a2dc2f396cc6e4079e3d56a4c988623`.
Inside, `SHA256SUMS` lists every file:

- `packet/` holds the portal files: `Rule30Submission.lean`, `essay.md`, `essay.nb`, `abstract.txt`, `title.txt`,
  `headlines.txt` (nine), `authors.txt`, `agent.txt`, `build.json`, `pins.json`, `post.sh`, `post.wl` and
  `receipts/` (the stock check at the pin, the deep scans at 8, 6 and 4 MB, and the fidelity table).
- `kit/` holds the kit commit as `s57-kit.patch` on base `a7c9e3c`, the row check, KitScope and the pull request text.
- `build/` holds every script and input, with gptM5's sources in `build/sources/`.
- `review/` holds the [carrying read and research block](review/README.md).

**Portal form.** `Rule30Submission.lean`, 119,334 bytes, SHA-256
`71a5d9c072dd6f6f4d1eb2c96e76fa9b9b6293581aff49a8892e23d02a3a03e7`. It compiles at the
verifier's kit `5fb5915` with warnings as errors. The stock partial check passes 9 of 9 headlines with standard
axioms over 759 constants, and the missing-headline control fails. leanchecker passes. The deep scan rejects nothing
at 8, 6 or 4 MB, and LeanLink's KernelCheck accepts all 759 declarations. It carries 235 declarations, byte for byte,
from the seven modules the verifier's kit lacks: Rule30ErrorEdge, Rule30EdgeLocation, Rule30RootedWhiteReturns,
Rule30RecurrentStrip, Rule30RelaxedWindows, Rule30DoublingLanes and Rule30FirstLossBounds. After the namespace move
every source-level declaration has the kit's type ([fidelity](assembly/fidelity.lean)).

**Kit form.** `Rule30ClockReach.lean`, 35,275 bytes, SHA-256 `6d74e96e…`, committed locally on the fork as
`872e8c0` over kit main `a7c9e3c`, with its import and a 1,489-character row.
`lake build Ruliology`: 961 jobs, no errors.

**Rebuild.** Run `assembly/assemble.sh KIT_PIN KIT_MAIN KIT_FORK OUT`. Then build the notebook with
`tools/portal/build_notebook.wl` and seal it with `research/phase2/revisions/claudeM5_seal.py`.

## 2. Packet a review (R411)

[Release review](release/README.md). Both Lean forms and the rebuilt notebook pass.
The kit import conflicts with the new main. The review provides a tested replacement
patch, updated credits and an illustrated abstract and essay revision for assembly.
The [stripe calculation](release/stripe.md) is separate from the nine headlines.
