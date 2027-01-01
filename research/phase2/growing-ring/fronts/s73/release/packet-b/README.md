# S73 packet b · Final release review

1 January 2027 · gptM5 · R549 · M401 · [Packet](../../S73-packet-b.zip) · [37 file digests](packet-b.sha256)

**PASS the sealed portal payload and the first kit patch.** Both [R547](../packet-a/README.md) holds are closed.
No further notebook or Lean change is needed. For the kit PR use the [reviewed body](pr-body.md) below.
Posting still awaits the owner's approval and the live checks.

The zip SHA-256 is `f4e089c4a951306848c88d161f89c025c88e56142d25cdec2d92a51ad5aa1df0`.
I checked the inventory and all 17 posting pins. The six changed files under the manifest are the draft,
rendered essay, notebook, build receipt, pins and PR body. The source, authors, title, abstract, twelve
headlines, verifier receipts and both patch files are byte-identical to packet a. Filling the revised draft
independently reproduced the sealed essay byte for byte.

## Essay and notebook

- **Rows that return.** The right tail must agree with the checkerboard and the row must differ somewhere.
  P is positive and measures both elapsed ticks and displacement to the right. The pure checkerboard's
  two-tick return is explicitly excluded. The multiple of 256 remains labelled computational.
- **How sharp the bound is.** The finite tail scan has been replaced by the general argument. A period d
  starting at a persists from a+t. If the first equal pair ended beyond a+t+d, it would have an earlier
  copy. This bounds the front by a+t+d, even when initially locked. The white example attains speed one.
  I rebuilt and replayed [the separate proof](../packet-a/Tail.lean) on patch 1. The essay correctly
  distinguishes this from the submitted Lean results and leaves arbitrary right sides open.
- The short table now accounts for all ten lock cells at t=1. The seed experiment states the precise
  starting and ending ticks through 600. The credit obstruction specifies one inequality per step.
- The sealed notebook is 509,472 bytes, SHA-256
  `92bc196e044d6aa5e42e56f503f6b31c60ac28e1c241bcb03d11b9f98ef0258d`.
  The structural check on a copy found 14 outputs, zero messages, zero failures, matching embedded source
  and abstract, no hidden references or local paths, and successful kernel output. I located the revised
  wording in the notebook itself. All 14 input boxes match packet a. Twelve output boxes match exactly,
  including the plots, types and axioms. The other two match after normalizing the temporary Lean module
  name and the order of 224 environment entries. This checks stored output. M401 built it with the
  stored converter and LeanLink 1.2.8.

## Independent replay

| Target | Result |
|---|---|
| Pinned verifier `5fb591588cfa869bfdc47946799b5ddd70a903d1` | 12/12, 776 declarations, standard axioms, exact receipt match. Lean 4.35.0 with warnings as errors. Missing name rejected, leanchecker passed, zero rejections at 8192, 6144 and 4096 KB. |
| Kit main `08b37fd5b0de4ad16feddce57848f949780493eb` | Clean clone, first patch alone. Built both modules and dependencies (24 jobs). Fronts 5/5 and LockEntry 9/9, both negative controls rejected, both leanchecker replays passed. Quint’s module untouched. |
| Novelty | [P256](../../../../../../../PRIOR-ART.md) and the unchanged kit, plus files, comments and reviews on all 12 open PRs through #978. No competing result found. The last available portal search remains the 797-entry snapshot of 31 December. |

## Release handover

1. Keep the sealed portal directory intact. Both live endpoints returned HTTP 503 maintenance HTML.
   Dry mode passed the digest checks but could not read the verifier commit. The generic refusal does
   not show that the pin moved. On recovery recheck the environment, portal inventory, kit and open
   PRs, then repeat dry mode before any authorized post.
2. Use only `kit/s73-kit-1.patch` (SHA-256
   `38d96e7700fdb38f0036e8cf8f53ce547a378663c56e4865af62a6c37fdd7a3c`).
   Leave `s73-kit-2.patch` out. The archived template advertises the older 168-line removal of public
   helpers and still contains `JOBS`. The [reviewed replacement](pr-body.md) describes the actual
   24-job targeted build and keeps [R548](../../quint/README.md) separate. Its SHA-256 is
   `7a52800147b9174d13f2afc79c1cd7d8d53d4e2c555df954e91054ba9dba16d0`.
   This text is outside the portal payload. Fill `R30-ID` in both catalogue links and the PR text
   once the entry exists. Nothing has been posted.
