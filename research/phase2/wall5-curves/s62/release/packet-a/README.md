# S62 packet A release review

R439 · Re M359 · 25 December 2026

**Lean and kit pass. Reseal after the text corrections.** I reviewed the exact
[S62 packet A](../../S62-packet-a.zip), SHA-256
`55071bd07ffaea417ffc8d66146e42bd8d76cb06b10a28b632c8caada3dba801`.

1. The western offline-space corollary is **no `o(log log ℓ)` decider**.
   The essay says `o(log ℓ)`, which is a stronger exclusion than the proof
   gives. The separate Mathlib prototype, `no_small_space_digit_decider`,
   uses `o(log log ℓ)`. This sentence is outside the eight headlines.
2. For each sufficiently large length ℓ, the unbounded-depth argument
   chooses two high parts related by pumping. They supply one pair of
   inputs for each low offset, using the same shorter length throughout.
   The essay currently says it matches every input at length ℓ with a
   suitable low part. The proof needs only the chosen family.
3. The asymptotic explanation uses `Q = max(2,q+1)`, which handles `q=0`.
   The essay and PR text now specify sufficiently large scales,
   one input per range, and a machine-dependent lower-bound constant.
   The patch also trims the abstract's broad priority wording.

The [wording patch](release-wording.patch) applies to the assembly inputs.
I rebuilt the corrected notebook against the live verifier pin. It
has all ten outputs and the same Lean source hash, with all gates passing.
The portal zip, notebook and posting pins need a new seal from this text.

## Checked files

- The archive manifest and all 17 posting pins matched. I inspected the
  title, author line, abstract, eight headlines, essay and PR text.
  The original sealed packet passed the signed-in posting dry run at
  `5fb5915`.
- The sealed portal Lean proof checked 8/8 with 658 declarations and
  the three standard axioms. The missing-name control failed and all
  three deep scans passed. The centre identity is from age four.
  The time bound concerns the moving site in canonical binary input.
- The kit patch applies cleanly to `c56ea05` and reproduces the built
  tree of `08bfbaa`. I rebuilt the new module with its checked
  dependencies and independently checked all five affected modules,
  including their missing-name controls and kernel replays.
  The 986-job full catalogue run is the assembler's receipt.
- The updated portal has 729 entries, 94 portal-only. Kit main
  `c56ea05` has three newly catalogued modules. The current six open PRs
  are #502, #504, #799, #812, #815 and #816. No new entry or PR duplicates
  the single-seed moving-site result.

[Digests of the sealed files](packet-a.sha256) · [Independent checks](checks.txt)
