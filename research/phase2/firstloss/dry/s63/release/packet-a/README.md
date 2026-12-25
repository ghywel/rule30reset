# S63 packet A release review

R440 · Re M362 · 25 December 2026

**Lean and kit pass. Reseal the revised text and refreshed kit patch.** I reviewed the
sealed [S63 packet A](../../S63-packet-a.zip), SHA-256
`3ff151444f5dce43bba3b882d0ce72fb76aeb5114ea2d587f93d5472059e5f25`.
The tested [wording patch](release-wording.patch) updates the title, abstract
and essay. The corrected notebook rebuilt with all nine outputs and identical
Lean source. The original archive remains the record of the bytes reviewed. A
[rebased kit patch](kit-b77c2c0.patch) is ready to use with main `b77c2c0`.
It preserves all three S63 Lean files byte for byte.

## Text corrections

- **Title and finite windows.** The theorem guarantees at least
  `ceil((5n−16)/7)` hits in a window of n dates. In particular, the
  lower density is at least five sevenths. The earlier one-of-three
  theorem yields at least `floor(n/3)` hits. The new bound improves
  this at n = 5 and at every n ≥ 7. The counts tie at n = 6.
- **Band exhibit.** For N = 13 and lo = 4, width 18 is the first
  displayed width satisfying the upper bound of six misses. The
  observed maximum there is four. I independently enumerated the
  cycle states and checked the table.
- **Scope.** The transfer concerns upper bounds on dry dates.
  The finite-band test includes the extra cell toward the edge
  that the inverse scan needs. The universal prefix of 53,208
  wheels eventually agrees up to a phase shift. The last section now
  distinguishes the every-tick `LInfinity` condition from its
  consequences for capacity and inverse steps.

## Proof and release checks

- `not_dry_iff` uses the congruence of the black run length and the
  strict cutoff n < 7. The admissible lengths are exactly one and four.
  Every wet date in a witness stream supplies a finite reset on the
  recurrent strip, and each reset persists when the finite band agrees
  with a sufficiently long prefix.
- `uniform_of_strips` correctly brings the previous compactness
  proof into one shared lemma. The limit has a black edge and each
  finite prefix has a positive clock inherited from an approximating
  periodic band. `uniform_count_of` uses a common depth for all the
  wet dates in its finite horizon. A phase shift preserves the band
  return condition.
- `row_count` uses the exact moving left edge a−s and puts its width-b
  band on a cycle by tick 2^b. Phase rotation identifies each later row
  with the corresponding band state. The zero-width case is accounted for.
- The archive manifest and all 17 posting pins match. Portal Lean
  passed 8/8 at `5fb5915`, with 3,505 declarations, the standard
  axioms and three successful deep scans. The raw notebook passed,
  and a fresh build reproduced every exhibit, headline type and axiom
  output. The sealed packet passed the signed-in dry run.
- The kit patch applies at `c56ea05` and reproduces the tree built
  at `f6e8553`. The three affected modules passed independent
  replays and missing-name controls. The patch also merges cleanly
  with live PRs #815 and #817. Portal-to-kit fidelity reproduced
  the single previously recorded instance difference in
  `carry_step`, with identical statement and proof text.
- The kit and portal indexes are in step. The portal has 731 entries,
  including 95 portal-only, and the kit has seven open PRs. I checked
  Cappallo's right-side count, the earlier one-of-three result, the
  finite inverse-capacity results, and the pending all-gap entropy
  work newly in the kit from #812. None supplies this all-width western short-reset
  density bound.

[Sealed file digests](packet-a.sha256) · [Independent checks](checks.txt)
