/-!
# Bonds near the upper corner of Rule 30's density pentagon are spaced by multiples of 31, and a bounded deficit fixes the left half

For a history `u` and site `j`, `deficit u j n = 6n + 3A(n) − 8C(n)`, with `C` the black cells at `j` and `A` the run
ends across `j`, `j + 1` in the first `n` ticks; it is at least −6 on every history.

* `Rule30CornerSpacing.two_bond_margin`: if `31 ∤ d`, then `⌊n/(d+17)⌋ ≤ deficit u j n + deficit u (j−d) n + 12` on
  every history; `incompatible_loss` gives a positive loss in every `d + 17` ticks at one of the two bonds, and
  `compatible_glide` shows that 31 is sharp on the corner film.
* `Rule30CornerSpacing.finite_film`, `mismatch_budget`, `frequency_transport`: a zero-loss interval forces one phase
  of the film on a western triangle, and the deficit at `j` bounds the error of every two-cell observable at every
  depth west of `j`. `half_residues`: the film's centre is half black exactly at depths 14, 15, 18, 27 and 30 mod 31.
* `Rule30NineTenthsRing.rigid_left_of_bounded`, `aligned_of_bounded`, `left_unique`, `return_multiple`, `ring_width`,
  `sharp_ring`: the replaced entry's theorems. A bounded deficit fixes the whole left half to one ten-tick film of 155
  columns, and every ring at the corner has width divisible by 155.

The verifier's kit revision lacks `Rule30SourceObservables`, `Rule30SourceDensityRegion`, `Rule30DensityEscape` and
`Rule30NineTenthsRing`, so they are carried from the kit's main below, with their namespaces moved under
`Rule30Submission` and nothing else changed.
-/
