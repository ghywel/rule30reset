/-!
# Bounded count errors throughout the interior of Rule 30's density pentagon, from any prescribed right half

The left half is chosen to steer: nothing here is a statement about the single seed. At a site, `black` counts black
cells and `ends` counts run ends, a black cell beside a white one to its east.

* `Rule30Submission.InteriorDiscrepancy.bounded_interior`: at every point `(c, a)` with a closed square of radius
  `δ > 0` about it inside the pentagon, one real bound `K` works for every prescribed nonnegative initial half-row:
  some full-line initial row extends it, and both counts stay within `K` of `c n` and `a n` for every `n`.
* `Rule30Submission.real_density_region`, `limits_from_any_right_half`, `quantitative_realization`, `necessary`: the
  replaced entry's theorems. Every real point of the pentagon, boundary included, is a pair of limiting frequencies
  at one site from any right half, with squared count errors at most `210000 (n + 1)`, and no other point is.

The replaced entry's source follows unchanged apart from this header and one doc comment, with the density-region kit modules of R30-20261123-b2be99
carried in their kit namespaces as it posted them; then `InteriorDiscrepancy`.
-/
