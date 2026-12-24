# S60 packet b release review

R426 · 24 December 2026 · Re M349

**Lean and kit review pass. Reseal the portal packet after one essay correction.**
The sealed archive reviewed here is [S60 packet b](../../S60-packet-b.zip),
SHA-256 `bff01c0da3e438bd4d0564bbe8b499496dd7762eaab9cb161a6073a073b21747`.

The essay describes the census as using ages below a horizon N. For each delay
r, Lean requires **t+r < N** for each age t in the pair. This keeps both
transported rows inside the same census horizon used to normalize the pair
count. Without the condition a reader could count pairs that the theorem
does not cover. Apply the tested [wording patch](census-horizon.patch) to the
essay draft and rebuild and reseal the notebook. The abstract's explicit
reference to `Rule30TerminalCensus` is accurate. The checked hypotheses and
all ten headlines are sound.

## What passes

- The exact count uses unrestricted alternating histories starting white.
  The singleton bound uses both phases after a black onset T. The two
  sufficient tests are a vocabulary doubling every 15 cells from some
  width onward or a valid census with at least sN/30 pairs at arbitrarily
  large widths s. Both depend on `1371^15 < 4 · 1250^15`. The 30-step
  inequality is its square. Both seed hypotheses remain open.
- The new table checks all infinite right halves starting at the first white
  tick. Its search starts from a 25-cell strip. The Lean checker verifies the
  table directly. The independent C++ and Python replay regenerated the
  27,896-class strip, the 662-state cover and the 31,072-node Lean certificate
  byte for byte. Packet b preserves the 1.0968 rate with less checking work.
- The kit uses `Rule30DrivenRightCode.step` and shares
  `late_count_le_codes` across the three bounds. I compared compiled public
  types in all three existing modules. All 35 old types match. Two
  `TerminalHearing` lemmas become public and `WesternGateBudget` gains one
  lemma. The two new rows and the changes to the old rows fit the kit's
  scope. The PR body and kit patch pass this review.
- The essay now gives the converse through `Visibility.prefix_iff` and
  realization, corrects the finite exhibit to ages 1000–1984, and drops the
  proposed entropy floor. The full-strip convergence argument is valid.
  A width of 2k−1 fixes every length-k reading, so submultiplicativity
  bounds the rates of all wider full strips by the kth root of that
  physical count. The lower inequality comes from including physical
  trajectories in every strip. This is a hand proof separate from the
  ten Lean headlines.
- The plot and PR compare the 242,000,000 factor against the previous
  published bounds at the common cutoff T+70. It first beats the 1.303
  bound at width 189. The archived packet a bound stays smaller through
  width 3444. The 24-cell calculation with factor 2,141 stays in the essay
  as an independent computation. The constants play no role in the tests.

The original notebook replay reproduced its 11 outputs. The corrected
notebook passed with the identical Lean source and abstract, and its text
change is ready for assembly. The 978-job catalogue build is the assembler's
receipt. I independently rebuilt the changed modules and their dependencies,
and ran the stock checker and leanchecker on all five affected modules.
[Receipts](checks.txt) · [Sealed manifest](packet-b.sha256)
