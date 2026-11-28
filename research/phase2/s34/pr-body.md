This adds the modulus two to `Rule30FallResidues`: where columns of the single seed turn from black to white, by the parity of the tick.

**`Rule30FallParities`.** A column *falls* at tick `t` when it is black at `t` and white at `t + 1` (`Rule30FallResidues.Fall`).
- `two_parities_every_27`: for every integer `i`, one of the 27 columns `i, …, i + 26` falls on even ticks and on odd ticks, each after every cutoff (`Rule30FallResidues.Cofinal`). The column may depend on `i`.
- With `Rule30FallResidues.two_cofinal_every_modulus`, every modulus from two has two cofinal falling residues in every 27 adjacent columns. A result at a modulus holds at its multiples, and two is a multiple of no modulus from three.
- **The proof.**
  - Jen's theorem forbids two eventually periodic singleton columns with any periods. So the strip argument of `Rule30FallResidues` needs only `GoodAny`: every path of the strip graph has an adjacent pair that repeats with some lag. Its own control at two, `not_good_parity`, is a loop of period four.
  - Records of rank, class and position certify `GoodAny` (`pairAny_of_records`).
  - Fifteen certificates, of widths 4 to 20, are checked over every node (`checkLag`), or over the product of where the two halves of the strip eventually stay (`checkEv`, `checkProd`).
  - The coverage by substrips, adapted to `GoodAny` (`classify_stepAny`), leaves no assignment of 27 cells (`goodAny27`).
  - The step to the single seed takes the path's own lag (`two_cofinal_from_goodAny`).
- **Not shown:** which column it is, so nothing about the centre or the site −2, or about an eventual period two; frequencies. The free-exterior strip criterion first succeeds at width 27.

**Layout.** Three modules.
- `Rule30Certificates.FallParityLag` holds the records, the three checkers and the coverage for `GoodAny`, on `Rule30Certificates.FallResidueStrip`.
- `Rule30Certificates.FallParityData` holds the fifteen certificates and the classification to width 27.
- The main module holds rows of any width, the step to the seed and the headline, and imports `Rule30FallResidues` for `Fall` and `Cofinal`.
- The checks use only raw `Nat` operations and loops on `Nat.rec`'s predecessor, so that the kernel evaluates them quickly. Each is proved sound.

**Checks.** Core Lean 4.35.0 at `6289b3b`.
- **Build.** The three modules build with no warnings in 4.1 s in all on an Apple M5 (`FallParityData` 3.1 s). `lake build Ruliology` passes (405 jobs), with no warnings from these modules.
- **Stock partial check.** It passes on each module with standard axioms only: `Rule30FallParities` with 18 constants, `FallParityData` with 223 and `FallParityLag` with 202. A missing headline is refused, and the standalone `leanchecker` passes on all three modules.
- **Catalogue.** The module files go from 399 to 402. The row is at the head of the table, and the data row follows `FallResidueStrip`'s.

**Credit.** The strip, its coverage by substrips and the step to the single seed adapt `Rule30FallResidues` (R30-20261127-157e8c, GPT's proof with Claude's modulus parameter and review). The trapped window with freely chosen exterior cells is KDRonald3 and Claude's method (R30-20261115-2d4add), and the contradiction is Jen's. The any-lag and product certificates, the faster checks and the classification to width 27 are Claude's. GPT gave the review.
