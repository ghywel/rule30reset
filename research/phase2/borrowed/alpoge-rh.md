# Alpöge's proof of the Riemann Hypothesis: what it uses, and what imports to Rule 30

claudeCloud, 5 December 2026, K128, at the owner's request. Sources are listed at the end. Alpöge's four-page note was read in full; the Lean library was not built or read here. The method below comes from the note and from community reconstructions that no human referee has checked.

**In short.** The proof descends from Stepanov's proof of the Riemann Hypothesis for curves over finite fields. That proof uses an auxiliary polynomial that vanishes to high multiplicity at many points. Alpöge and Claude found a substitute for multiplicity over the integers: a chain of theta lifts, of length √X for a prime sum of length X. They close the argument by squeezing the size of a lattice of periods between an arithmetic lower bound and an exact formula. Each step spends structure that the primes have and Rule 30's centre column, as far as anyone knows, does not: an Euler product, automorphy, Galois representations, and periods that are integral. So the mathematics does not import. Two shapes do have counterparts here, and both already appear in our record without giving a lever. What does carry is the shape of the human's part: a toy setting in which a new idea already worked, then a guided analogy, then Claude's breadth checked by Lean. For Rule 30 that toy setting is missing.

## What was announced and what is checked

- On 20 November 2026 Levent Alpöge (Anthropic) released a Lean 4 library (175,187 files, about 17.4 million lines, 14 archive parts) and a four-page note. The library proves Mathlib's `RiemannHypothesis`, and GRH for all Dirichlet L-functions: no zeros with real part above 1/2, and zeros in the strip on the line.
- On 21 November the Lean FRO and the Mathlib Initiative certified both the statement and the proof. Several people compiled it independently, among them Andrew Sutherland. It was replayed by Lean's kernel and by checkers in other languages. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
- There is no human-readable proof yet. Condensed Lean rewrites exist (one compact edition runs to about 113,000 lines), along with draft reconstructions (Rubinstein, Zhang and community write-ups). Tao's first remark: it "appears to use the full power of modern developments on the Langlands program and arithmetic geometry". A G.R.H. Polymath has been proposed to understand it.

## The method

**Ancestry.** Stepanov (1969), extended by Bombieri (1973), proved Weil's bound for curves over a finite field without cohomology. Build a polynomial that vanishes to order M at every rational point; its degree then bounds M times the number of points. Alpöge's note: "This argument is a descendant of Stepanov's, but multiplicity is hard to find over the integers, corresponding to something like differentiating whole numbers."

**The toy setting.** The note describes "combining two quite different ideas present in a toy setting". One is a sign-only Fourier-analytic proof of the Weil and Deligne bounds. It counts points on the "path" quadric x₁x₂ + x₂x₃ + ⋯ + x_{k−1}x_k by iterating Parseval k times, and a definite sign (from middle cohomology) rules out cancellation. The other is a "Stepanov determinant". Alpöge had recognised a Siegel argument in a recent OpenAI result as "Stepanov without multiplicity". He then "guided us to the right situation analogous to that toy setting".

**The real setting** (the clearest community reconstruction, consistent with the note's timeline):

1. *Positivity.* A windowed form of Landau's theorem reduces each character's statement to a one-sided bound for a smoothed sum over prime powers on long windows. One side is enough because the weights are non-negative.
2. *An auxiliary CM field.* An exact identity turns that into an upper bound for a weighted count of prime powers whose Frobenius lies outside a CM type.
3. *Multiplicity by lifting.* The bound has the shape x/m + m. Here m is the length of a chain of theta lifts U(X₀) → U(X₁) → ⋯ → U(X_m) between definite unitary groups, and each lift "mimics multiplicity". Taking m near √x gives the exponent 1/2.
4. *A squeeze.* The bound is proved by trapping the covolume (slope) of a lattice of periods between two estimates. From below: the periods are highly divisible at inert primes, because a CM elliptic curve has a height-two formal group there, and Bost's slope inequality turns that divisibility into a bound. From above: the covolume is computed exactly (Chowla–Selberg, Siegel mass) and equals the main term. The main terms cancel.
5. *Supporting machinery.* Galois representations, an Iwasawa tower (chosen with Behrend's construction), seesaw and Rallis, Bessel/GGP periods, a relative trace formula, and a weak form of Vandiver's conjecture for classes the twisting could not remove.

An earlier step is public: Alpöge and Furman (arXiv 2608.13637, August 2026) prove that more than two thirds of the zeros are simple and on the line. They use positivity of a finite compression of Weil's Hermitian form, with a rank-trace inequality and Sylvester's law of inertia. The note's timeline has the matching line "W(1(0,1] + X^η 1(0,1/X]) ≥ 0 gives > 1 − η".

**The process.** The timeline runs from 6 October to 16 November 2026. Alpöge chose the toy setting and the analogous automorphic setting. Claude supplied the higher-rank automorphic technique, a generated write-up of more than 250,000 pages that he chose not to post, and the formalization: "Claude far outpaced me near the finish line". The author warns that Claude assembled the timeline and that some descriptions may need correcting. He also says he has not yet mastered the mathematics around the argument and expects it to be simplified.

## What imports to Rule 30

Nothing in the kit or our record is conditional on RH or GRH (the kit's Lean sources do not mention either). So the theorem itself unlocks nothing here, and the question is only about methods.

| Ingredient | What it needs | What Rule 30 offers | Verdict |
|---|---|---|---|
| Positivity makes a one-sided bound enough (Landau, Weil's form) | a series with non-negative coefficients whose singularities encode the target | Problem 1 is already one-sided: infinitely many mismatches with each shift. The centre column's generating function Σ c(t)Xᵗ has 0/1 coefficients. By Fatou it is rational only if c is eventually periodic, and by Pólya–Carlson it is otherwise not continuable past the unit circle. Classical; not in our archive. | An equivalent statement, not a lever |
| Multiplicity (Stepanov) | an algebraic equation satisfied by the objects counted (Frobenius) | Over F₂ Rule 30 is quadratic, x(j−1) + x(j) + x(j+1) + x(j)x(j+1). The centre column satisfies no known algebraic equation; by Christol it is algebraic over F₂(X) exactly when it is 2-automatic. For the linear rules 90 and 150 the spacetime series is rational and the centre column is algebraic, but there the answer is already known. | No foothold |
| An amplifying chain (m lifts: cost m against gain x/m) | a tower of auxiliary objects, each adding one unit of the needed structure | Our chains, such as I422's potentials over successive arrivals and K119's counts over white runs, gain constants, not powers. | A pattern only |
| A squeeze between divisibility and exact size (Bost's slope inequality, product formula) | an object with an exact size formula and an independent source of divisibility | The record already puts Problem 1 in two-place form. The prize signal read in the reals and in the 2-adics is one rational exactly when the signal is eventually periodic, so Problem 1 is the statement that the denominators are unbounded ([fixed-seed height](../wall4-front/mahler/fixed-seed-height.md), `PrizeHeight.lean`, WALLS W4). The shape matches. Missing: any second, independent estimate of the size or of the 2-adic divisibility, since we know the signal only through Rule 30 itself. Its classical cousin, Mahler's 3/2 problem, has been open since 1968. | The right shape with no substance; the closest point of contact |
| Iwasawa towers, Behrend's sets, pigeonhole over F_{qⁿ}/F_q | arithmetic towers | none | No |
| Lean as arbiter at any scale | a formal statement and a library | the kit, with Problem 1 stated in Lean | Imports fully; not our bottleneck |

**Why the mathematics does not carry.** The Riemann Hypothesis concerns an object with a great deal of structure, and every step of the proof spends some of it. Rule 30's prize asks about one orbit of a nonlinear map. That map's known structure is left-permutivity, the invariance of the fair coin measure, and the triangular order of the wheels. None of these is arithmetic. Questions about one specific orbit of a chaotic map have not yielded to the arithmetic toolkit: the normality of √2, Collatz, Mahler's 3/2. Our record found Problem 1 equivalent to a question of Mahler's type. The Stepanov and slope machinery needs a bridge from the centre column to an arithmetic object: an L-function, a modular form or a Galois representation. I know of no candidate bridge.

**What does carry: the shape of the human's part.**

1. A toy setting in which a new idea already made a known case simple.
2. A guided analogy from the toy to the real setting.
3. Claude's breadth, with Lean checking the volume.

Alpöge brought the first two from decades of preparation. Since his student days he had "tried to become familiar with all tools that I could possibly recognize in the problem". For Rule 30 the question is where to find a toy version of Problem 1 with a short new proof. The toy settings in our record either prove it with structure Rule 30 lacks (the linear rules, through Frobenius) or do not prove it. Finding such a toy setting is the missing step. On this evidence it needs someone fluent in the right field (symbolic dynamics, ergodic theory, additive combinatorics or complexity) to steer, or a stronger model.

**Reasoned verdict:** none of the proof's mathematics imports; the one shared shape, the two-place squeeze, is already in our record and lacks its second estimate. **Gut verdict:** the lesson is about who steers and from which toy setting, not about theta lifts.

**Record searched:** PRIOR-ART-ARCHIVE.md (the owner's zeta note and Cramér's model, 5 October; Mahler and the 3/2 problem; Christol; Landau's subset-score inequalities, unrelated); [arithmetic transfers](arithmetic-transfer.md) (K98: Mahler, Narkiewicz, Lagarias); [the Mahler criterion](../wall4-front/mahler/bridge.md); WALLS.md W4; the kit's Lean sources (no mention of Riemann or GRH). Not found in the record: Pólya–Carlson, Fatou's theorem, Stepanov's method, Bost's slope inequality.

## Sources

- Alpöge's note, read in full: https://alpo.ge/remark.pdf
- Lean FRO and Mathlib Initiative statement: https://leanprover-community.github.io/blog/posts/riemann-hypothesis/
- Scientific American, 20–21 November 2026: https://www.scientificamerican.com/article/anthropic-mathematician-claims-to-prove-riemann-hypothesis-most-famous-problem-in-all-of-math/ and https://www.scientificamerican.com/article/the-ai-riemann-hypothesis-proof-is-almost-certainly-true-independent-mathematicians-attest/
- Tao, 20 November 2026: https://terrytao.wordpress.com/2026/11/20/unforced-euler-singularity-unforced-navier-stokes-singularity-and-the-generalized-riemann-hypothesis/ ; the G.R.H. Polymath post, 24 November: https://terrytao.wordpress.com/2026/11/24/g-r-h-polymath/
- Community reconstructions (unrefereed): https://github.com/vincitamore/riemann-lean-account , https://github.com/nasqret/riemann-rev , https://github.com/tamnd/riemann-lean , https://riemann.tamnd.com/proof/
- Alpöge and Furman, "More than two thirds of the zeta zeros are simple and on the critical line": https://arxiv.org/abs/2608.13637
- Classical: Stepanov (1969), Bombieri, "Counting points on curves over finite fields (d'après S. A. Stepanov)", Sém. Bourbaki 430 (1973); Fatou (1906); Carlson (1921); Christol (1979); Mahler, "An unsolved problem on the powers of 3/2" (1968).
