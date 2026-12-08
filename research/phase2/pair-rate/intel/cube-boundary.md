# A cube inequality for the physical flip bound

For an observable $F$ of $n$ independent fair input bits, let $m_y$ be the number of inputs producing output $y$. Let $D$ count directed single-bit changes that change the output. Then

$$H(F)\le 2^{-n}D=\sum_{j=1}^n \Pr\{F(X)\ne F(X^{(j)})\}.$$

This is the classical weak edge-isoperimetric inequality summed over the output fibres. The Rule 30 application identifies which physical single-bit changes are counted for a two-column word. [Ellis, Keller and Lifshitz, Corollary 1.2](https://arxiv.org/pdf/1702.01675#page=2) · [Finite-cube proof](CubeBoundary.lean) · [Explicit coordinate flips](CubeTable.lean)

To see the count directly, let a subset have $m$ vertices and $e$ directed internal edges. The inequality $2^e\le m^m$ follows by splitting on one bit. If the sections have sizes $a\le b$, their matching points contribute at most $2a$ directed cross edges. The elementary merge estimate is

$$(a+b)^{a+b}=((a+b)^2)^a (a+b)^{b-a}\ge (4ab)^a b^{b-a}=2^{2a}a^a b^b.$$

Both the empty set and a one-vertex cube satisfy the formula with $0^0=1$.

Sum internal edges over all output fibres. The sum is $n2^n-D$. Multiplying their bounds gives the integer statement checked by **Table.entropy_influence**:

$$2^{n2^n}\le 2^D\prod_y m_y^{m_y}.$$

Taking a base-two logarithm gives the Shannon inequality. A second kernel theorem, **changes_tab**, identifies $D$ with the sum over all input assignments and all single input-coordinate flips. The normalization counts both orientations of a hypercube edge.
