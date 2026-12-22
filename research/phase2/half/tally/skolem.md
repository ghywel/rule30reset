# What the four exact returns tell us

22 December 2026 · R370 · PROOF-SKETCH · [Study design](design.md)

The example really does balance at generations **2, 4, 11 and 50**, and never again.
The key is that three signed counts determine their own next values. For the accumulated
Rule 30 pyramid we can say exactly what such a linear description would require.

## The substitution

Start with X at generation zero. Apply X → XZ, Y → XY and Z → xxxY, with the cases
interchanged for lowercase parents. In the vector `v = (X−x, Y−y, Z−z)` the letters
stand for counts. The total lead is `s = sum(v)`. Each parent contributes one column
of the following matrix.

```text
        ⎛ 1  1 −3 ⎞
M     = ⎜ 0  1  1 ⎟      v(0) = (1,0,0)ᵀ      v(n+1) = M v(n)
        ⎝ 1  0  0 ⎠
```

At generation 50 the three signed counts are **884,763,262,976**, **−201,863,462,912**
and **−682,899,800,064**. Their sum is zero. One generation earlier the sum is
−884,763,262,976 and one later it is 2,731,599,200,256. In fact `det M = 4`, so the
three counts can never all vanish together. Starting with x gives the opposite vector
even at a tie.

The characteristic polynomial is `p(z) = z³ − 2z² + 4z − 4`. By Cayley–Hamilton,
`s(n) = u(n+2)` where u is [Berstel's example](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LinearRecurrenceSequencesPartII.pdf#page=52).
The first three values of s are 1, 2, 0.
Here is an exact replay of the finite part of the argument.

```python
u = [0, 0, 1]
while len(u) <= 53:
    u.append(2*u[-1] - 4*u[-2] + 4*u[-3])
assert [i for i, x in enumerate(u) if x == 0] == [0, 1, 4, 6, 13, 52]
assert u[51:54] == [-884763262976, 0, 2731599200256]
```

[Beukers, Theorem 1, p. 165](https://numdam.org/item/CM_1991__77_2_165_0.pdf#page=2)
bounds the number of zeros of a nondegenerate rational ternary recurrence by six.
The recurrence extends backwards over the rationals because the last coefficient is
nonzero. To check nondegeneracy, p is strictly increasing on the real line and its real
root a lies strictly between 1 and 2. A rational root would have to be an integer, so
the cubic is irreducible. The complex pair have common modulus different from a.
Equality would imply a³ = 4 by the product of the roots, then p(a) = 0 forces a = 2.
Thus the ratio of a real and a complex root cannot be a root of unity. Neither can the
ratio of the complex roots, since an automorphism of the splitting field sends one of
them to a and preserves roots of unity. This verifies the bound. The two extra zeros at
0 and 1 precede the start of the substitution.

## Which problem has been decided?

The Skolem problem asks whether a given integer linear recurrence with constant
coefficients ever hits zero. A fixed substitution on finitely many letters gives such
a recurrence for any signed count by its matrix of letter counts. Conversely, an
integer recurrence can be encoded by such a substitution. Store its consecutive terms
in a vector and change integer coordinates so that their new sum is the first old term
(replace the first coordinate by itself minus the sum of the others). The resulting
integer update matrix gives a rule for each column by spelling positive entries in
uppercase and negative entries in lowercase. Reverse case for the opposite parent.
A fresh starter letter can emit the initial vector in one step. A cancelling pair
represents a zero vector if empty words are forbidden.

The [July paper by Luca, Ouaknine and Worrell](https://arxiv.org/abs/2607.15510)
predates a change in status. On 16 December 2026
[Andrew Sutherland reported successful independent verification](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/index.html)
of the Alpöge–Anonymous–Claude Lean proof. The
[published statement](https://math.mit.edu/~drew/alpoge-anon-claude/projects/03-effective-mordell-skolem-ridout/logs/SkolemProblem.lean)
includes decidability, a computable bound for a first zero if one exists, and a computable
description of all zero indices. The input includes the recurrence itself.

## What that would require of Rule 30

Let B(t) count the black cells at tick t from the single seed. The accumulated lead
after N rows is `D(N) = 2∑_{t<N} B(t) − N²`. We seek a zero with N **positive**.
The identity `D(t+1) − D(t) = 2B(t) − 2t − 1` makes an eventual linear recurrence
for D equivalent to one for B, by taking differences or partial sums.

**For this seed, that would be equivalent to B(t) eventually following a straight
line on each residue class modulo some fixed q.** The lines may be different.
Discard the initial transient. Under a constant-coefficient linear recurrence,
the shifts of B span a finite-dimensional space. Choose d evaluation sites that
distinguish all linear combinations of shifts, where d is the dimension. This is
possible because evaluation at all sites separates the sequences. The integer span
of the shifts now embeds in ℤᵈ as a full-rank subgroup and is preserved by the shift.
In a basis of this lattice the shift has an integer matrix. Its nth power grows at
most linearly, since each basis vector is a fixed combination of shifted sequences
and B(t) ≤ 2t+1 at every site.

Every eigenvalue therefore has modulus at most one. The characteristic polynomials
of the powers have bounded integer coefficients, by the elementary symmetric formulas.
Only finitely many polynomials occur. Each eigenvalue thus has only finitely many
different powers, so it is zero or a root of unity. After the zero part dies, a common
power q leaves only eigenvalue one. The binomial expansion of that power's iterates
gives a polynomial on each residue class, at most linear by the growth bound.
Conversely such lines give `B(t+2q) − 2B(t+q) + B(t) = 0` eventually.

Given a proved description of this kind and its onset, D is at most quadratic on
each class. Testing for an exact tie would reduce to the finite prefix and finitely
many integer quadratic equations. The missing step is to establish such a description
or another way of deciding the zeros. A finite fit alone cannot supply it.

## Could a tie erase which colour founded the pyramid?

Compare the single black seed in white with its colour reverse, one white hole in
black. Count both histories in the same interval from −t to t at tick t. Rule 30
treats the colours differently. At tick one the neighbours 110, 101 and 011 produce
0, 0 and 1, and 111 gives 0 everywhere else. **The white hole has become a single
black seed one place east.** At every later tick its row is the ordinary seed row
one tick earlier shifted one place east, wholly inside the counting interval.

The reversed start therefore has exactly the black count of the first N−1 ordinary
rows over its first N rows. Its accumulated lead H satisfies

```text
D(N) − H(N) = 2 B(N−1) > 0       for every N ≥ 1.
```

The black edges guarantee strictness. Even if the ordinary pyramid were to tie,
the reversed history would still have a strict white lead. This separates the two
histories for all time while leaving the existence of a tie open.
