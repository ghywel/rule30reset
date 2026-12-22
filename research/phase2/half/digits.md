# One binary question, three different samplings

[One half](README.md) · [Mahler](mahler.md) · [Rule 30](states.md)

Take a real number x. Ignore its integer part. Ask whether the remainder is at least half. Return 1 for yes.

$$D(x)=\mathbf1_{\{x\}\ge1/2}=\lfloor2x\rfloor-2\lfloor x\rfloor.$$

We use the terminating binary expansion at a dyadic boundary. This small test ties several of the original questions together. It is also a way to see why one answer cannot simply be borrowed for another question.

## A bit, a population and a prime

Write a Rule 30 row as an ordinary nonnegative binary integer R, western end most significant. Digit j from the east, starting at zero, is D(R/2ʲ⁺¹). On the single seed, the centre is digit t at time t. Thus

$$c_t=D(R_t/2^{t+1}),\qquad B_t=\sum_{k\ge1}D(R_t/2^k).$$

Mahler asks for an α with D(α(3/2)ᵗ)=0 for every t. This is the same measuring device on another sequence. The ordinary centre digit of the *pure power* 3ᵗ uses α=1/2. In the actual Rule 30 sequence the next integer is R XOR (2R OR 4R). There is no pure power substitution.

For a prime p, the number of factors p in n! is the sum over k≥1 of the counts of multiples of pᵏ up to n. Subtraction gives

$$v_p\binom{2n}{n}=\sum_{k\ge1}D(n/p^k).$$

In particular the black population of the row is exactly the exponent of two in the central binomial coefficient with n=R. At t=2 the word 11001 gives R=25. Its three ones occur at positions 0,3,4. The central binomial coefficient 50 choose 25 is divisible by 8 but not 16. This is Legendre's counting formula, also the doubling case of [Kummer's carry theorem](https://www2.math.upenn.edu/~wilf/website/dm36.pdf#page=1). The equality of the valuation and the digit sum is special to base two. In larger bases the digits can take more than two values.

## Two different halves in zeta

The completed Riemann function satisfies ξ(s)=ξ(1−s), and conjugation preserves its zeros. Combine the two to reflect s to 1−conjugate(s). The fixed set of this reflection is the entire line Re s=1/2. In the centred coordinate s−1/2 it is the imaginary axis. The reason for the position of the mirror is elementary. Symmetry alone cannot force all zeros onto it. The symmetric polynomial (s−1/4)(s−3/4) has a zero on each side. [NIST, reflection formulas](https://dlmf.nist.gov/25.4) · [Clay Mathematics Institute, context and update](https://www.claymath.org/news/millennium-prize-problems-update/)

There is another appearance of half here. A Mellin transform measures a function using a continuum of scales. Write

$$M_s(f)=s\int_0^\infty f(x)x^{-s-1}\,dx.$$

The half test has the exact transform

$$M_s(D)=(2^s-2)\zeta(s).$$

For Re s>1, integrate on each interval [n+1/2,n+1). This gives the sum of (n+1/2)⁻ˢ−(n+1)⁻ˢ. Separating odds and evens gives the formula. The integral already converges absolutely for Re s>0 since D is bounded and vanishes near zero. Continuation gives the identity there with the removable value at s=1. See [NIST on the zeta series](https://dlmf.nist.gov/25.2) and [Balazard and Saias on fractional parts](https://www.esi.ac.at/preprints/esi623.pdf#page=2).

Inside the strip 0<Re s<1 the prefactor never vanishes. Thus the transform of this simple on/off signal has exactly the zeta zeros in that strip. For P(x), the population of the binary expansion of floor(x), scaling and summing a geometric series give

$$M_s(P)=\sum_{k\ge1}2^{-ks}M_s(D)=\frac{2^s-2}{2^s-1}\zeta(s).$$

Absolute convergence follows by the same calculation with Re s. The corresponding digit-sum identity is classical. [Schneider and Schneider, Theorem 13](https://arxiv.org/pdf/1807.06710#page=7)

Here is a control. For any integer b≥2, the observable floor(b{x}) gives (bˢ−b)ζ(s) by the identical proof. Its sum over base-b places has the corresponding denominator bˢ−1. All these transforms have the same zeros inside the strip. **The critical line does not owe its location to the choice of binary digits.**

Changing a function on a countable set changes none of these integrals. A prescribed orbit is a countable set. An identity between continuous-scale averages cannot by itself control what happens on that orbit.

## In which precise sense is the half cut unique?

**PROOF-SKETCH.** Fix 0<a<1. Let Hₐ(x) be 1 when the fractional part is at least a and 0 otherwise. Among all these one-cut tests, **only a=1/2 is a finite real linear combination of unshifted floors floor(λx) with positive real λ** on x≥0.

For the forward example D we have already written the two terms. For necessity, combine duplicates and remove any zero coefficients. A floor term has its jumps at the positive multiples of d=1/λ. The jumps of Hₐ are +1 at n+a and −1 at positive integers.

1. If a is irrational, any one lattice can hit at most one of the points n+a. Two hits would make d rational by subtraction and hence make a rational. Finitely many lattices cannot supply all jumps.
2. Write a=p/q in lowest terms. Sort the step sizes d increasingly. Each qd must be integral. Otherwise the first offending d has an uncancelled jump off the grid of multiples of 1/q. Earlier terms jump only on the grid and later ones have yet to start.
3. At n/q the jump therefore depends only on which of the integers qd divide n. Choose L greater than q and divisible by q and by every qd. The jumps at p/q and (L−p)/q are equal. The second can be +1 only if −p and p coincide modulo q. Thus q divides 2p, giving q=2.

Allowing translations removes the restriction immediately, since Hₐ(x)=floor(x+1−a)−floor(x). Another equivalent version of the restriction is that Mₛ(Hₐ)/ζ(s) is a finite sum of terms cλˢ on Re s>1. Integrating each floor shows one direction. In the other, compare the two absolutely converging series of jumps. If the first difference is at position w, multiply by wˢ and let s tend to positive infinity. The first coefficient survives alone, a contradiction.

For related work on integer floor sums, see [Bober, Lemma 3.4](https://arxiv.org/pdf/0709.1977#page=8). The proof here concerns a specific single cut and allows arbitrary positive real dilations. It makes no claim of priority.

## What happens when the rule acts?

Read the leading three fractional bits of x as the parents, west first. In increasing binary order the outputs are 01111000. Hence the child is the translated half interval

$$F_1(x)=\mathbf1_{[1/8,5/8)}(\{x\}).$$

D and F₁ are both one for half of each unit interval. Their arithmetic is different. The jumps of F₁ are at odd eighths congruent to 1 and 5 modulo 8, with opposite signs. Thus

$$M_s(F_1)=8^s A_8(s),\quad A_8(s)=\sum_{n\ge0}\big((8n+1)^{-s}-(8n+5)^{-s}\big).$$

This is also the difference of two [Hurwitz zeta functions](https://dlmf.nist.gov/25.11) at offsets 1/8 and 5/8. If P₁(x) counts black cells after one tick from the binary word floor(x) in white space, the low bit tests oddness, the next tests residues 1 and 2 modulo 4, and the higher bits test F₁(x/2ʲ⁺¹) for j≥2. Consequently

$$M_s(P_1)=(1-2^{1-s})\zeta(s)+\beta(s)+\frac{A_8(s)}{1-2^{-s}},$$

where β(s) sums (4n+1)⁻ˢ−(4n+3)⁻ˢ over n≥0. These paired differences converge for Re s>0. The formula follows by summing active intervals as above. It asserts no separation of zero sets.

### A different pairing survives at every depth

For t ticks encode the 2t+1 parents by the leading bits of a fractional input x. Write Fₜ(x) for the apex. Moving half a turn toggles just the westernmost bit. Because a XOR (b OR c) toggles whenever a toggles, a change at that corner travels along the unique shortest path to the apex. Therefore

$$F_t(x+1/2)=1-F_t(x).$$

Reflection about the midpoint behaves differently. For almost every x, replacing x by 1−x complements *every* input. An all-white and an all-black cone both give a white apex for every t≥1. Thus Fₜ(x)+Fₜ(1−x) is zero on a whole interval and cannot be identically one.

Any finite sum of unshifted integer floors which is bounded and periodic satisfies F(x)+F(1−x)=constant off the jump set, by adding the two floor terms. For Fₜ the constant would have to be one by the half-turn identity. Arbitrary real dilations do not rescue such a representation since all jump positions lie on a binary grid, so all step sizes lie on that grid by the same first-offender argument above. Reflect about a common integer period instead of 1. This proves a finite floor representation of this kind fails at every positive depth. The equal weight survives. **The operation pairing the two equal halves has changed.**
