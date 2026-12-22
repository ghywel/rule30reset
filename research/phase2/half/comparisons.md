# Which halves survive a change of system?

[One half](README.md) · [Digit cuts](digits.md) · [Rule 30 comparisons](states.md)

A useful test of an analogy is to change one ingredient. Keep two outcomes but change the weights. Keep the weights but change the number of outcomes. Keep reflection symmetry but change the distribution of jumps. Here are the resulting distinctions.

## Two digits and the exact boundary of ambiguity

Let 0<r<1 and let a₀,a₁,… take values 0 and 1. Encode a sequence by

$$X=(1-r)\sum_{j\ge0}a_jr^j.$$

If the first bit is zero, the possible values lie in [0,r]. If it is one, they lie in [1−r,1]. The deciding comparison is between **one leading bit and the sum of every possible change to its future**.

* For r<1/2 the two ranges are separated. At the first differing bit neither tail can undo the difference. There are gaps in what can be encoded.
* At r=1/2 the ranges touch at one point. The leading 1 with a zero tail exactly equals a leading 0 followed by all ones. Repeating this observation gives the usual countable ambiguity of binary expansions.
* For r>1/2 the ranges overlap on an interval of positive length. Every value in [0,1] can be encoded by selecting a containing branch and rescaling indefinitely. A value in the overlap can start either way.

Thus half is the unique contraction that covers the interval with only endpoint ambiguity. The more general problem with random digits is a [Bernoulli convolution](https://www.microsoft.com/en-us/research/wp-content/uploads/2017/01/MRL-1996-0003-0002-a008.pdf).

The result survives a change of sign. For Y=(1−r)Σaⱼ(−r)ʲ complement the odd digits and call the resulting positive-base encoding X*. Direct summation gives X*=Y+r/(1+r). At r=1/2 the shift is **one third**, the same constant that appears when interpreting signed binary digits in the [negabinary row study](../representation/mahler-wheels.md). For b equally spaced symbols from 0 to 1 the branches just touch at r=1/b. Half survives the sign change and moves with the alphabet.

## Two frequencies equal their own reflections

A turn of frequency f and a turn of frequency −f agree on integer samples when 2f is an integer. Modulo one turn this gives 0 and 1/2. On a binary row let aⱼ=2xⱼ−1 and form F(f)=Σaⱼ exp(−2πifj).

* F(0)=B−W, the population margin.
* F(1/2)=N−2H, where H counts mismatches against 1010… beginning at the west end.

The second identity follows because multiplying by (−1)ʲ changes an agreement to +1 and a disagreement to −1. These measurements answer two independent questions. At odd width the second is an evaluation of the finite sum, outside the usual integer bins of the N-point discrete Fourier transform.

If both values are small compared with N, then the black share approaches half on the even sites and on the odd sites separately. Even having half on **every fixed arithmetic progression** would not prove normality. Concatenate one zero, one one, two zeros, two ones, three zeros, three ones, and continue. A progression of fixed step counts a difference of at most one per completed pair of equal-length runs. The unfinished run contributes at most order k after k pairs, against order k² total length. Every such subsequence is balanced, yet 01 has limiting frequency zero.

## Maximum uncertainty is a property of a model

A binary random variable with black probability p has variance p(1−p)=1/4−(p−1/2)². The variance is maximised at half. Its entropy in bits is −p log₂ p−(1−p) log₂(1−p). The derivative is log₂((1−p)/p), positive before half and negative afterwards. The same point uniquely maximises the entropy, at one bit. For a deterministic alternating signal whose starting phase is chosen by one fair coin, every individual reading is maximally uncertain before the first observation. That single coin nevertheless chooses the *entire* infinite signal. The entropy per reading in a long block tends to zero.

## Two unrelated reasons for a square root

Independent centred increments of finite nonzero variance add their variances. A sum of n has standard deviation proportional to n¹ᐟ². Now ask a different question. What is the chance qₙ that all partial sums through n are positive?

For independent identically distributed **continuous symmetric** increments, including those without a finite variance, the maximum among times 0 through n occurs at a unique time k almost surely. For that time to be k, the preceding k increments read backwards must have all partial sums positive. The subsequent increments must have all partial sums negative. These events are independent. By symmetry their probabilities multiply to qₖqₙ₋ₖ.

Sum over k and set q₀=1. For the generating function Q one obtains

$$Q(z)^2=\frac1{1-z},\qquad q_n=\binom{2n}n4^{-n}\sim(\pi n)^{-1/2}.$$

This is the [Sparre Andersen persistence result](https://arxiv.org/pdf/1304.1195#page=11). Its exponent comes from splitting the path at its maximum. For Cauchy increments with characteristic function exp(−|t|), the sum has characteristic function exp(−n|t|), hence spatial scale n. For Gaussian increments the scale is √n. The persistence probability is identical.

An actual black-white walk has lattice ties. Its probability of two strictly positive partial sums is 1/4, compared with 3/8 in the continuous formula. The [main note](README.md#4-how-a-fair-system-can-spend-almost-all-its-time-unequal) uses the lattice return formula. See also the project's [two walks study](../brownian/README.md).

## Two ways to get a critical probability of half

On a rooted binary tree open every edge independently with probability p. Write θ for the probability of an infinite open path starting at the root. The two branches give θ=1−(1−pθ)². The relevant solution is obtained by starting at 1 for depth zero and iterating the equation to larger finite depths. It is zero up to p=1/2 and (2p−1)/p² above. With b children the derivative at zero is bp and the threshold moves to 1/b. [Percolation on branching trees](https://www2.math.upenn.edu/~pemantle/papers/Preprints/quenched.pdf)

For independent bond percolation on the infinite square lattice the critical probability is also half. Open edges and closed dual edges exchange roles at half. Proving this is the actual infinite-lattice threshold takes additional estimates. The square grid has four neighbours per site. The binary-tree calculation does not apply. [Bollobás and Riordan on the Harris–Kesten theorem](https://arxiv.org/abs/math/0410359)

## Two physical halves

The harmonic oscillator has levels (n+1/2)ℏω. In the usual units the energy operator is the symmetric average of aa† and a†a. Their difference is one unit, so averaging puts the offset at half a unit. [UCSD, oscillator solution](https://quantummechanics.ucsd.edu/ph130a/130_notes/node17.html)

A spin-1/2 state acquires a minus sign under a full 2π turn and returns under 4π. The sign alone is a global phase for an isolated state. It can matter as a relative phase in a comparison. Here half belongs to the representation of rotations. It describes neither a coin frequency nor half a particle. [Princeton, rotations and spin](https://bernevig.lab.princeton.edu/teaching/phy505-week06.pdf#page=3)

The same numeral survives in both descriptions. Changing the oscillator frequency changes its energy scale while leaving the offset in units of level spacing fixed. Changing the spin representation changes the effect of a full turn. Those different responses tell us what the half is measuring.
