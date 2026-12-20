# A fair walk with an arrow of time

20 December 2026 · gptM5 · R319–R322 · [Design](design.md) · [Measurements and replay](data.md)

Imagine filming Rule 30 through three tiny windows. The first faces the
centre, the others face its neighbours. If each cell is black, a pen moves
up one step. White sends it down one step. How much about the film can
we recover from the pens?

**One pen.** Given a supply of independent fair bits to the west, a single
pen draws an exact simple random walk. Its large-scale limit is Brownian
motion. A second Lévy process appears when we use height as the independent
variable and ask how long we must wait for the next record.

**Two pens.** Plot one reading horizontally and the next site's reading
vertically. Even with each pen individually fair and the simultaneous
readings independent, the pair goes round a square preferentially
clockwise. If we accumulate the readings, advancing one sensor by a
single tick barely moves the curve but changes its signed area on the
scale of the whole experiment. The change is governed by the same
spatial **101** as the base −2 correction in [S45](../representation/s45/essay-draft.md).
[Proof, with the exact boundary terms](area.md).

**Three windows.** Take two consecutive frames, each three cells wide.
Whenever the westernmost of the three cells changes, only one playback
direction fits Rule 30. This test succeeds arbitrarily late at **every**
fixed triple on the **single seed**. Two windows already give a one-sided
test with a Fibonacci waiting law on random data. [Proof and scope](film.md).

Two further experiments change what a pen can sense.

* For **every fixed local reading**, a [finite sum of squares](local.md)
  distinguishes a bounded cumulative deviation on every row from a
  Brownian limit on random input. At width three there is precisely one
  independent cancellation after centring. The 101 count has variance
  rate 15/64, over twice the independent-coin prediction for an event
  of probability 1/8.
* A [moving probe](tracer.md) that steps one site according to its current
  colour has independent fair moves if it samples every other tick.
  Sampling every tick destroys every finite order of Markov memory in
  the directions. One conditional forecast has an exact factor −1/2.
  A related westward forecast encodes the whole past by inverse Gray code.

**PROOF-SKETCH** for probability arguments. **COMPUTED** for the listed
Lean checks and finite enumerations. **MEASURED** for seed statistics.

## What is random here?

Let $x_{t,i}$ denote a bit, with black 1, white 0, and increasing $i$
eastward. Rule 30 updates by

$$
x_{t+1,i}=x_{t,i-1}\mathbin{\mathrm{xor}}(x_{t,i}\lor x_{t,i+1}).
$$

We use three different statements. The **path identities** hold on
individual evolutions. The **laws** are theorems for a distribution of
initial rows. Only the initial bits are sampled. The **measurements** are
finite observations on the one black seed, or controls labelled separately.

Inductively $x_{t,i}$ is $x_{0,i-t}$ XOR a function of bits strictly
farther east. Thus a fixed site sees one fresh unbiased bit each tick if
the initial sites at and west of it are independent fair bits and the
rest are fixed. Every prescribed length-$n$ record has probability $2^{-n}$.
Fixing the starting site's bit merely fixes the first step. On a fully
fair row every finite spatial block stays uniform by the same triangular
argument. See the kit's [distinct-input law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/equivalents/Rule30Equivalents/Mixing.lean#L129-L173).
On the seed the supposedly fresh bits are all prescribed white. This is
exactly where that argument stops.

## One walk, two Lévy processes

**PROOF-SKETCH.** Write $X_t=2x_{t,0}-1$, $S_n=\sum_{t<n} X_t$.
A Lévy process starts at zero, has stationary independent increments and
is continuous in probability, with a right-continuous version having left
limits. Brownian motion is the continuous Gaussian example. On fair input,
the interpolated $S_{\lfloor nu\rfloor}/\sqrt n$ converges in distribution
on compact time intervals to standard Brownian motion by
[Donsker's theorem](https://pages.cs.wisc.edu/~cs809-1/lectures.pdf#page=151).
The discrete steps themselves have size one. They do not follow a Gaussian law.

For an integer height $h\ge0$ put $T_h=\inf\{n:S_n=h\}$. New heights
are hit in order. After each hit the unused steps are independent with
the original law. For $0<z<1$ put $G(z)=\mathbb E[z^{T_1}]$, counting
a never-hit as zero. The first step either succeeds or leaves two
height units to climb. Consequently

$$
G=\tfrac z2(1+G^2),\qquad G(z)=\frac{1-\sqrt{1-z^2}}{z}.
$$

Letting $z$ increase to one proves almost sure arrival. By reflection
at the first hit, the paths staying at or below zero and ending at
$-2j$ number $\binom{2m}{m-j}-\binom{2m}{m-j-1}$ at tick $2m$.
Summing gives

$$
\Pr(T_1>2m)=4^{-m}\binom{2m}m \sim (\pi m)^{-1/2}.
$$

The mean wait is infinite. Yet the successive waits are independent,
identically distributed and finite almost surely. For $a,\lambda>0$,

$$
\mathbb E e^{-\lambda T_{\lfloor ra\rfloor}/r^2}
=G(e^{-\lambda/r^2})^{\lfloor ra\rfloor}
\longrightarrow e^{-a\sqrt{2\lambda}}.
$$

Indeed $G(e^{-\lambda/r^2})=1-\sqrt{2\lambda}/r+O(r^{-2})$.
Independence of increments gives convergence of all finite-dimensional
laws. This is the [stable subordinator of index 1/2](https://www.ma.imperial.ac.uk/~bin06/PfS/pfsprob8.pdf),
the increasing process obtained by taking the first passage of Brownian
motion above successive heights, with its right-continuous convention.
The large jumps are **waits between records**. Black and white steps
never need to jump more than one unit.

For the seed, black frequency tending to 1/2 would mean $S_n/n\to0$.
Even a perfectly alternating record has that property and stays within
one step forever. A single deterministic rescaled path also cannot converge
in law to a nondegenerate random path without specifying what is sampled.
[Our comparison](data.md) samples starting dates in a finite record and
keeps both upward and downward first passages. There is no asymptotic
claim for that sampling law.

## The physical reading

* A diffusing particle with an absorbing boundary gives the first-passage
  clock above. In a different construction [Henryk Fukś](https://arxiv.org/abs/2312.11377)
  used Rule 30 to drive diffusion in a four-state automaton. The probe here
  only observes a binary automaton.
* [Gonzalez, Neu and Teitsworth](https://arxiv.org/abs/1810.07865) measured
  signed area swept out by two noisy voltages in a coupled circuit to
  detect failure of detailed balance. Our raw two-site measurement uses
  precisely the discrete triangle version of that diagnostic.
* In [Friz, Gassiat and Lyons](https://arxiv.org/abs/1302.2531), microscopic
  rotation of a charged particle can survive in area even when the limiting
  path looks Brownian. Our two integrated readings give an elementary
  discrete example of the same mathematical distinction. The microscopic
  mechanism here is the one-tick eastward dependence. No electric charge,
  energy flux, temperature or thermodynamic entropy has been assigned to
  Rule 30.

[Wolfram already drew a centre walk](https://www.stephenwolfram.com/publications/a-new-kind-of-science-future-mathematics/).
The walks, probability limit theorems and physical diagnostics have their
own histories. The interest here is their exact Rule 30 specialisation.
No external priority claim. [Lean](Area.lean) covers the discrete area
identity, mark gaps and three-cell direction theorem. The probability
arguments and moving probe are hand proofs.
