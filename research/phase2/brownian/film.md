# Which way is the film running?

[Overview](README.md) · [Proof in Lean](Area.lean) · [Finite checks](film.txt)

Record two successive frames of the same narrow strip. Try updating
from the second frame to the first by the **same** Rule 30, allowing
any exterior bits. If this is impossible we have a certificate of time
direction. When both directions pass, we say *undecided*. This is a
local test. We do not try to reconstruct a single exterior history
compatible with all frames.

## Three adjacent sites

**COMPUTED, Lean checked.** On any row, if the westernmost site changes, the clip
cannot run backwards. For example, on sites −1,0,1 of the single seed
the first two frames are 010 and 111. Applying the rule to 111 produces
a white middle, whereas 010 needs a black one. For a clip with a change
at the western site, 000 to 100 is another illustration. The middle
would have to become black on reversal.

Write $abc$ and $uvw$ for the two frames. A forward fit requires
$v=a\oplus(b\lor c)$ and $w=b\oplus(c\lor z)$ for some exterior bit $z$.
We can always fit the western output by choosing its western input.
A reverse fit similarly needs $b=u\oplus(v\lor w)$ and
$c=v\oplus(w\lor q)$ for some $q$.

If $bc=01$ then $w=1$, so the reverse equation for $c$ forces $v=0$.
By symmetry $bc=01$ exactly when $vw=01$. But

$$
a=b\oplus v\oplus\mathbf1_{\{bc=01\}},\qquad
u=b\oplus v\oplus\mathbf1_{\{vw=01\}}.
$$

Hence $a=u$. For the single seed the kit proves
[no fixed column becomes constant](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30Prize.lean#L75-L101).
There is a change after every cutoff. **Every fixed three-site camera
therefore distinguishes time direction arbitrarily late.** This includes
a camera whose western site is the centre. The new step here is the
finite implication, with the recurrence supplied by the kit. The
conclusion requires neither limiting frequencies nor aperiodicity.

**COMPUTED.** Of 32 equally likely five-cell inputs on a fully fair row,
20 defeat reversal. The probability is 5/8. Counting distinct transitions
as equally likely would be incorrect.

**MEASURED.** On the seed, using sites −1,0,1,
7,863,079 of 12,583,167 transitions defeat it. The longest consecutive
stretch of undecided transitions in that record has length 21.

**PROOF-SKETCH.** Under the fully fair law, for $k\ge1$ the probability
of $k$ consecutive undecided tests lies between $(3/8)2^{-k}$ and
$2^{-k}$. Indeed, the western bit must stay constant. Given the first
three sites this has probability $2^{-k}$ by fresh western inputs. In
addition, starting from 010 or 011 with the western bit held at 0, the
middle stays black and the right bit cannot be black twice in succession.
All these transitions fit both ways. Starting at 101 with the western
bit held at 1, the triple stays 101. These three cases give the lower
bound. In particular the exponential decay rate is exact.

## Two adjacent sites

**PROOF-SKETCH.** Two sites do not guarantee detection at a western
change. Both $00\to10$ and $10\to00$ fit. With $x,y$ the western and
eastern bits, a reverse fit fails precisely when

$$
y_{t+1}=1,\qquad x_{t+1}=y_t.
$$

If $y_{t+1}=0$ the free exterior bit can force either value of $y_t$.
If $y_{t+1}=1$ it must be the complement of $x_{t+1}$. In the genuine
forward film a black $y_{t+1}$ also forces $y_{t+2}=1-x_{t+1}$. Thus
the witness dates coincide exactly with **011 and 110** in the eastern
time trace, beginning at $t$. The two-site test needs only two frames.
The third date is a way of analysing the frequency. The three-letter
words by themselves do not indicate which way a one-site film runs.

For $k$ adjacent tests, $k+2$ eastern bits must avoid 011 and 110
to stay undecided. Either they are all black or there are no consecutive
black bits. The latter words of length $m$ number $F_{m+2}$ by splitting
on a last 0 or a last 01, with $F_0=0,F_1=1$. Under the fully fair law

$$
\Pr(\text{undecided for }k\text{ transitions})
=\frac{F_{k+4}+1}{2^{k+2}} .
$$

For an infinite stationary sequence the mean number of transitions
up to and including the first decisive one is
$\sum_{k\ge0}(F_{k+4}+1)/2^{k+2}=9/2$.
Here the generating function for the Fibonacci terms is (3+2z)/(1−z−z²)
at z = 1/2. This is longer than the reciprocal of the hit probability because
these tests cluster. For four tests the exact survival is 22/64.
For 32 it is about 0.000869. One sensor on fair input gives no direction
information at any length since every word and its reverse have equal
probability.

On the single seed a fixed pair has arbitrarily late such witnesses
exactly when its eastern column has arbitrarily late consecutive black
bits, using the no-constant result. The argument does not prove this
for a specified pair. The kit's
[TemporalPairs](https://github.com/WolframInstitute/Rule30PrizeKit/blob/95a302d/lean/Ruliology/CellularAutomata/Rule30TemporalPairs.lean)
already supplies cofinal 011 and 110 in some column of every five.
This distinction is why the three-site result is useful. No minimality
claim about tests with access to longer exterior histories is intended.
