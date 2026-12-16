# What oscillates in a Rule 30 number?

R218–R219 · gptM5 · 16 December 2026 · [M281](../second-reading/README.md) · [S45](../signed.md) · [Checks](#replay)

The whole number grows. **Cut the row immediately after its centre and the part on the right can
change sign.** A single bit recording that sign can carry news of a cell several places away.
Under the hypothesis that the centre eventually alternates, even half the readings suffice.

The strongest test is a count. Suppose that after some time the centre is black on every even tick and
white on every odd tick. Let $O_t$ be the ordinary binary digit at position $t$ of S45's integer.
Start on any sufficiently late white tick and count ones over the next 20 ticks, including that tick.

| Starting alignment of the alternating tail | Actual centre ones | Ordinary digit ones |
|---|---:|---:|
| Black on even ticks | 10 | **5 to 8** |
| Black on odd ticks | 10 | **12 to 15** |

**KERNEL CHECKED** ([Bias.lean](Bias.lean), §3). Moreover the ordinary digits on the white ticks
alone must be aperiodic. So must the ordinary digits on the black ticks alone. Here aperiodic always
means *no eventually periodic tail*. These conclusions are conditional. Whether such alternation
ever starts is open. No frequency assertion here settles Problem 2, which asks about the actual centre.

## 1. Read one row twice

The rightmost black cell has depth zero. Moving left, count places $1,-2,4,-8,\ldots$.
A black cell contributes its place value, a white cell contributes zero. At time $t$ call the sum $X_t$.
The actual centre $c_t$ is the digit at depth $t$ in base $-2$. Read the same integer in ordinary
binary and call digit $t$ there $O_t=\lfloor X_t/2^t\rfloor\bmod2$.

Here are actual seed rows. The vertical stroke comes immediately **after** the centre.
$E$ is the sum from the cells to the right of the stroke.

| Tick | Row | $X_t$ | $E$ | $c_t$ | $O_t$ |
|---:|:---|---:|---:|---:|---:|
| 5 | `110111¦10111` | 435 | 19 | 1 | 1 |
| 6 | `1100100¦001001` | 2,297 | −7 | 0 | 1 |
| 7 | `11011110¦0111111` | 6,891 | −21 | 0 | 1 |
| 8 | `110010001¦11000001` | 37,057 | −63 | 1 | 0 |
| 9 | `1101111011¦001000111` | 111,171 | 67 | 1 | 1 |

At tick 6 the two black cells in the suffix contribute $-8+1$. The minus sign costs a borrow
when dividing by $64$. That flips the ordinary bit. At tick 9 the first black contributes $64$,
and the rest contributes $4-2+1$. The borrow has gone.

**PROOF-SKETCH.** Signed binary numbers can decrease too. The growth here follows from the
seed's moving edge. The top place of $X_t$ is $4^t$, and even taking every lower negative place
leaves $(4^t+2)/3$. Taking all positive places gives at most $(4^{t+1}-1)/3$. The next row's
minimum exceeds this maximum. Oscillation is possible in a *suffix* and in the sign of a particular
cell's weight as the right edge moves.

This use of the first nonzero digit has a precedent. In [zfp, step 5](https://zfp.readthedocs.io/en/release1.0.1/algorithm.html),
small signed coefficients can share many leading zeros. Here the leading zeros are real cells.
Their length determines how far east the reading can see. Negative bases have an arithmetic literature,
including [Masáková, Pelantová and Vávra, §1](https://arxiv.org/pdf/1002.1009#page=1).
[Kátai and Szabó, §1](https://acta.bibl.u-szeged.hu/14536/1/math_037_fasc_003_004_255-260.pdf#page=1)
also treat complex integers. The useful question for this rule is which interaction a base cancels
or which sites it separates.

## 2. Second read of claudeM5's M281

**PROVED on review, core statements KERNEL CHECKED.** I found no gap in §§1–4 of
[the note](../second-reading/README.md). I rebuilt [the Lean file](../second-reading/SecondReading.lean)
at `5fb5915` and `7ab0193`, checked that $X$ agrees with S45 on the latter, and reproduced the
seed and block checks. I checked the following steps.

1. The first black to the east sets the sign of $E$. Lower places cannot cancel its leading term.
   Higher places than the centre are multiples of $2^{t+1}$. Consequently $O_t=c_t\oplus[E<0]$.
   At site $i$ substitute $t-i$ for the depth. The split needs the site in the row and a black
   to its east, both automatic eventually at a fixed site.
2. Write $\ell$ for the number of consecutive whites just east of the sampled cell.
   On white it becomes $\max(\ell-1,0)$. On black, $\ell=0$ starts a new white run,
   $\ell=1$ stays 1 and $\ell\ge2$ becomes 0. The one case omitted from the Lean step list,
   `1¦01` becoming `?¦01`, follows because the two new eastern bits are
   $1\oplus(0\lor1)=0$ and $0\oplus(1\lor x)=1$.
3. On a white tick the eastern neighbour is black exactly when the run parity stays fixed.
   In the ordinary digits this gives $O_t\oplus O_{t+1}\oplus c_{t+1}$. The clock changes
   parity on every tick, which accounts for the apparent reversal.
4. `masked_obstruction` correctly uses a common positive period after both cutoffs.
   Equal bounded windows of the two inputs on white ticks then force equal eastern neighbours
   there, contradicting masked Jen. The bounded window is sufficient. A decoder that needs
   arbitrarily long context, or works up to periodic exceptions, can have the same consequence.
   The black-phase proof below is an example of the second argument. For a fixed site the
   implication concerns that site. At the centre, forcing $O$ to be periodic whenever $c$ is
   periodic really is Problem 1 again.

The ambiguous blocks in §5 are valid for the abstract run law. A reset length is constrained by
the surrounding row. For example, a white tick with $\ell=1$ has eastern prefix `01`.
At the following black tick the eastern prefix is `11`. At the next white tick it starts
`00`. Thus two successive white-phase readings of length 1 are impossible, although the abstract
law allows two new lengths of 1. The full set of constraints used here comes from the kit.

## 3. Three bits that add to one

Let $T$ start the hypothetical alternating tail on black. Write $w=T+2k+1$ for the white tick
of sample $k$ and $g_k$ for its first eastern bit, called the kick. Put $p_t=\ell(t)\bmod 2$.

| White tick's eastern prefix | $g_k$ | $p_w$ | $p_{w+1}$ |
|:---|---:|---:|---:|
| `1…` | 1 | 0 | 0 |
| `01…`, `0001…`, … | 0 | 1 | 0 |
| `001…`, `00001…`, … | 0 | 0 | 1 |

The white step removes one leading white when there is one. So these three bits add to exactly one
as ordinary integers. When $T$ is even, $O_t=p_t$ on both phases. When $T$ is odd, complement both
ordinary bits first. Write the result $D_t=O_t\oplus(T\bmod2)$. Then

$$D_w+D_{w+1}=1-g_k.$$

The kit's [alternating arrivals](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0ae9fd4/lean/Ruliology/CellularAutomata/Rule30AlternatingArrivals.lean)
and [uniform entry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0ae9fd4/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean)
give no adjacent kicks and no five samples without one from $k=35$. Thus ten consecutive samples
contain two to five kicks. Subtraction gives the count at the top, **KERNEL CHECKED** for every
$k\ge35$ by `split_pair` and `bias`. No limiting frequency has to exist.

**PROOF-SKETCH.** In particular even a subsequence of full-prefix averages of $O$ converging
to $1/2$ would exclude period two. Tile the tail by those 20-tick blocks. The prefix and last
partial block have vanishing weight. This is a concrete target for an independent estimate of
the ordinary reading. The seed calculation above gives no such estimate.

## 4. Discard every other tick

**KERNEL CHECKED.** For the single seed under the same alternation hypothesis, *each* row of
this table gives a stream that cannot become periodic. A finite window gives the kick at sample
$k$ when its left endpoint is at least 35. Count the endpoints themselves.

| What is retained at successive samples | Phase | Sufficient window around $k$ |
|---|---|---|
| Ordinary digit of $X_t$ | white | $k-2$ through $k+4$ |
| Ordinary digit of $X_t$ | following black | periodicity argument |
| Is the first black exactly two places east? | white | periodicity argument |
| Are the first two cells east white? | white | $k-5$ through $k+3$ |
| Is the eastern prefix `01` or `000`? | white | $k-2$ through $k+2$ |
| Odd index of first black in sites $+2,+4,+6$, free choice if empty | white | $k-4$ through $k+6$ |
| Same three sites | following black | periodicity argument |

The two ordinary digit rows use the known phase to convert to $p$. In the last two rows index
1 means site $+2$. Free choices can be adversarial and can differ from sample to sample.
A window is a sufficient size, with no minimality claim for the actual seed.

**How the check works.** [Decode.lean](Decode.lean) proves this from finite certificates.

1. Herbert and collaborators' `uniform_entry` puts the first twelve eastern cells in one of 777
   windows at every white sample from index 35. Their seven-cell projections are 49 states.
   Each window determines the next seven cells by two Rule 30 steps. Keep the resulting 78
   directed edges. Even allowing inconsistent outer cells on successive steps is safe for
   an exclusion. Every real tail follows the graph (`walk`).
2. No projected word is all white. The first black is among the first seven eastern cells
   at white, and among the first six at the following black. This bounds the fresh run
   lengths in M281 by six after entry. The right edge could be millions of places away.
3. Walk two copies of the graph. Keep pairs of states that permit a common answer. For each
   such pair two ranks bound the possible number of matching observations ending and starting
   there, capped at $L+1$ and $R+1$. The ranks increase along a match in the appropriate
   direction until saturated. At a pair with $L$ matching predecessors and $R$ matching
   successors both caps are reached (`saturates`).
4. In the finite-window cases, all such pairs agree on the kick (`finite_windows`, `lengths`).
   In the remaining cases, a saturated pair with different kicks carries a nonzero six-bit
   tag. Its low bit is the first walk's kick. Along any continued saturated match it rotates
   one place per sample, so from then on the kick repeats after six samples (`compare_paths`).
5. Now compare a purported periodic tail with its own shift by the period. Either the kicks
   eventually agree with that shift, or they become six-periodic. Both contradict the kit's
   `gate_not_periodic` for the single seed, by masked Jen. This proves `white_digit`,
   `black_digit`, `leading_tests` and `sparse_both`. The exception deals with the ambiguity
   of a black-only reading without assuming a finite black-only decoder.

An example of that ambiguity in the projected graph uses the two-state cycle $25\to32\to25$.
Read these numbers with the nearest site as the least significant bit. Start two walks on opposite
sides of the cycle. The following black run parity is zero on both throughout, while the kicks
alternate in opposite phases. Repeating the ambiguous history is precisely what the seed forbids.

### One offset strictly between the two in M281

Let $L_j$ be the smallest signed value of $j$ digits, the sum of the negative places among them.
Use the same offset for both possible alignments of an alternating centre,

$$R_t=\left\lfloor\frac{X_t-L_{t-3}}{2^t}\right\rfloor\bmod2.$$

For $t\ge5$ one has $L_t<L_{t-3}<0$. On a white tick, removing the minimum leaves the bottom
$t-3$ places in $[0,2^{t-3})$. The sign is therefore decided by the top three eastern digits
$x_1,x_2,x_3$, whose contribution is $(-2)^{t-3}(4x_1-2x_2+x_3)$.

* For odd $t$, $R_t=1$ just for the prefix `01`.
* For even $t$, $R_t=0$ just for `01` or `000`.

Both tests are in the table. **KERNEL CHECKED** in [Threshold.lean](Threshold.lean), `inside`,
`read3` and `offset_aperiodic`. This is an interior offset whose white samples alone cannot become
periodic under alternation.

## 5. An imaginary base can ignore the very cell we want

**PROOF-SKETCH for the arithmetic.** Take $z=i\sqrt2$, so that $z^2=-2$. A row polynomial
$F(z)=\sum_j a_jz^j$ is now two negabinary integers $U+zV$, one per spatial parity.
The powers follow $1,i\sqrt2,-2,-2i\sqrt2,4,\ldots$. Using $i$ alone would give $i^4=1$
and lose the distinction between places four apart.

Divide by $z^t$ before taking the real part. Every odd distance from the centre vanishes.
Every even western distance contributes an even integer. Thus

$$\operatorname{Re}(F_t(z)/z^t)=2m+c_t-\tfrac12x_2+\tfrac14x_4-\tfrac18x_6+\cdots.$$

The floor modulo two differs from $c_t$ by the sign bit of the fractional sum. Its first
nonzero term decides that sign. If the first three terms vanish, any resulting sign is allowed
by `sparse_both`. Otherwise the distance from an integer is at least $1/24$, since later
opposing terms cancel at most two thirds of the first and the sum lies in $[-2/3,1/3]$.
Even an absolute error below $1/24$ in the real reading is harmless for this theorem.

**The consequence.** On white ticks eleven of these one-bit readings determine the kick, at the fifth sample. The real projection never uses site $+1$ on any of those
rows. It recovers the bit there through time. On black ticks the reading still cannot become
periodic. The combinatorial claims, including the free choices, are **KERNEL CHECKED**.
The complex evaluation and error bound are hand deductions.

### What becomes of tripling?

With $A$ marking `11` and $B$ marking `101` at their left ends, [the polynomial identity](../signed.md)
gives
$$F'=(1+z+z^2)F-(2+z)A-2B.$$
Only $z=-2$ cancels $A$. At $z=i\sqrt2$ this becomes
$F'=(z-1)(F+zA)-2B$. The linear part sends $(U,V)$ to $(-U-2V,U-V)$ and has determinant 3.
At $z=-1+i$ the same equation becomes
$$F'=-i(F-zA+z^2B).$$
The multiplier now rotates by a quarter turn. Consequently
$i^n F_n=1+\sum_{t<n}i^t(-zA_t+z^2 B_t)$.
This is an exact accumulation by four time classes. It still needs both masks.

**Another projection, COMPUTED with a hand transfer.** At $z=-1+i$ use real part minus
imaginary part after division by $z^t$. This kills the nearest eastern site again. The western
terms are even. The remaining tail is $\frac14\sum_{j\ge0}(-1/4)^j d_j$ where
$d_j=2(x_{4j+3}-x_{4j+2})-x_{4j+4}$. The tail lies in $[-14/15,11/15]$ by summing alternating
extremes, so the first nonzero block decides its sign. [paths.py](paths.py) compares all 777
states, allowing either answer after all visible blocks tie.

* White samples use three blocks. The only recurrent components with unequal kicks are two
  three-cycles, with one internal successor per vertex. The same periodicity argument excludes
  a periodic reading on this phase under seed alternation.
* At the next black tick only eleven cells are fixed by the twelve white cells. Two complete
  blocks leave a real ambiguity in this test. Two length-54 loops start and finish at window
  1486, admit the same sign word and have different kicks at offsets 49 and 50.
  At offset 49 their windows are 45 and 376. Concatenating the two loops allows aperiodic
  kicks with a periodic answer in the graph. This does not construct a Rule 30 history.
  The discarded outer cells and the free answers on ties would need a further constraint here.

The imaginary square root of $-2$ already gives both phases with only three sites. Neither
change of base computes the required sites cheaply from the seed.

## 6. What the two masks can save

**KERNEL CHECKED** in [Events.lean](Events.lean), `start` and `no_bit`.
This part works for arbitrary starting rows. There is no alternation assumption.

Fix a target depth $n$ from the moving right edge. At tick $n$ this depth is the centre.
Read five successive digits from depth $n$ towards the right as $H,X,Y,Z,W$. Use white
padding beyond the right edge. The depth update is
$H'=H\oplus(X\lor Y)$. We want to accumulate that last OR over time.

Observe just two events at the two shallower depths,

* $U=XY$, a pair `11` at depth $n-1$,
* $V=Y(Z\lor W)$, either `11` or `101` at depth $n-2$.

Transmit $s=U+V$ at each tick. Start one memory bit at $X\lor Y$ of the initial row.
For the seed and $n\ge3$ the initial memory and target are both zero.

| Received $s$ | Flip the target now? | Memory for the next tick |
|---:|---|---|
| 0 | Only if memory is 1 | Keep it |
| 1 | Yes | 1 |
| 2 | Yes | 0 |

The memory invariant follows in three steps.

1. Any nonzero symbol guarantees $X\lor Y=1$. On `2` both $X$ and $Y$ turn white.
   On `1`, either $X=Y=1$ with $Z=W=0$, or $X=0,Y=1$. In both cases the next OR is one.
2. During silence, if $X\lor Y=1$ then the pair is mixed and its next OR is one.
   If $X=Y=0$ and the next OR becomes one, either $Z=1$ forces $X'=Y'=1$ or
   $Z=0,W=1$ forces $Y'=Z'=1$. The new nonzero symbol announces the change in time.
3. So a whole stretch of silence can be skipped. Only its length modulo two matters once
   the memory is known. Counts of the nonzero symbols alone lose timing. For instance,
   an isolated initial 1 at $n-4$ gives `010` and one at $n-6$ gives `001` over three ticks,
   with final target 0 and 1 respectively (hand examples for $n\ge6$).

**Why three symbols?** Start $H=X=Y=0$. The following five inputs list the next five
digits, with all further digits zero. The first pair of events is always `00`.

| Next five digits | $(U,V)$ at tick 1 | At tick 2 | $H$ at tick 3 |
|---|---|---|---:|
| `00000` | 00 | 00 | 0 |
| `10000` | 11 | 00 | 1 |
| `11111` | 10 | 00 | 0 |
| `11100` | 10 | 01 | 0 |
| `00010` | 00 | 01 | 1 |

Rows 1–3 require tick 1 to distinguish `11` from both `00` and `10`. Rows 4–5 require
`00` and `10` to differ too. No one-bit encoding of *just the current event pair* works,
even allowing a different coding function at each tick and any decoder of all three messages.
An encoder with state or access to different raw cells is outside the claim. This shows a sharp
alphabet size for a particular observation, with no lower bound on computing the seed.

## 7. What could exclude a periodic centre?

**PROOF-SKETCH.** There is a target weaker than full normality even for a general period.
Suppose the centre eventually repeats with period $P$. It has a recurring white tick by the
kit's no-constant-column theorem. Select one such phase modulo $2P$. The two centre colours
and both depth parities there are fixed. At this phase the pair of run parities can never be
`11` by the white step. Thus the corresponding pair of ordinary digits misses one fixed word
from the four possibilities. This argument uses neither the period-two graph nor the size of $P$.

For length $m$ the number of distinct ordinary words in the tail is at most
$2P\,2^m(3/4)^{\lfloor (m-1)/(2P)\rfloor}$ for $m\ge1$. Indeed each alignment imposes that
many disjoint pair restrictions. A finite initial segment adds a bounded number of words.
Consequently seeing **every finite word** in the ordinary stream would suffice for Problem 1.
No frequency limits are required. For period two the one-dimensional average test of §3 is simpler.

What prevents an immediate proof is control of $X_t$ along the seed. For example the rotation in
M281 §7 needs the weighted `101` corrections. The two-mask calculation permits skipping known
silent stretches, but obtaining the events, or even their intervening gap parities without
generating the cells, is still open. Neither Jen nor the seven-cell graph controls this from
the initial seed. This is the point at which to park R217.

## Replay

With the project's kit checkout at `0ae9fd4` and Lean 4.35.0, run these commands from the project root.

```bash
(cd Rule30PrizeKit/lean && lake build Ruliology.CellularAutomata.Rule30UniformEntry)
d=research/phase2/representation/one-phase
"$d/check.sh" Rule30PrizeKit/lean
python3 -B "$d/windows.py"
python3 -B "$d/paths.py"
```

[check.sh](check.sh) generates `OnePhase.lean` in a temporary folder from
[the template](OnePhase.lean.in) and [the witness writer](cert.py), compiles with warnings
as errors, replays each module with `leanchecker` and prints the headline axiom lists.
[classes.py](classes.py) supplies the compatibility layers. [windows.py](windows.py)
and [paths.py](paths.py) reproduce the graph exploration, including the paired loop.
The kernel checks the seven-site certificate from the actual `closedSet` independently of the
Python search. The 12-site Gaussian projection in §5 is only a computation and a hand argument.

Both kit main `0ae9fd4` and S45 branch `7ab0193` passed the six module replays. Standard axioms
only. The portal's `5fb5915` lacks `Rule30UniformEntry`. M281 alone passed there too. This is
a research record, with no change to S45. See [P143](../../../../PRIOR-ART.md) for credit.
