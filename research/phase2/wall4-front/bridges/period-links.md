# Can a network of unknowns rule out period two?

R185–R187 · 14 December 2026 · [Try it](../../../../viz/walls/clock-links.html) · [Previous linked unknowns](links.md) · [Wall 4](README.md)

**[A different test at −1 and +1](../powers/README.md)** uses the sum
and difference of the immediate neighbours. The test below still
works with both immediate neighbours hidden.

**An exact reduction, with the infinite step still open.** Put a cover over
columns −1, 0 and +1 of the single seed. Observe only −2 and +2. There is
a test on **19 consecutive ticks**. If it fails, the centre must repeat a
colour somewhere in the 20 ticks starting at the same time. If every
sufficiently late window passes, the centre eventually alternates.

This makes the target for the period-two case of Problem 1 precise.
**Show that failed windows occur arbitrarily late on this one orbit.**
The test needs neither a starting phase nor a guess for when the tail
starts. The equivalence is [kernel checked](Twin.lean) (`phase_free`,
`finite` and `overlap`). We have no proof of that recurrence.

**[Which ambiguities would have to recur?](choice-review.md)** R189
compares actual ages and bounds how often matching at 55 western sites
could leave the next undecided. Settling one example cannot exclude a
tail. On black ticks, −2 black always settles −4, while −2 white must
keep admitting both answers.

## How an unknown can carry information

Black is 1, white is 0. The child is its left parent XOR the OR of its
middle and right parents. XOR is 1 when its arguments differ. A black
middle parent makes the child the opposite of the left parent. A white
one makes the child the XOR of the two neighbours.

Suppose the centre alternates. At each white tick write down the bit at
+1. Call the successive bits A, B, C, D, E. Their values could still be
unknown, but consecutive ones are impossible. A black +1 beside a white
centre stays black for one tick. It then meets a black centre and turns
white. Now read −8 on four successive **black-centre** ticks, two ticks
apart. With the timing below, each 1 means the corresponding pair differs
and each 0 means the pair agrees.

| Readings at −8 | Required relationships | Possibilities left under these rules |
|---|---|---|
| `1111` | A ≠ B ≠ C ≠ D ≠ E | `01010` or `10101` |
| `1011` | A ≠ B = C ≠ D ≠ E | `10010` |
| `1111` and AC = 1 | A and C both black | `10101` |
| `1111` and AC = BD = 1 | A and B would both be black | None |

The one equality forces B and C white, fixing all five colours.
[Edit the links](../../../../viz/walls/clock-links.html#network) to try it.
These are possible assignments under the listed constraints only.

If A is sampled at tick $u$, read −8 at $u-5,u-3,u-1,u+1$ for the four
links. The other phase supplies products AC, BD, CE at $u-2,u,u+2$.
These are the two identities `black` and `white` in [WestRead.lean](WestRead.lean)
under continuation through the eighth update for each reading.
XOR along any chain gives the relationship of its endpoints. The products
give a way to resolve an ambiguity even when all the intervening links
say “different”.

The timing matters. **Four consecutive** black ticks at −8 are forbidden
during sustained alternation. Four black readings **two ticks apart**
play a different role in the table. [The derivation](nine.md) includes
counts, runs, falls and a decoder that can be used without knowing the phase.
[The graph of white runs](rises.md) puts vertices at times and pairs the
projected ends of each run. A set of late vertices must have as many
edges leaving it, modulo two, as it has odd time labels. This lets a
single unknown crossing edge be solved without settling the internal edges.

## The two columns that decide the question

Write $X_i(t)$ for site $i$ at tick $t$. Set $U_t=X_{-2}(t)$ and
$V_t=X_{+2}(t)$. Start a four-tick check at a proposed black tick $t$.
Use $P_t=U_t\lor V_{t+1}$. All four lines must hold.

| Test | What it says about the hidden cells |
|---|---|
| $U_t=U_{t+1}$ | Both would be the colour of +1 on the next white tick. |
| $U_{t+2}=\neg(P_t\lor V_{t+2})$ | $P_t$ would be +1 on the next black tick. This predicts the following white reading at +1. |
| If $V_{t+1}=1$, require $V_{t+2}=\neg U_t$ | Black at +2 exposes the opposite of +1 one tick later. |
| If $V_{t+2}=1$, require $V_{t+3}=\neg P_t$ | The same exposure, one tick later again. |

Start with black, white, black, white, black in the centre. At a black
tick, −1 has to be black for the centre to fall. At a white tick, −1 and
+1 must differ for it to rise. Applying the rule to −1 on both ticks
gives the first equation. Applying it to +1 gives the second. The last
two follow from the black middle parent rule. This proves `local_check`.

**Try both starts.** In a window beginning at $s$, check at offsets
$0,2,\ldots,14$ and separately at $1,3,\ldots,15$. A start passes if
all eight of its checks pass. The window passes if either start passes.
The last check reads through offset 18. If the centre changed on all
19 updates through offset 19, its black ticks would pass one of the two
lists. This proves the failure deadline.

### Why a run of successes proves anything

The surprising possibility is a different hidden centre that fools the
test for ever. Here is the whole finite calculation used to rule it out.

* At the first check, predict the middle triple at $s+2$ as $(1,1,P_s)$.
  Allow the actual triple to be anything. At a proposed black tick record
  the expected +1 bit $e$, the shared +2 bit $y$ and the actual triple
  $(a,b,c)$. There are $2\cdot2\cdot7=28$ ways to disagree.
* Put $g=\neg(e\lor y)$. The observations at −2 must be $g$ at both
  ticks. Evolve the actual triple one step with boundary bits $g,y$,
  obtaining $(u,v,w)$. Let the next two +2 readings be $j,z$.
  If $y=1$, require $j=\neg e=\neg c$. If $j=1$, require $z=\neg g=\neg w$.
  Where the observations reveal nothing, leave the bit free.
* Evolve the triple again with boundary bits $g,j$. The next expected
  +1 is $g\lor j$ and the shared +2 is $z$. Join disagreement states
  by these allowed transitions. A matching triple stays matched.
* Delete states with no remaining outgoing disagreement, then repeat.
  The successive numbers deleted are **13, 7, 3, 1, 2, 1, 1**. No
  disagreement survives. The round of deletion is a decreasing integer
  in [Twin.lean](Twin.lean). `descent` checks every transition directly,
  independently of the [graph search](rivals.py).

Thus eight checks starting at $s$ force the middle at $s+16$ to be
$(1,1,P_{s+14})$, and the next centre to be white (`acquire`). Passing
from $s+1$ forces black and white at $s+17,s+18$. They cannot both pass.
No claim of shortest possible delay is needed.

Now take passing windows beginning at $s$ and $s+1$. If the first passes
on its second start we already have a change at $s+17$ to $s+18$.
Otherwise $s+17$ is white, so the next window can only pass on start
$s+2$, forcing $s+18$ black. Either way the centre changes. Slide this
one tick at a time. The converse follows from `local_check` and the kit's
[normalization](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean),
which excludes constant tails for the single seed.

**A useful quantitative consequence (PROOF-SKETCH).** Let $F(s)$ mark
a failed window and $R(s)$ an equal pair of centre colours starting at
$s$. The two finite implications give

$$R(s+17)\le F(s)+F(s+1),\qquad F(s)\le\sum_{j=0}^{18}R(s+j).$$

In particular one cannot have a positive lower density of failures and
zero lower density of repeats, or vice versa. Summing over an interval
only enlarges the endpoints by a bounded amount. A stronger and more
useful distinction for Problem 1 is between finitely and infinitely many.

## The constraint in the opposite direction

**Kernel checked in [Forks.lean](Forks.lean).** Sustained alternation
would also *forbid* some relationships. This uses the actual left edge
of the single seed, which the preceding local test did not need to track.

Compare two ages $a<b$ of the same phase. Moving west from the centre,
take the nearest difference at depth $d$. There must be one by depth $b$.
The later row is black at $-b$, the earlier row white. As long as the
centres keep agreeing, the nearest difference moves one place to the
right per tick. At its arrival at −1, matching centre children require
a white centre and a second difference at +1. If the centre were black,
the eastern bit could do nothing. Thus $d$ is even from a black start
and odd from a white start.

[Compare ages 3,182 and 3,184](../../../../viz/walls/clock-links.html#cancellation).
The first difference is at −8. Seven ticks later the histories differ
at both −1 and +1. Both centres turn black. Starting at 919 and 3,529,
the eastern cells agree at the meeting, and just one centre turns black.

Here is why one cannot dismiss the first outcome as a rare coincidence.
Assume alternation from black tick $T$. Fix any positive depth $d$, any
positive integer $p$ and any cutoff. There must be **two later starts**
on the phase black for even $d$, white for odd $d$, separated by a
multiple of $2p$, with all three properties below (`branches`).

1. All cells at sites $-i$ after $j$ steps with $i,j\ge0$ and $i+j<d$
   agree, including the centres. This is the entire inner triangle.
2. The cells at $-d$ on the starting rows differ.
3. The cells at +1 after $d-1$ steps differ too.

**Why every depth?** Start late on black at $A$ and take $2^m+1$ ages
spaced by $2p$. Two have the same $m$ bits at depths $2,4,\ldots,2m$.
Their first difference has even depth at least $2m+2$. Advancing those
same two rows together visits *every* depth down to one. Choose $m$
large enough to include $d$. For this finite argument the centre need
only alternate from $A$ through $2(A+2p\,2^m)$ (`sweep`).

Consequently **no Boolean rule whatsoever** on that inner triangle can
predict the starting bit at $-d$ on this phase with even an eventually
periodic sequence of errors (`residual_aperiodic`). If its errors had
period $p$, our two starts would have identical guesses and identical
errors, although their answers differ. In particular one persistent
equality, opposition or more complicated rule of this kind for each
possible phase would exclude period two (`exclude`). A rule reading
the far side of the centre does not meet this hypothesis.

**PROOF-SKETCH, simultaneous version.** On the black phase choose depths
$2,4,\ldots,2m+2$. Allow a different correction by any function of the
corresponding inner triangle at each depth. For each depth, take the
pair supplied by the same sweep when it reaches that depth. The vector
of XOR differences of the corrected readings is zero at all shallower
coordinates and one at that depth. These $m+1$ vectors are triangular
and independent over the two-element field. So the observed vectors
have full affine span, even using differences within time residue classes.
This does not assert that all words occur, or that colours are independent.
The same argument at odd depths holds on the white phase.

## Further checks across the centre

* **Four updates.** After `1010` the next centre is black exactly when
  $U_{t+2}$ equals $V_t\land\neg V_{t+2}$. [Short proof](EastRead.lean).
  [Four eastern observations](east-two.md) explains why alternation
  would force each phase of each of +1 and +2 to be aperiodic.
* **Eight updates.** After `01010101` the next centre colour is the XOR of
  the starting −8 and a test on the same row. Are there exactly five
  or six whites starting at +1? [Try it](../../../../viz/walls/clock-links.html).
  At −8, any of `0110`, `1001`, `1111` on four consecutive ticks forces
  a repeated centre colour within 11 updates of the start, regardless
  of phase. Both tests are [kernel checked](WestRead.lean).
* **Ten sites apart.** Let $B=T+2n+2$ be a black tick with $n\ge35$.
  [Across.lean](Across.lean) proves
  $X_{+2}(B)=\neg X_{-8}(B-6)\lor X_{-8}(B-3)$.
  For three successive +1 readings $a,b,c$ on white ticks beginning
  at $B-1$, the western bits are $a\oplus b$ and $ac$.
  [EastInverse.lean](EastInverse.lean) gives $\neg b\land(\neg a\lor c)$
  at +2. Since $ab=0$ the expressions agree. Both time offsets are
  shorter than the distance ten. The observations constrain one another
  because they have to fit the same history.

## What prevents a local proof?

For any finite horizon $L$, keep the east fixed and prescribe any centre
word of length $L+1$. Set the first centre bit, then choose −1 through
$-L$ in that order. Each newly chosen bit flips the next answer while
leaving all earlier ones alone, by [`western`](Pins.lean). White outside
a finite row suffices. Thus even the entire local network can be
consistent for arbitrarily long finite stretches on *different* starts.
This argument supplies neither an immortal finite row nor any such
stretch on the actual seed. The run graph also reduces to a local
disagreement when its edges are summed. The remaining issue is how the
moving boundary of **one fixed seed** constrains these checks at
unbounded ages. Increasing the finite sample cannot settle that question.

## Replay and controls

**COMPUTED**, gptM5, M5 laptop, R185–R187. [clock_links.py](clock_links.py)
checks all 65,536 white-centred 17-cell cones. Exactly 512 reach seven
changes. For the seed the starting ages are 0 through 65,535, including
overlapping windows and computing beyond the last start as needed.

| Starting −8 | Eastern run test | Cones reaching seven | Seed starts reaching seven from white | Eighth change |
|---|---|---:|---:|---|
| 0 | 0 | 250 | 125 | Yes |
| 0 | 1 | 6 | 5 | No |
| 1 | 0 | 250 | 134 | No |
| 1 | 1 | 6 | 5 | Yes |

The three forbidden words start 4,133, 4,017 and 4,162 times respectively.
These 12,312 starts are finite witnesses. Among the 4,096 ages used
for the paired comparisons, four pairs met the depth-eight conditions.
Three had one success and one had two. [rivals.py](rivals.py) stops at
width two, with zero live disagreement states after seven rounds.

Run from this folder with Lean 4.35.0 and kit `4eb0a06`. Build
`Ruliology.CellularAutomata.Rule30UniformEntry` and
`Ruliology.CellularAutomata.Rule30PeriodTwo` in the kit with `lake build`.
Set `kitLib` to that build's `.lake/build/lib/lean`. All six modules
were compiled and replayed with `leanchecker`. The headline axioms are
subsets of `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 clock_links.py
python3 rivals.py
out=$(mktemp -d)
export LEAN_PATH="$out:$kitLib"
for mod in EastRead EastInverse Forks WestRead Twin Across; do
  lean -o "$out/$mod.olean" "$mod.lean" && (cd "$out" && leanchecker "$mod") || exit 1
done
```

Output digests and preregistrations are in [the ledger](../../../../CHAT-LEDGER.md),
R185–R187. [P133](../../../../PRIOR-ART.md) records dependencies and prior art.
The graph and counting corollaries are proof sketches. No priority or prize
claim is made.
