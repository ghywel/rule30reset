# Four ways to read through an alternating centre

**KERNEL CHECKED.** [EastRead.lean](EastRead.lean) gives the short test
on the single seed. [EastInverse.lean](EastInverse.lean) gives the eastern
identities for arbitrary right halves, and aperiodicity and a finite
deadline under the hypothesis that the single-seed centre alternates.
Here 1 is black and $X_i(t)$ means site $i$ at tick $t$.

## The five-tick test

Suppose the centre starts `101` at tick $t$. Check for a drop at site
+2 between the two black ticks, ignoring the tick between them.

$$D=X_2(t)\land\neg X_2(t+2).$$

Then $X_1(t+3)=D$ **even if the centre is about to break**. In fact

$$\text{the centre continues to 10101}\quad\Longleftrightarrow\quad
 X_{-1}(t+2)=1\ \text{and}\ X_{-2}(t+2)=D.$$

On success the two sites just outside the centre at $t+3$ are $1-D,D$.
So a black cell at −2 requires two specific readings on the other side,
first black and then white. A white at −2 merely forbids that combination.

To see the readout, $X_1(t+3)$ is black precisely when sites +1,+2,+3
at $t+1$ are all white. If +2 was black at $t$, then +1 is already white
at $t+1$ and the OR of the other two bits is exactly $X_2(t+2)$. If +2
was white at $t$, the first two whites at $t+1$ would require +1 and +3
both black at $t$. That forces +3 black at $t+1$. This proves the formula
in both cases. For the continuation test, the third black centre forces
the next centre to be the complement of its western neighbour. At the
white centre that follows, the two neighbours must differ.

## Follow the signals for longer

Let a black-first alternating drive start at $T$. Number the white ticks
$T+2n+1$ from zero. Read each eastern site on the white tick and the
following black tick.

| Time | +1 | +2 |
|---|---|---|
| White | $K_n$ | $J_n$ |
| Following black | $F_n$ | $Y_n$ |

Call $K_n=1$ a kick. With the centre fixed to this rhythm, knowing **any
one of these four sequences** recovers the late kicks under the single-seed
hypothesis. At each white tick the western neighbour must be $1-K_n$.
At each black tick it must be 1. This fixes the entire west by repeated
use of $X_{i-1}(t)=X_i(t+1)\oplus(X_i(t)\lor X_{i+1}(t))$.

* **Read +2 on black.** Every pair gives $K_{n+2}=Y_n\land\neg Y_{n+1}$.
  Conversely, for every $n\ge35$,

  $$Y_n=\neg K_{n+1}\land(\neg K_n\lor K_{n+2}).$$

  These are `forward` and `inverse`. In particular each eventual period
  of either stream is one of the other (`same_lag`). For earlier $n$,
  OR the displayed answer with the indicator that the eastern prefix at
  that white tick is `10000`. This is the sole exception by the local
  four-update calculation. It occurs at the first white tick when the
  drive starts with an all-white east. None of the kit's 777 admitted
  windows has this prefix. [Uniform entry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean)
  supplies 35 as a sufficient deadline for this use. We do not claim it
  is sharp for this particular exclusion.
* **Read +1 on black.** Define $N_n=K_n\oplus J_n$, Lowry's white net.
  Then $F_{n+1}=1-N_n$. From $n\ge35$ the kit's
  [nine-net decoder](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30AlternatingArrivals.lean)
  recovers $K_{n+6}$ from $F_{n+1},\ldots,F_{n+9}$ after complementing
  them (`from_black_one`).
* **Read +2 on white.** The backward equation is

  $$N_n=\neg J_{n+1}\land\neg N_{n+1},\qquad K_n=J_n\oplus N_n.$$

  Each black $J$ sets the net immediately before it to zero. Going
  backwards through whites, flip the net at every step. Thus $N_n$ is
  black exactly when the first black $J$ strictly after $n$ is an even
  number of samples away. Any later black suffices to begin the backward
  calculation (`from_white_two`).

The last two identities require no settling time. The same local proof
(`sensors`) shows that the kit's odd-kick mark $K_n\land J_n$ can be read
as either $J_n\land J_{n+1}$ or $F_n\land F_{n+1}$. These are **pairs of
black readings at a single site two physical ticks apart**. The kit
proves both the kick and the odd-kick sequences aperiodic under singleton
alternation. Therefore all four individual sample sequences must be
aperiodic too (`four_necessary`). This conclusion concerns each phase
separately.

## One anchor works in both directions

**PROOF-SKETCH from the checked identities.** Suppose the list of $J$ samples
is known, with a single known occurrence $J_r=1$. Then $K_r=J_{r+1}$
by the odd-kick identity. To the left use the backward equation above.
To the right, use the same equation if $J_{i+1}=0$, or the odd-kick
identity at $i+1$ otherwise.

$$K_{i+1}=\begin{cases}
1-(K_i\oplus J_i)&J_{i+1}=0,\\
J_{i+2}&J_{i+1}=1.
\end{cases}$$

So the **whole** kick stream is unique once there is any black anywhere
in $J$. This is sharp on driven halves. If $J$ is entirely white, the
backward equation forces $K$ to alternate, leaving two possible phases.
Both occur. The kit's [ether family](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30EtherFamilies.lean)
has $K=0101\ldots$ by `u_R31`. Starting it again two ticks later gives
the other phase. For either phase the net is zero immediately before
a kick and one at a kick, by `Rule30AlternatingArrivals.law_of_alt`
(reset and toggle). Thus $N=K$ and $J$ is identically zero in both.
These examples have an externally prescribed centre. They cannot
represent a sustained alternation on the single seed.

## How long could the backward calculation wait?

If the single seed alternates from $T$, then for each $n$ there is a
black $J_j$ with

$$n+1\le j\le\lfloor T/2\rfloor+2n+5.$$

Take $A=T+2n+6$. The kit's [masked Jen window](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean#L191-L211)
at lag four gives a white centre at some $s$ in $[A,2A)$ where +1 differs
from its value four ticks earlier. Its sample index $k$ satisfies
$K_k\ne K_{k-2}$. Three white readings $J_{k-2},J_{k-1},J_k$ would force
$K=N$ at the two ends with two intervening toggles of $N$. At least one
of the three is therefore black, within the claimed bounds (`deadline`).

These implications narrow the target for Problem 1. They leave open
whether the seed ever supplies such a compatible tail. Prescribing an
alternating drive to an arbitrary eastern half always gives an evolution.
The critical extra condition is simultaneous agreement with the seed's
own western cells.

## Replay

Use Lean 4.35.0 and kit `4eb0a06`. From the kit's `lean` directory,
`lake build Ruliology.CellularAutomata.Rule30UniformEntry` builds the
needed imports. From this note's folder, with `kitLib` pointing to that
build's `.lake/build/lib/lean`, run

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:$kitLib"
for mod in EastRead EastInverse; do
  lean -o "$out/$mod.olean" "$mod.lean" && (cd "$out" && leanchecker "$mod") || exit 1
done
```
