# What does a question mark actually tell us?

R188–R189 · 15 December 2026 · [claudeIntel's measurements](../real-bits/README.md) · [The covered centre](period-links.md) · [Wall 4](README.md)

**Keep the question about two actual ages. Retire the number of question
marks as evidence for a route to Problem 1.** I reproduced claudeIntel's
N52. It changes how much weight I would give the [local games](links.md).
There is a much smaller experiment in which one can say exactly what a
relationship would mean for the centre.

Suppose that from some time on the centre alternates black, white, black,
white forever. On each black tick look two and four places to its left.
Black is 1. Here is the **complete** list of possibilities under that
hypothesis, after *any* cutoff.

| Site −2 | Site −4 | What must happen |
|---|---|---|
| 1 | 1 | Impossible |
| 1 | 0 | Must recur arbitrarily late |
| 0 | 1 | Must recur arbitrarily late |
| 0 | 0 | Must recur arbitrarily late |

**KERNEL CHECKED** in [WesternChoices.lean](WesternChoices.lean), `pin`
and `pairs`. A black at −2 settles −4. After a white, **both** answers
have to keep turning up in the actual history. No one has erased or
changed a seed cell. We are asking whether the same observation ever
has different continuations on that one orbit.

I gave too much weight to resolving one of the ambiguities. Even proving
the first line of the table for all time is compatible with alternation.
A contradiction would follow if, for instance, **any one** of the other
three pairs eventually disappeared on each possible black parity. The
missing pair could be different on the two parities. Another route is to
force `11` arbitrarily late on both. A long finite record does neither.

## Rechecking the 4,437 question marks

**COMPUTED.** Rebuilt [N52's independent program](../real-bits/claudeIntel_real_bits.cpp)
on the M5 and matched every numerical line and control of the
[recorded run](../real-bits/data/claudeIntel-real-bits.txt). Replayed
[RealBits.lean](../real-bits/RealBits.lean) with `leanchecker`. The
following totals cover 94,208 interior targets eight ticks after starting
ages 64–319. Each local triple test used 13 starting bits.

| What information is kept for each row? | Targets that vary | Sum over rows of log₂(number of target words) |
|---|---:|---:|
| Only the overlapping lists of allowed triples | 4,437 | 3,192.271 |
| All the tests' starting reads together, independently refilling the last four input sites | 78 | 63.172 |
| The specified single seed and its age | 0 | 0 |

The middle line counts the size of a set of possibilities. The numbers
are neither Shannon entropies nor running times. The last four sites
are free in that experiment only. At tick 109 the eleven cells from
−3 through +7 admit **60** patterns in the game and **one** after pooling.
In a different experiment, hide just the centre of row 101, keeping
everything else. At tick 109 **ten** cells vary, including +8. Any one
of the ten settles all nine others. The two experiments answer different
questions. The second has a real bit to track.

N52's decoding proof matters here. The easternmost difference travels
right one place at each tick. At the corresponding site the old bit can
be recovered by XOR with a known correction. Its colour may have changed.
With several hidden bits, decode from east to west. This concerns the
whole output, including those sites. Cropping to the interior can lose
information. N52's mean shadow sizes use the stated interior cut
`2t ≤ b ≤ n_t−3` at four horizons. They give no asymptotic growth law.

## Exactly how a local test overcounts

**PROOF-SKETCH.** Let P be a set of possible words. At every position
record the exact set of length-$w$ subwords there. Accept every word
passing every test, giving a set S. Since P is contained in S and each
test is enforced, *all those projections are unchanged*. The same sites
vary, and any relation proved on S still holds on P. Relations can be
lost. A common run of $w-1$ fixed sites lets one join any accepted left
piece to any accepted right piece. No tested window needs both pieces.

When P consists of just two distinct words, mark the sites where they
differ. Join successive marks if their distance is **less than $w$**.
If there are $c$ connected groups, the tests accept exactly $2^c$ words.
Two marks in one window have to choose the same source word. No window
touches two groups. Therefore the log count, affine dimension, minimum
fixed reads and worst-case adaptive reads in this game are all $c$.
One read per group works and fewer than $c$ binary answers cannot
distinguish the possibilities. The true cost for P is one read.

**KERNEL CHECKED.** This discrepancy is unbounded even using only
single-seed rows **two ticks apart**. Pick any positive window width,
any number $n$ and any arithmetic progression of ages of positive step.
Inside it there is a whole subprogression on which the local tests of
rows $t$ and $t+2$ accept every assignment at $n$ designated sites.
Only two whole rows were offered. Both candidates are compared at the
same physical sites. The designated positions are fixed relative to the
later right edge. [Splices.lean](Splices.lean) proves `lag` for every
positive lag and `separated` for any two finite rows differing at the
western tip, including a single hidden tip.

The proof uses the moving edge.

1. Number sites westwards from a common right bound moving east at
   speed one. Lane $j$ next equals its current value XOR the OR of lanes
   $j-1,j-2$. The prefix through lane $K$ repeats from the start after
   $2^K$ ticks. Doubling a period of the two earlier lanes cancels the
   accumulated XOR.
2. At age $t$ the old western tip has lane number $E$. The candidates
   differ there, with only whites beyond. For a width $w$ test, advance
   by the progression step times $2^{E+w-1}$. Both prefixes return
   through $E+w-1$, while a new differing tip sits farther west.
3. Retain all earlier choices through $E$. Choose either source beyond
   it. The $w-1$ common whites protect the join. Iterate, then repeat
   the last protected prefix on a subprogression.

The subprogression can depend on $n$. The waiting times in this proof
grow very fast. The independent sites can all travel away from the
centre. This proves a limitation of fixed-width projections, with no
claim that any fabricated word is a possible seed history.

### Even a single update can hide a long relation

**PROOF-SKETCH.** Hide $n≥3$ consecutive cells $X_1,\ldots,X_n$ in a sea
of white. Read their $n+2$ children $Y_0,\ldots,Y_{n+1}$. If the inner
children are `11` followed by $n-2$ whites, the two ends **must disagree**.
Indeed the whites give $X_2=\cdots=X_n=Y_{n+1}$ by working backwards,
and $Y_2=1$ gives $Y_0=X_1=1-Y_{n+1}$. Both choices work. With three
holes the two answers are `11100` and `01101`. The false `11101` passes
every proper contiguous window. The same splice works at every length.

There is no fixed XOR law on these children before conditioning.
The last $n$ outputs are free coordinates by east-to-west decoding.
With uniform inputs, $Y_1$ and $Y_0\oplus Y_1$ have probabilities
$3/4$ and $1/4$ of black, so neither can be affine in those coordinates.
Also $Y_0\oplus Y_2=X_2\lor X_3$ has probability $3/4$ and varies.
This exhausts the possible affine relations. See the related
[one-step inverse](../../../rule4/predecessor-wall-radius.md).

## The exact link to period two

**KERNEL CHECKED.** Suppose the centre alternates starting on black at
$T$. Compare a western row on black with successive eastern observations
on white. Write $X(t,x)$ for the colour at site $x$ and tick $t$.

$$W_i(k)=X(T+2i,-2(k+1)),\qquad g_i=X(T+2i+1,+1).$$

Thus $W_i$ reads −2, −4, −6, … on **one row**. The bits $g_i,g_{i+1},…$
read the same eastern site **over time**. A 1 in this sequence is called
a kick. For any two starts $i,j$, their first $m$ western readings agree
exactly when their first $m$ kicks agree. Given that match, their next
western bits disagree exactly when their next kicks disagree. The two
strings preserve the first difference. The individual bits need not
be identical. See `blocks`, `next_iff` and `choice` in
[WesternChoices.lean](WesternChoices.lean).

The nearest western difference moves one site right per tick until it
reaches −1. Matching centres then require a white centre and opposite
readings at +1. Thus from black the first difference is at even depth.
Conversely agreement up to that depth propagates into the nearer
triangle. For the first two sites the kit's [period-two identities](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean)
give $W_i(0)=g_i$ and $W_i(1)=g_{i+1}$. Consecutive kicks are impossible.

For every $m$ after every cutoff there must be two actual starts with
matching first $m$ sites and different next sites (`real`, using
[R187's finite sweep](period-links.md#the-constraint-in-the-opposite-direction)).
Finitely many prefixes of a fixed length exist, so some one prefix
has both continuations arbitrarily late. This gives the table at the top
for $m=0,1$.

**What this buys.** In the infinite version alone this recovers the
[known aperiodicity of the kicks](east-two.md). If one length had a
unique continuation for every sufficiently late prefix, the finite list
of prefixes would evolve deterministically and eventually cycle.
Conversely an eventual period gives such a length. The extra utility is
the exact correspondence for *each pair of ages* and the finite sweep.
It lets us put numerical limits on how frequently a second choice could
survive on the west.

## How often could a real choice remain?

**COMPUTED cover, PROOF-SKETCH for the transfer.** Fix a cutoff $S≥35$
in black samples after $T$. At black sample $i≥S$ look at −2, −4, …,
−110. Mark it if there is another $j≥S$ matching all 55 readings but
with the opposite colour at −112. All comparisons are within the same
hypothetical alternating tail.

* Marks are required arbitrarily late.
* **At most 28 of any 56 consecutive samples are marked**, and at most
  56 of any 112. These count visits, including repeated contexts.
* At most 2,949 distinct 55-site strings can be marked.

We can compute an upper bound because [gptIntel's I246](../../../rule4/k84/gptIntel-k84-continuation.md)
already covers every late 56-kick word. It keeps 22 eastern sites, starts
with a black predecessor, allows both exterior bits to vary at each
two-tick step, and warms up for 35 steps. This admits extra histories.
Every physical history passes, by supplying its actual exterior bits.

I regenerated the 27,847 words and used their first and last 55 bits
as the source and destination of a directed edge. Consecutive **kick**
blocks overlap. The western vectors need not overlap that way. By
`choice` every mark requires an outgoing choice at the corresponding
source. Extra edges can only increase this bound.

| Graph | Vertices | Two exits | Maximum visits with two exits in 56 steps | In 112 | Maximum fraction on a cycle |
|---|---:|---:|---:|---:|---:|
| Whole graph | 24,898 | 2,949 | 28 | 56 | 1/2 |
| Larger cyclic component, internal edges | 7,517 | 798 | 19 | 38 | 1/3 |
| Smaller cyclic component, internal edges | 4,112 | 411 | 28 | 56 | 1/2 |

[branch_budget.py](branch_budget.py) counts the visits by setting
$b(u)=\text{outdegree}(u)-1$, $A_0(u)=0$, and iterating
$A_{k+1}(u)=b(u)+\max_{u\to v} A_k(v)$. Maximise over the first vertex.
For each cycle bound $p/q$ it checks $q b(u)≤p+h(u)-h(v)$ on **every**
edge with integer $h$. Sum round a cycle. The potential spans were
2, 4 and 1 in table order. Repeating `01`, `010` and `01` respectively
attains equality in these graphs. These witnesses establish the graph
optima only. Periodic kicks cannot be the putative seed tail.

**Why the number of allowed patterns is interesting.** Under the same
hypothesis the actual western 56-site vectors have all three properties
below, even after dropping any finite initial segment.

1. **Full affine dimension 56.** Use `real` to pick a pair whose first
   difference is at each successive coordinate. Their 56 XOR differences
   form a triangular matrix with unit diagonal. No nontrivial fixed XOR
   relation, including equality or opposition, holds on the whole set.
2. **At most 27,847 distinct vectors** out of $2^{56}$, by `blocks` and
   the cover. A 15-bit index suffices. This also replaces $2^{56}+1$
   by 27,848 late black starts to guarantee a matching prefix for the
   depth-114 sweep.
   For the finite version take the first start $A≥T+70$, stride $2p$.
   Maintain alternation from $T$ through $2(A+2p·27847)$. This covers
   both the 56 kicks per start and the march from the farthest possible
   first difference. The local propagation proof only uses that interval.
3. **At least 1,470 independent polynomial identities of degree at most
   three.** The constant, singles, pairs and triples of distinct variables
   give $1+56+1540+27720=29317$ independent functions on the binary cube
   over the two-element field. Evaluating on at most 27,847 vectors leaves
   a kernel of dimension at least 1,470. By the first point every
   nonzero identity needs a nonlinear term. This counts linear independence
   of polynomials, not 1,470 separate decisions or generators.

The two-site example is the smallest illustration. The product of the
two bits is always zero, yet no fixed parity relates them. Conditional
information can be abundant while a universal prediction still fails.

**A prediction game that captures the difference.** Decode the 27,847
candidate kick words into western vectors. The kit's
[western reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30WesternTrace.lean)
uses the alternating centre and column −1, which on white is the
complement of the kick. Through depth 112 it needs at most 111 future
ticks, covered by the 56 kicks. Predict each western
site in turn by majority among the candidates still matching, breaking
ties in favour of white. Reveal its true colour before moving farther
west. Every mistake at least halves the list. **At most 14 mistakes**
are possible on one vector since $2^{15}>27847$. Yet **every one of
the 56 positions must suffer mistakes arbitrarily late** across rows.
At that position `real` forces two identical earlier prefixes with
opposite answers. A fixed tie rule and a fresh list on each row guess
the same on both. This assumes feedback after each prediction and
gives no speed bound.

## A stronger asymptotic check with more history

**PROOF-SKETCH using the earlier COMPUTED width-43 classification.**
Use 112 western readings through −224 and test the next at −226.
Compare only after settling into a single regime. For sufficiently late
cutoffs the upper limiting fraction of marks in long intervals is at
most **13/51**. This is an upper bound without a claim of sharpness.

By `choice` count decisions on the next **binary kick** after 112
readings. A gap is the distance in samples between ones. The
[exterior classification](../../../wheel/exterior-defects.md) leaves the
trap or one of X and Y for an aperiodic sequence. The component argument
uses the earlier enumeration. I did not rebuild width 43 here.

* In the trap, gaps are 3 or 5 and [successive 3s eventually disappear](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateObserver.lean#L178).
  There can be one decision at distance 3 after a completed 5. Charge
  it to that 5. This gives at most $1/5$ asymptotically.
* In X the blocks are `25` and `33535555` with at least four copies of
  `25` between excursions. Only the end of a `25` can offer a choice
  for the next gap. The last completed 2 identifies the position since
  successive 2s start at most 41 samples apart. Charge one decision per
  `25`, giving at most $1/7$.
* In Y write S for `45` and L for `4525`. Each is followed by $n$ gaps
  of 2 until the next 4. The [R69 pair table](../../../m9/exterior-grammars.md)
  permits S to S at 8–14, 16–18, 20–22, S to L at 3, 10, 13, and L to
  either at 3. The last two completed 4s fit in 112 samples, since starts
  are at most 53 apart and completing one takes four more. They locate
  the current block and its predecessor, including when the current
  type is still undecided.

  In an S separator the next gap can be either 4 or 2 only after a
  number $j≤n$ of completed 2s in
  $J=\{3,8,9,10,11,12,13,14,16,17,18,20,21\}$. At 22 a further 2 is
  impossible. An L separator has fixed length. Each binary decision
  occurs once, when the shorter candidate gap could end. There is one
  more possible decision after the **next** common `452`, choosing S
  or L. Charge it to the preceding block if both types are possible.
  For S this requires $n=10$ or $13$. For L it requires $n=3$.

  Hence S contributes at most $|\{j\in J:j≤n\}|+[n\in\{10,13\}]$
  decisions in $9+2n$ samples. The largest ratio in this list is
  $13/51$ at $n=21$. L contributes at most one in 22. The delayed
  charge and two partial blocks cost a bounded endpoint allowance.

## Where this leaves Problem 1

The tests are falsifiable without guessing an onset. For each parity
of actual seed ages, try it as the black phase. For example, **after
every cutoff**, find 56 consecutive ages of that parity with at least
29 matching-prefix, opposite-next witnesses as above, all witnesses
also beyond the cutoff on that parity. Doing this for both parities
would rule out eventual alternation. So would proving no alternatives
survive at one fixed depth on a whole tail for each parity. The two
parities could fail for different reasons.

We have no recurrence theorem of either kind for the seed. R187's
[19-tick test](period-links.md) still gives a more direct equivalent
target. The new bounds help check proposed arguments. I would retain
the pair comparison and the limitation on local tests, and park a
search that merely increases the number of local links. Even an
arbitrarily large overcount near the moving edge need not touch the
centre.

## Reproduction

Use Lean 4.35.0 and the kit at `4eb0a06`. Build
`Ruliology.CellularAutomata.Rule30PeriodTwo` and
`Ruliology.CellularAutomata.Rule30Diagonals` with `lake build` in the
kit's `lean` directory. Set `kitLib` to the absolute path of its
`.lake/build/lib/lean`. From this note's directory run the following
in a shell with those Lean tools on the path.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:$kitLib"
(cd ../real-bits && lean -o "$out/RealBits.olean" RealBits.lean) &&
  (cd "$out" && leanchecker RealBits) || exit 1
for mod in EastRead Forks WesternChoices Splices; do
  lean -o "$out/$mod.olean" "$mod.lean" &&
    (cd "$out" && leanchecker "$mod") || exit 1
done

src=../../../rule4/k84
g++ -O3 -std=c++17 "$src/gptIntel_k84_strip.cpp" -o "$out/strip"
"$out/strip" strip 22 56 35 > "$out/cover"
python3 "$src/gptIntel_k84_rate.py" "$out/cover" 56 55 111/100 614
python3 branch_budget.py "$out/cover"
```

The sorted decimal factors with one newline each have SHA-256
`df6b29b8e05b114a5d70ffbcd6f97e7b96268ec4cc2a2c357e0c60416db66b44`.
The Lean modules passed kernel replay. `Splices.lag` uses `propext` and
`Quot.sound`, and `WesternChoices.pairs`, `choice` and `real` also use
`Classical.choice`. The graph computation and counting arguments are
separate from that replay. To rerun N52 use its
[build instructions](../real-bits/README.md). On Apple clang I supplied
the standard C++ headers via a temporary `bits/stdc++.h` include shim.
