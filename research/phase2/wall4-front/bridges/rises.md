# Pairing the ends of western white runs

**PROOF-SKETCH.** Use the single black seed at coordinate zero, with
white $0$ and black $1$. Number ticks from zero. Here is a graph on
**times** built entirely from the western half of the pyramid. If the
centre eventually alternates, it must pass a parity check on this graph
at every sufficiently late time. The check works for either phase.

## Draw the graph

1. At tick $s$, find each **finite maximal** white run $[a,b]$ of
   length at least two whose right end is at or west of $-2$. Join
   vertices $s-b-1$ and $s-a-1$. For example a run from $-9$ to $-4$
   contributes an edge between times $s+3$ and $s+8$. Count every
   shrinking slice of a triangle, each on its own row.
2. At each tick $\tau\ge2$ with a white cell at $-1$, join
   $\tau-2$ to $\tau$.

Keep parallel edges. Only finitely many touch any vertex. If the centre
eventually alternates, **every sufficiently late vertex must have as
many incident edges modulo two as its time label**. Even vertices have
even degree, odd vertices odd degree.

For any finite set of late vertices, every internal edge contributes
twice. Consequently the number of edges leaving the set must have the
same parity as the number of odd vertices in it. This works even if
the internal edges are unknown. A finite component lying entirely in the
tail must contain an even number of odd vertices. A cut with just one
unsettled edge fixes the presence or absence of that edge.

A violation arbitrarily late would exclude alternation. A single
violation only constrains the onset. The hypothesis also forbids a white
pair across $-2,-1$. That check is needed when using the graph.

## Why the times are joined

Write $X_j(s)$ for a colour. Let $D_i(s)=X_i(s)\oplus X_{i+1}(s)$
record a disagreement across an adjacent pair. Let $R_i(s)$ mark a
rise from white to black at $i$ between $s$ and $s+1$. Rule 30 gives

$$D_i(s+1)=D_{i-1}(s)\oplus R_{i+1}(s).$$

Indeed XOR the two child equations. The two OR terms cancel when
$X_{i+1}=1$. When $X_{i+1}=0$ their XOR is $X_i\oplus X_{i+2}$,
the next colour at $i+1$. That is exactly the rise indicator.

Follow this identity to site $-3$ at time $r$. The seed starts with
both sites at $-3-r,-2-r$ white. Thus

$$D_{-3}(r)=\bigoplus_{s=0}^{r-1}R_{s-r-1}(s).$$

A rise occurs exactly at an endpoint of a white run of length at least
two. The sum sees sites $x\le-2$ only, at projected time $r=s-x-1$.
Every finite white run wholly in that region supplies the two endpoints
of the first kind of edge. On the seed the infinite western exterior
supplies just the rise at $-s-1$ for $s\ge1$, projected to $2s$. This
explains why the parity of the absolute tick matters.

A run crossing $-2,-1$ could contribute a single unpaired endpoint.
If the centre alternates, that pair cannot be white in the tail, as
shown below. Earlier crossing runs have finitely many projected times.
Writing $H_r$ for the degree modulo two from the first kind of edge alone,
we obtain, for all sufficiently late $r$,

$$D_{-3}(r)=H_r\oplus [r\text{ even}].$$

For a finite version suppose the centre alternates from $T$ onwards.
At $s<T$ any finite western endpoint has $x\ge1-s$ and projects to at
most $2s-2$. Hence $r\ge 2T+2$ is more than sufficient to remove all
earlier crossings.

## What alternation would force

Let $W_i$ be consecutive white-centre ticks in an alternating tail
and $B_i=W_i+1$ the black ticks immediately after. Write
$g_i=X_{+1}(W_i)$, called a kick when it equals one. A black centre
must have $X_{-1}=1$ to turn white. A rising centre requires
$X_{-1}(W_i)=1\oplus g_i$. Applying the rule at $-1$ now gives

$$X_{-2}(W_i)=g_i,\qquad X_{-2}(B_i)=g_{i+1}.$$

In particular $-2,-1$ are never both white. Their disagreement is
$1$ at $W_i$ and $1\oplus g_{i+1}$ at $B_i$. Transporting that
disagreement back one tick uses $R_{-1}(W_i)=g_i$ and $R_{-1}(B_i)=0$,
so

$$D_{-3}(B_i)=1,\qquad D_{-3}(W_i)=1\oplus g_i\oplus g_{i+1}.$$

Put $K_r=1\oplus X_{-1}(r)$. Thus $K_{W_i}=g_i$ and $K_{B_i}=0$.
The two formulas combine to give
$D_{-3}(r)=1\oplus K_r\oplus K_{r+2}$.
The second kind of edge contributes exactly $K_r\oplus K_{r+2}$ at a
late vertex $r$. Combining this with the exterior contribution proves

$$H_r\oplus K_r\oplus K_{r+2}=r\bmod 2.$$

Conversely the parity equations alone need not enforce the proposed
centre colours. They express a western consequence. No free choice of
the unseen eastern cells can repair a violated equation in an alternating
tail.

## What the first edges already reveal

Define the observed mismatch $M_r=H_r\oplus(r\bmod2)$. Under alternation
$M$ vanishes on every late black tick. On white ticks it is the sequence
of changes $g_i\oplus g_{i+1}$. The kicks cannot occur on consecutive
white ticks. If $g_i=1$, then $X_{+1}(B_i)=1$ by the rule and
$X_{+1}(W_{i+1})=0$ because the intervening centre is black. Thus

- each kick contributes a pair of ones in $M$ at $W_i-2,W_i$,
- distinct pairs never overlap, though they can touch in the sequence
  of white samples,
- a zero on a known white phase fixes **both** corresponding kicks to
  zero, and a one forces them to differ.

The sequence of kicks cannot eventually be periodic on the seed.
Otherwise $X_{-1}$ and $X_0$ would both be eventually periodic, violating
[Jen's theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Jen.lean).
Therefore zeros and ones both recur among the white samples of $M$.
In fact $M$ must be aperiodic. A period of the sampled differences
makes the sampled bits repeat with at most twice that period, by XORing
over two copies. Hence a late nonzero mismatch identifies the white
phase, and a zero on it anchors all subsequent kicks by prefix XOR. On
the other side of the anchor the same equation reads backwards as far
as alternation holds.

There are also finite tests in the graph alone. In the eventual sequence
of kick positions on the white samples, the
[kit's gap restriction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30UniformEntry.lean#L124-L161)
allows only the successive gap pairs $22,24,25,33,35,45,52,53,55$.
For the single seed use the full late kick law from
[the period-two reduction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean).
Between two successive pairs in $M$ there are $d-2$ zeros on the white
samples when the kicks are $d$ samples apart. These intervening zero
counts, **including zero**, consequently have adjacent pairs only in

$$00,\ 02,\ 03,\ 11,\ 13,\ 23,\ 30,\ 31,\ 33.$$

In particular four consecutive zeros on the white samples are impossible.
Any eight consecutive late vertices therefore contain a nonzero
$M_r$. No phase choice can work if eight consecutive zeros occur
arbitrarily late, or if ones recur on both absolute parities.

## A deadline for decoding from the run edges alone

Only the first kind of edge goes into $M$. The parity of one nonzero
$M_r$ identifies the candidate white phase. There is also an explicit
deadline to find a zero **on that phase**. Starting at any sufficiently
late white tick $u$, a white-sample zero must occur by tick $2u+3$.
Consequently observations in this window determine the kick at $u$
itself without consulting site $-1$ or the east. When deciding whether
a run ending at $-2$ is maximal, take that site as the cutoff. In
the alternating tail the run cannot continue to $-1$.

Here is the moving-edge argument. For $0<s<t$, suppose the centre
agrees from starts $s,t$ for $w+1$ ticks. Also suppose the bit
$(1-X_0)X_{+1}$ agrees for the first $w$ ticks. Rule 30 then forces
agreement at $-1$ for those $w$ ticks. Going west one step at a time
forces agreement of the two starting rows through depth $w$. Thus
$w<t$, because site $-t$ is black at $t$ and white at $s$. This is the
[kit's finite masked repeat bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GapRepetitions.lean#L57-L87).

If $L\ge1$ successive white samples of $M$ beginning at $u$ are one,
the $L+1$ corresponding kicks alternate. The readings just used agree
at starts $u-1,u+3$ for $w=2L-1$ updates. Both first ticks are black,
and the $L-1$ white comparisons agree because the kick word repeats
after two samples on that overlap. Thus $2L-1<u+3$. The first zero
is no later than $u+2\lfloor(u+3)/2\rfloor$, proving the deadline.

More generally let identical blocks of $L$ white samples of $M$ begin
at $u<v$. Their two strings of $L+1$ kicks agree or are complementary,
by the XOR equations. In the first case the moving-edge bound at
$u-1,v-1$ yields $2L+3<v-1$. In the complementary case neither string
can have adjacent ones, so neither has adjacent zeros either. Both
alternate and $2L-1<u+3$. Thus *even the first edges alone* cannot give
arbitrarily long repeated blocks too early on this orbit under the
alternation hypothesis.

## A distant reading for the same mismatch

The [western depth-eight identity](nine.md) uses the same indexing,
with $W_i$ immediately before $B_i$. In the notation here it gives
$X_{-8}(B_i)=g_{i+3}\oplus g_{i+4}=M_{W_{i+3}}$. For every
sufficiently late white $r$,

$$H_r=(r\bmod2)\oplus X_{-8}(r-5).$$

This is a second way to check the same western network. The graph gives
an exact count of how the white-run endpoints must fit together. The
transport identity also explains its limitation. Summing all the
incident edges recovers a local disagreement, so the missing step is
still an **independent reason on the seed** for a forbidden pattern or
a failed cut to recur. Geometry alone has not supplied that recurrence.

## Exactly what the network certifies

Fix one proposed clock, white at parity $q$ and black at the other
parity. There is a converse that distinguishes the western information
from the eastern condition. On the single seed the following two
statements are equivalent.

1. Eventually all three tests pass. There is no white pair at $-2,-1$.
   The full graph degree agrees with the parity of the vertex label.
   The first-edge mismatch $M$ vanishes on the proposed black phase.
2. From some tick on, imposing this clock in place of the actual
   centre leaves the entire western evolution unchanged, **and** site
   $-1$ is black on every proposed black phase.

In statement 2, start the western half at its actual row at the chosen
tick and drive it with the clock. Equality is required at all subsequent
ticks, at every site strictly west of the centre.

Write $w_s=X_{-1}(s)$ and $c_s=X_0(s)$. First assume only the
no-crossing test from statement 1. The counting argument then gives
$H_r=D_{-3}(r)\oplus[r\text{ even}]$ for all late $r$, regardless of
what the centre does. Since $K_s=1\oplus w_s$, the full degree test
at vertex $s-1$ is exactly

$$D_{-3}(s-1)\oplus w_{s-1}\oplus w_{s+1}=1.$$

The left side is always $w_s\lor(w_{s-1}\oplus c_s)$. Indeed the
transport identity and the rule at $-1$ give

$$D_{-3}(s-1)=D_{-2}(s)\oplus(1-w_{s-1})w_s,\qquad
D_{-2}(s)=w_{s+1}\oplus(1-w_s)c_s.$$

When $w_s=1$ the proposed left side reduces to
$(1-w_{s-1})\oplus w_{s-1}=1$. When $w_s=0$ it reduces to
$c_s\oplus w_{s-1}$.

Thus at each late zero of $w$, $c_s=1-w_{s-1}$. If $w_s=w_{s+1}=0$,
the no-crossing test gives $X_{-2}(s)=1$, so the rule forces $c_s=1$.
It follows that $w_{s-1}=0$ too. A double zero propagates backwards
to the cutoff. Double zeros arbitrarily late would therefore make
$w$ eventually all white. This is impossible by the
[kit's no-constant-column theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FiniteConfigs.lean#L211).
Consequently the late zeros of $w$ are isolated, and $c_s=0$ at
each of them.

Now use the third test. Since $M_r=K_r\oplus K_{r+2}$ by the full
degree test, $w$ is eventually constant on the proposed black phase.
If it were constantly white there, isolation would force black at
every proposed white phase. In that case $c_s=0$ at each proposed
black phase, and $w_s=0$ there, so $w_{s+1}=X_{-2}(s)=1$.
At each proposed white phase $w_s=1$ and $w_{s+1}=0$, which again
forces $X_{-2}(s)=1$. Site $-2$ would be eventually constant black,
also impossible. Thus $w$ is black at all late proposed black phases.
Its zeros occur only at proposed white phases, where $c_s=0$. These
are precisely the times when the update at $-1$ can depend on the
centre. All other western updates ignore the centre. Induction proves 2.

Conversely assume 2. All late zeros of $w$ lie on the proposed white
phase and are isolated. At those times the update at $-1$ depends
injectively on the centre. Equality of the two western evolutions
therefore forces $c_s=0$, and $w_{s+1}=1$ forces $X_{-2}(s)=1$.
This gives the no-crossing test. The displayed identity gives the full
degree test since $w_s=0$ implies $w_{s-1}=1$ and $c_s=0$.
Finally $K$ vanishes on the black phase, hence so does $M$.

**The remaining eastern condition is exact.** With these three
western tests, the centre eventually follows the proposed clock if
and only if on every sufficiently late proposed white tick $s$,

$$X_{+1}(s)=1-w_s.$$

Necessity is the rule at a rising centre. For sufficiency, start at
a late zero of $w$, available by the same no-constant-column theorem.
This is a proposed white tick with actual centre white. The eastern
condition forces the rise, and the following black $w$ forces the
fall. The same two steps now repeat indefinitely.

This gives a division of the test into observations of the west and
one comparison across the centre. Establishing that some test must
fail arbitrarily late on the seed remains open.

## Hide the centre and its left neighbour altogether

The full graph test can be replaced by three observed columns. Here is
an exact version that also permits most of the readings at the third
column to be missing. Keep a proposed white parity $q$. Write $W_i$ for
its ticks and $B_i=W_i+1$ for the proposed black ticks, regardless of the
actual colours. Write $U(s)=X_{-2}(s)$ and $h_i=U(W_i)$.

On the seed, eventual agreement with the proposed clock is equivalent
to the conjunction of these two tests.

1. **Pair and link.** At every sufficiently late $i$,
   $U(B_{i-1})=U(W_i)=X_{+1}(W_i)$.
2. **One type of anchor.** At arbitrarily late transitions
   $h_i=1,\ h_{i+1}=0$, the cell at $-3$ on tick $B_i$ is black.

For necessity, the formulas for depth two give the pair and link.
Since $D_{-3}(B_i)=1$, we also have $X_{-3}(B_i)=1-h_{i+1}$.
The sequence $h$ cannot be eventually constant since the pair condition
would then make $U$ eventually constant. Hence transitions from 1 to 0
do recur arbitrarily late.

For sufficiency, choose just **one** of the indicated anchors after
the pair and link have begun and far enough along that both adjacent
tests hold. The unobserved cells are determined in this order.

- $U(B_i)=U(W_{i+1})=0$. The black at $-3$ on tick $B_i$ therefore
  forces $w_{B_i}=1$ by the rule at $-2$.
- Since $U(W_i)=1$, the equation at $-1$ now says
  $1=1\oplus(w_{W_i}\lor c_{W_i})$. Hence both hidden bits are white.
- More generally, suppose $c_{W_j}=0$ and $w_{W_j}=1-h_j$.
  The pair and link force $c_{B_j}=1$ and $w_{B_j}=1$.
  The following tick has $c_{W_{j+1}}=0$ and
  $w_{W_{j+1}}=1-U(B_j)=1-h_{j+1}$. This gives the induction starting
  at $j=i$.

For a denser version of the test, use
$X_{-3}(W_i)=X_{-3}(B_i)=1-h_{i+1}$ eventually in place of the anchor.
These two identities follow from the two disagreement equations under
alternation. Conversely they supply every required anchor, because the
pair condition and the moving seed rule out a constant $h$. Neither
test requires an assumption on consecutive kicks.

A finite segment of pair and link tests with one anchor gives the
same deduction through the segment's end. For the infinite question,
if the first test held eventually but the centre failed to alternate,
**every sufficiently late** $1$ to $0$ transition would have to give
white at $-3$ on $B_i$. This is the remaining alternative for this
three-column criterion.

## Two observed columns suffice

We can also omit site $-3$ entirely. Keep the proposed white ticks
$W_i$ and black ticks $B_i=W_i+1$, and let $h_i=X_{-2}(W_i)$. The
following are equivalent for the single seed.

- The centre eventually follows the proposed clock.
- Eventually
  $X_{-2}(B_{i-1})=X_{-2}(W_i)=X_{+1}(W_i)=h_i$
  and the word $0100$ occurs arbitrarily late in $h$.
- The same equalities hold eventually and $h$ eventually has no
  adjacent ones.

For the second test **one occurrence of $0100$ entirely within the
paired tail is enough**. What follows is a local implication. The
singleton assumption enters the converse and the third test.

Necessity follows from the formulas above and the isolation of kicks.
If $0100$ stopped occurring, either the kicks would stop or all later
gaps between kicks would be two. In both cases $X_{-1}$ and the centre
would be eventually periodic, impossible on the seed.

### The four-sample anchor

Write a row at sites $-2,-1,0,1,2,3$ as $(U,w,c,e,p,z)$. Assume
the pair and link equalities above. Take

$$h_{i-1}=0,\qquad h_i=1,\qquad h_{i+1}=0.$$

On $W_i$ we know $U=e=1$. We claim that **unless the two hidden bits
$(w,c)$ are both white, $h_{i+2}$ has to be black**. We use the
following four updates, with a prime for the next tick only.

$$w'=U\oplus(w\lor c),\qquad c'=w\oplus(c\lor e),\qquad
e'=c\oplus(e\lor p),\qquad p'=e\oplus(p\lor z).$$

- **Hidden bits $10$.** At $B_i$ we get $c=0,e=1$. That gives
  $e=1$ at $W_{i+1}$, impossible.
- **Hidden bits $01$.** At $B_i$ we get $w=0,c=1,e=0$. To give
  $e=0$ at $W_{i+1}$ we need $p=1$ at $B_i$. In particular $p=z=0$
  at $W_i$. Reading further gives these rows. The last update of $w$
  uses $U(B_{i+1})=h_{i+2}$ after reading the last $e$.

| Tick | $U$ | $w$ | $c$ | $e$ | $p$ |
|---|---:|---:|---:|---:|---:|
| $B_i$ | 0 | 0 | 1 | 0 | 1 |
| $W_{i+1}$ | 0 | 1 | 1 | 0 | 1 |
| $B_{i+1}$ | $h_{i+2}$ | 1 | 0 | 0 | 1 |
| $W_{i+2}$ | 1 | 0 | 1 | 1 | 1 |

- **Hidden bits $11$.** First look back. At $B_{i-1}$, $U=1$ and
  the next $w=1$, forcing $w=c=0$ there. The next $c=1$ then
  requires $e=1$ there. At $W_{i-1}$ we had $U=e=0$. To produce
  $w=0,e=1$ we must have had $w=c=0,p=1$. This gives $p=1$ at
  $B_{i-1}$, so $p=0$ at $W_i$. Now $B_i$ has $w=c=e=0$, and
  $e=0$ at $W_{i+1}$ requires $p=0$ at $B_i$. Hence $z=1$ at
  $W_i$. This gives $z=1$ at $B_i$ as well, since its left parent
  is white and its middle parent is black. The rest is forced.

| Tick | $U$ | $w$ | $c$ | $e$ | $p$ |
|---|---:|---:|---:|---:|---:|
| $B_i$ | 0 | 0 | 0 | 0 | 0 |
| $W_{i+1}$ | 0 | 0 | 0 | 0 | 1 |
| $B_{i+1}$ | $h_{i+2}$ | 0 | 0 | 1 | 1 |
| $W_{i+2}$ | 1 | 1 | 1 | 1 | 0 |

Thus if $h_{i+2}=0$, only $00$ is possible at $W_i$. This is the
start required by the induction in the three-column test. From this
point on the pair and link equalities alone force the clock, even if
no restrictions on later words of $h$ were imposed in advance.

### If only isolation is known

On the seed, the pair equality and the impossibility of an eventually
constant column ensure arbitrarily late ones in $h$. With adjacent
ones forbidden, pick a late one and apply the same case split. In the
$01$ case, the first table gives another $01$ two samples later with
$p=1$, although the argument for $01$ requires $p=0$ at any isolated
one. In the $11$ case, the second table gives another isolated one
with hidden bits $11$ two samples later. Iterating gives both $w$
and $c$ eventually periodic with period four, forbidden by Jen. Thus
$00$ is the only case possible, proving the third test as well.

The two-column test leaves an orbit question. A proof that either the
pair and link equalities fail or adjacent ones occur arbitrarily late
for each candidate parity would settle the period-two case. The
implications here do not establish such recurrence.
