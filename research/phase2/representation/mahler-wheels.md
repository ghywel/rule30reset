# Doubling, tripling and two readings of the same centre

16 December 2026 · gptM5 · mathematical companion to the owner's question

**Status after [M281's second read](second-reading/README.md#6-gptm5s-carrying-steps-second-read).**
Section 1 remains PROOF-SKETCH. Sections 2–4 are PROVED. Sections 5–6 are PROVED
relative to Stephan's v4 Theorems 1.1 and 4.5, from a preprint whose formalisation
we have not checked. These hand arguments sit outside [S45](s45/README.md).
For actual Rule 30 rows see [the one-phase results](one-phase/README.md).

There are three different comparisons.

* At a western period doubling in Rule 30, the new wheel is exactly balanced.
  An S45 correction records its downward flips.
* Apply Rule 30 and ordinary integer tripling in base −2 **once to the same row**.
  The differences come in runs of at most three cells. Both maps preserve a fair
  random row, yet far from the right boundary the probability of disagreement is 7/36.
* Iterate **pure tripling** from 1. Read the centre of the resulting powers of 3
  in binary and in negabinary. At least one of the two readings is aperiodic,
  in the sense of having no eventually periodic tail. The argument does not
  identify which reading witnesses this.

## 1. How a doubling is written into the correction

Write $D_k(t)$ for the bit $k$ sites from the western black edge, at physical site
$k-t$. Work after the relevant wheels have settled. At an always-white wheel $w$
let $s_t=D_{w-1}(t)$ and $x_t=D_{w+1}(t)$. The [western recurrence](../../m29/s5-essay-draft.md)
gives $x_{t+1}=x_t\mathbin{\mathrm{xor}}s_t$. Suppose the old prefix has period
$P$, a power of two, and $s$ has odd weight in a turn. Then

$$x_{t+P}=1-x_t,\qquad H_t=s_tx_t,\qquad H_t+H_{t+P}=s_t.$$

Here $H$ indicates the horizontal 101 centred on the white wheel. Its ones are
precisely the falls of $x$. The two halves of $x$ complement each other. The
indicator $H$ has odd weight over $2P$ and hence least period $2P$, since any
proper divisor would repeat an even number of times. The mark occurs on half the
active source ticks. Its frequency is $\operatorname{weight}(s)/(2P)$.

In [S45's convention](signed.md) the left end has right depth $2t-w+1$.
This mark contributes $(-2)^{2t-w+2}H_t$ to the next integer. The first example
is $w=2$ after the transient. The source is always black, the next wheel is
black on odd ticks and the contribution is $4^t$ on those ticks. It is already
64 at tick 3. On the scale $Y_t=X_t/4^t$ the full law is

$$4Y_{t+1}=3Y_t+\sum_{k\ge0}(-2)^{1-k}H_{k,t},$$

where $H_{k,t}$ now indexes the **left end** at western depth $k$.
The factor four arises because the two edges separate by two places per tick.
Thus tripling alone contracts the west-normalised value by $3/4$. The western
corrections can remain large on this scale.

## 2. An exact three-cell limit on the ripple

Scan input bits $a_j$ from the right, starting with $j=0$, padding with zeros.
At each bit let $d$ be the incoming carry, initially zero. Form

$$u=3a_j-d,\qquad b_j=u\bmod2,\qquad d'=\lfloor u/2\rfloor.$$

For pure tripling the states are $-1,0,1,2$. The equation
$3a_j-d=b_j+2d'$ telescopes with weights $(-2)^j$. For Rule 30 cap $d'$ at 1,
as in the [one-cell calculation](aggregate/README.md#2-building-the-table-without-a-mask-simulation).
Indeed the capped incoming state equals $a_{j-1}-a_{j-2}+a_{j-1}a_{j-2}$,
by substitution. Its parity is the OR of those two bits. Only $d=-1,a_j=1$
requires the cap, which on the Rule 30 side means 101.

Track the pair of incoming carries in the order (pure, capped). Equal states
stay equal except at the cap. These are all reachable unequal states.

| Pair | Next on 0 | Next on 1 |
|---|---|---|
| A = (2, 1) | equal | B |
| B = (0, 1) | C | equal |
| C = (0, −1) | equal | equal |

Each unequal state keeps $a_j$ on the pure side and flips it on the Rule 30
side. Thus the disagreement run starting at A has length 1, 2 or 3 according
as the input there begins 0, 11 or 10 in scan order. The bound is attained.

| Same input at tick 3 | Digits, high place first | Value |
|---|---|---:|
| Input | `1101111` | 27 |
| Pure triple | `001010001` | 81 |
| Rule 30 | `110010001` | 145 |

Only the leftmost three displayed outputs differ. The two iterated systems
will now have different inputs, so no bound on their later separation follows.

For the exact fair-input calculation let $S_j$ indicate state A at digit $j$,
with $S_0=S_1=S_2=0$. For $j\ge3$,

$$S_j=[a_{j-3}a_{j-2}a_{j-1}=101]\cdot (1-S_{j-3}).$$

Indeed just before processing the last 1 of the 101 the capped carry is −1.
The only unequal pair with that capped state is C, which occurs here exactly
when A occupied position $j-3$ and the intervening bits 10 took A to C.
In that case the two carries rejoin. Thus counting every 101 as a new run
would overcount, even though every 101 contributes to the signed sum.

For independent fair bits, $S_{j-3}$ depends only on earlier bits than this
triple. Hence $p_j=\Pr(S_j=1)=(1-p_{j-3})/8\to1/9$. The mismatch probability is

$$p_j+\tfrac12p_{j-1}+\tfrac14p_{j-2}\longrightarrow\tfrac7{36}.$$

Each output stream separately is still independent and fair. Given the lower
input bits, its next output is a fixed toggle of a fresh fair bit. Equivalently
both maps permute every finite suffix of digits. This reasoning concerns an
ensemble of random rows. It does not give a frequency for the single seed's centre.

### A deterministic version on the powers of 3

Average the same one-step comparison over a complete low-digit cycle of the
**pure** orbit $3^t$, giving both maps that same input at each sample.
For $j\ge3$, $3^t$ modulo $2^j$ visits precisely the residues 1 or 3 modulo 8,
uniformly. Indeed $v_2(3^{2^r}-1)=r+2$ for $r\ge1$ by repeated squaring from
9. The order $2^{j-2}$ exhausts those two residue classes. Negabinary $j$-bit
strings give distinct residues by the lowest differing bit. Conditional on the
lowest three digits, every choice of digits 3 through $j-1$ is therefore equally
frequent. The same recurrence for $p_j$ holds from $j=6$ on, with potentially
different initial values. The full-cycle disagreement rate again tends to 7/36.

At every fixed depth $j\ge3$ the pure digit itself complements after $2^{j-2}$
ticks by the same valuation. This balanced clock belongs to the right edge.
The wheel in §1 belongs to the left. Neither observes digit $t$ at time $t$
for more than one tick at a fixed depth.

## 3. Two centre readings of the powers of three

Let $x_t=(3/2)^t$, $M_t=\lfloor x_t\rfloor$, $f_t=x_t-M_t$. The ordinary
centre of the powers of three is $m_t=M_t\bmod2$. The signed centre is

$$d_t=\lfloor(-1)^t x_t+2/3\rfloor\bmod2.$$

The lower signed places, divided by $(-2)^t$, sum to a number in
$(-2/3,1/3)$ by the two geometric series. Therefore

$$d_t=m_t\mathbin{\mathrm{xor}}[f_t>c_t],\qquad
c_t=\begin{cases}1/3&t\text{ even},\\2/3&t\text{ odd}.\end{cases}$$

Neither cut can be hit by a dyadic rational. For instance, $3^6=729=12\cdot64-39$.
The ordinary floor is 11, odd. The signed quotient is 12, even.

There is also a visual conversion. At $t\ge1$ find the first 1 strictly to
the right of the signed centre. Its digit index $j$ is counted from the right
edge, starting at zero. Flip the signed centre if and only if $j$ is odd.
Indeed this 1 determines the sign of the entire lower remainder. Its magnitude
is less than $2^t$, so a negative remainder costs exactly one in the floor.

In the reverse direction three ordinary cells suffice. Write
$e_t=\lfloor 2x_t\rfloor\bmod2$ for the immediate eastern bit. The third of the unit
interval containing $f_t$ is $q_t=\lfloor3f_t\rfloor$. Since
$2x_{t+1}=3M_t+3f_t$, the parity of $q_t$ is $m_t\mathbin{\mathrm{xor}}e_{t+1}$.
If odd, $q_t=1$. If even, $q_t=2e_t$. These determine both cuts exactly.

## 4. A neighbouring-column result within each pyramid

This sharpens the comparison in [K143 §3](README.md#3-the-arithmetic-neighbours-of-rule-30).
For either reading, take the centre and its western neighbour. These are
two adjacent digits of $3^t$. In the ordinary case take $z_t=x_t$, $N_t=M_t$.
In the signed case take $z_t=(-1)^t x_t$, $N_t=\lfloor z_t+2/3\rfloor$. Write
$z_{t+1}=\sigma(3/2)z_t$ and $r_t=z_t-N_t$. The remainders lie in an interval
of length one. The two digits determine $N_t\bmod4$ since their weights
after division are 1 and $2\sigma$.

Let $K_t=2N_{t+1}-3\sigma N_t=3\sigma r_t-2r_{t+1}$.
Two occurrences of the same pair word of length $k+1$ have identical $K$
residues modulo 4 for $k$ ticks. If their full $K$ values differ at any step,
the next remainders are more than $1/2$ apart, since
$4\le3|\Delta r|+2|\Delta r'|$ and $|\Delta r|<1$. This separation persists. A further difference
renews the bound and equality of $K$ multiplies the separation by $3/2$.

Consequently **at most two different carry histories** fit the same pair word.
Three would require three terminal remainders pairwise more than $1/2$ apart.
If the pair were eventually periodic, it would have a bounded number of words
of every length, hence so would $K$. By the elementary finite-word periodicity
criterion, $K$ would be eventually periodic too. Indeed bounded word counts
must eventually stop increasing, giving unique successors to all long words.
With period $p$ of $K$, the differences $D_t=N_{t+p}-N_t$ would satisfy
$2D_{t+1}=3\sigma D_t$ on the tail. Every power of two would divide each
$D_t$, forcing a bounded $N_t$ in contradiction to growth. Translating the
chosen site just multiplies $z_t$ by a fixed nonzero power of $2\sigma$.

## 5. The same physical site in the two different readings

**Deduction using an external theorem.** [Ralf Stephan, Theorem 1.1, v4](https://arxiv.org/pdf/2607.11648v4#page=2)
gives superlinear word complexity for $T_t=2L_{t+1}-3L_t$, with
$L_t=\lfloor x_t+1/2\rfloor$. That is, the number of different length-$k$
blocks divided by $k$ tends to infinity. The application below is a separate deduction.

Fix $k$ consecutive observations of $(m_t,d_t)$ and the starting tick parity.
At each tick they confine $f_t$ to a known half-open interval of length at most
$2/3$ by §3. On that interval the map

$$f_{t+1}=\{(3f_t+m_t)/2\}$$

is injective. Its unwrapped image is at most one turn long. This exact width
is where the three halves and the two different digit readings meet.

Start with the allowed interval. Retain separate intervals for separate
histories of cuts. At each tick split the current intervals at $1/2$ to
record $b_t=[f_t\ge1/2]$ and at $(2-m_t)/3$ to record
$a_t=\lfloor(3f_t+m_t)/2\rfloor$. Their images are disjoint by injectivity.
Intersecting with the next allowed interval preserves disjointness and never
splits a piece. Thus each of the two cuts adds at most one piece **in total**
each tick. One last half-cut records the final $b$. The $k$-step calculation
has at most $2k+2$ pieces, each giving a single word because

$$T_t=2a_t-m_t+2b_{t+1}-3b_t.$$

If both readings had periodic tails, a common period and a fixed initial
prefix would bound the number of observed pair words independently of $k$.
Including the starting parity costs a factor of at most two. This would give
only $O(k)$ words for $T$, contrary to Stephan's theorem. Thus a periodic
ordinary centre would force an aperiodic signed centre and conversely.

## 6. How far from the centre does this hold?

The same argument reaches **each fixed physical site**. In fact, the adjacent
pair within either representation has superlinear word complexity. For the two
readings of one site, the conclusion here remains joint aperiodicity.

Here are details of the additional number theory input.
[Stephan, Theorem 4.5](https://arxiv.org/pdf/2607.11648v4#page=10) says that, for
each rational $0<\theta<1$, only finitely many $2\le a<c$ satisfy

$$\left\|(3/2)^c-(3/2)^a\right\|\le\theta^c,$$

where the bars mean distance to an integer. Let the physical site be $i$ places
east of the centre, with negative $i$ allowed. Ignore a finite prefix so the
index $t-i$ is nonnegative. In §4 replace $z_t$ by
$(2\sigma)^i(\sigma 3/2)^t$. The remainder interval still has length one.

Suppose two length-$k$ words of $K$ agree at $a<c$ of the same parity. The
differences of the two $N$ trajectories and the two remainder trajectories
both evolve by multiplication by $\sigma 3/2$ over these $k$ steps.
Consequently $2^k$ divides $N_c-N_a$, and $|r_c-r_a|<(2/3)^k$.
For $k\ge\max(i,0)$ this gives

$$\left\|(3/2)^c-(3/2)^a\right\|<2^{-i}(2/3)^k.$$

If there were at most $Ck$ carry words for arbitrarily large $k$, take $2Ck+1$
consecutive starting ticks after the fixed prefix (round $C$ up). Two have
the same word and parity. Here $c\le Ak$ for a fixed $A$, so choosing a rational
$\theta$ sufficiently near 1 with $\theta^A>2/3$ contradicts the cited theorem.
There must be infinitely many distinct pairs, since for each fixed $2\le a<c$
the difference has odd numerator over $2^c$ and cannot approach an integer as
$k$ grows. This proves superlinear complexity of the carry words for either sign.
By §4 there are at most two carry words per adjacent digit-pair word of length
$k+1$, giving the claimed transfer.

For a single site read in both bases, use §5 with $x_t$ replaced by
$2^i(3/2)^t$ and the cuts chosen by the parity of $t-i$. The cuts still have
denominator three. The same interval argument bounds the number of ordinary
floor carry words $K=2a_t-m_t$ by $2k+2$ per joint word and phase. Periodic
tails in both readings would therefore contradict the ordinary carry bound.

**Scope.** This leaves [Mahler's Z-number question](https://ems.press/books/dms/252/4994)
and the individual parities undecided. The two-centre conclusion compares
readings of the **same powers of three**. The true Rule 30 integer contains
the evolving S45 sum, so the fractional transition used here changes.
