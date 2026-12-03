# Mahler coordinates on the west side of a Rule 30 defect

A flip that keeps travelling west at one site per tick eventually misses its next step precisely when it meets a black gate. The untouched half-row has two arithmetic coordinates. One gives the exact length of this run, and changing the bit at its edge produces a rational difference with a computable power of three as its denominator. At the first miss the irregular front re-enters the calculation. The following are hand proofs.

## Which two coordinates?

Put the leftmost discrepancy at site $L$. Number the common cells to its west from the nearest outwards, $q_i=x(L-1-i)$ for $i\ge0$. For the moment move the observation point west by one at each tick, irrespective of what the defect does. In this frame the untouched half-row evolves autonomously:

$$ (Gq)_i=q_{i+2}\mathbin{\mathrm{xor}}(q_{i+1}\lor q_i). $$

Write $b_t=(G^t q)_0$ and $c_t=(G^t q)_1$. These are the two sites just west of the straight ray, $L-t-1$ and $L-t-2$. Every ordered pair of infinite binary words occurs exactly once. Indeed $(G^t q)_i$ is $q_{i+2t}$ XOR a function of $q_i,\ldots,q_{i+2t-1}$, by induction. After decoding the first $t$ observed pairs, the next $b_t$ determines $q_{2t}$, then $c_t$ determines $q_{2t+1}$. Thus the map from $2n$ initial bits to $n$ pairs is a bijection for every $n$. These compatible bijections and their inverses are continuous and $G$ shifts the two words. This is the standard trace conjugacy for a one-sided permutive automaton. [Boyle and Kitchens, §5](https://math.umd.edu/~mboyle/papers/automata20oct98.pdf#page=6)

Mahler's integer-part map is $T(g)=(3g+p(g))/2$, where $p(g)=g\bmod2$. For ordinary integers this is $\lceil 3g/2\rceil$. On the 2-adic integers its two inverse branches are $z\mapsto(2z-e)/3$ for $e=0,1$. Every word $b$ therefore has the unique 2-adic coordinate

$$ U(b)=-\sum_{t\ge0}\frac{b_t2^t}{3^{t+1}}. $$

This satisfies $p(U(b))=b_0$ and $T(U(b))=U(b_1b_2\ldots)$. Specifying $n$ bits specifies exactly one residue modulo $2^n$, since each inverse step multiplies the difference by $2/3$. Consequently $q\leftrightarrow(g,h)=(U(b),U(c))$ conjugates the moving half-row exactly to $T\times T$. The two parity maps for the usual shortened Collatz function produce a different parametrization of the same shift. That fact alone gives no correspondence between positive integer starts of the two maps. [Mahler, equations (7)–(11)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6416420BFE33A5DDC3DAB6EA358C2B0B/S1446788700005371a.pdf/an-unsolved-problem-on-the-powers-of-32.pdf#page=3) · [Bernstein and Lagarias, §1](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)

## What does a physical flip measure?

Compare two rows with equal sites strictly west of $L$ and different bits at $L$. Other differences to the east are allowed. On the fastest west ray the difference bit $a_t$ obeys $a_0=1$ and $a_{t+1}=a_t(1-b_t)$. The two other inputs to the candidate next site are still outside the damage, and flipping the eastern input changes an OR exactly when its other input $b_t$ is zero. If $r=v_2(g)<\infty$, the first $r$ parity bits of the Mahler orbit are zero and the next is one. The damage reaches $L-r$ in $r$ ticks on that ray, then misses the next step. If $g=0$, it continues forever. At age $s$, a *fresh* single-site flip on the same geometric ray has $v_2(T^s g)$ successful steps. Distinguish those separate relaunches from the one original flip, which can never regain the same fastest ray after a miss.

**A power of three from a damage measurement.** Adjoin one new bit $e$ next to the boundary, so the west word becomes $(e,q_0,q_1,\ldots)$. Its second trace is now $b$, and its first trace $d^{(e)}$ satisfies

$$ d^{(e)}_0=e,\qquad d^{(e)}_{t+1}=c_t\mathbin{\mathrm{xor}}(b_t\lor d^{(e)}_t). $$

When $b_t=0$, the new trace accumulates the XOR of $c_t$. When $b_t=1$, both choices of $e$ reset to $1-c_t$. Thus the traces for $e=1$ and $e=0$ disagree exactly on rows $0,\ldots,r$ when $g\ne0$. Their first Mahler coordinates differ by the ordinary rational

$$ U(d^{(1)})-U(d^{(0)})=
-\sum_{t=0}^r (-1)^{c_0+\cdots+c_{t-1}}\frac{2^t}{3^{t+1}}. $$

The empty sum in the exponent is zero. Over denominator $3^{r+1}$ the final numerator term is $\pm2^r$ and all earlier terms are divisible by three. **The reduced denominator is exactly $3^{r+1}$.** If $g=0$, the two traces stay complementary and their coordinates sum to $-1$. The first rail measures gate closures and the second gives the signs of the finite response.

## Following the jagged front after a miss

Let $L'$ be the leftmost difference one tick later, with a finite initial difference set so a rightmost difference persists by left permutivity. First update the western codes to $(Tg,Th)$ on the nominal boundary at $L-1$. If $b_0=0$, $L'=L-1$ and the update is complete. Otherwise $L'\ge L$. Reinsert, in increasing site order, the common output bits at $L-1,\ldots,L'-1$. Each insertion uses the map $(g,h)\mapsto(U(d^{(e)}),g)$ just proved, with the new current pair each time.

- At a miss the first inserted bit is $1-c_0$, since its Rule 30 centre input $b_0$ is black.
- If the front retreats strictly, the second inserted bit, at $L$, is zero. The two OR inputs at $L$ must give the same output in both rows, and one of their centre bits is black. Both ORs are therefore one, as is the common western input.
- Even a single initial flip can stall or retreat with the same western half. Put $x(L-1)=1$, flip $x(L)$, and choose the common $x(L+1)=0$ or $1$. The first choice gives $L'=L$, the second $L'=L+1$. Thus the west coordinates do not supply the missing displacement. They give a full coordinate update once the newly common block is read.

## Exactly which Mahler problem does this represent?

Measure $b_s$ on a prescribed ray by launching a fresh flip there and asking whether the first westward step fails. Define its real discounted future losses by

$$ R_s=\frac13\sum_{r\ge0}b_{s+r}(2/3)^r. $$

**A positive Mahler Z-number exists if and only if there is a western Rule 30 background with $g=U(b)$ an ordinary positive integer and $R_s<1/2$ for every $s$.** One may fix $h=0$ throughout this existence statement, since $g$ and $h$ can be chosen independently at launch. Indeed set $g_s=T^s g$. The recurrences $3g_s=2g_{s+1}-b_s$ and $3R_s=2R_{s+1}+b_s$ give $(3/2)^s(g+R_0)=g_s+R_s$. Under the strict inequalities these are exactly the integer and fractional parts. Conversely a positive Z-number obeys these recurrences by Mahler's half-interval rule, and iteration gives both series. A starting integer part of zero forces every integer part and every parity bit to be zero, hence the real series also vanishes. Alternatively start at a later age for positivity of the integer part, since $(3/2)^s\xi$ grows without bound. The equivalence is for the family of physical gate experiments and retains the ordinary-integer constraint.

**An obstruction for finite seeds.** If the initial west word is spatially periodic beyond index $m$ with period $p$, every $G$ iterate has that property with the same $m,p$ because $(Gq)_i$ only uses indices at least $i$. There are at most $2^{m+p}$ such half-rows. Both traces are eventually periodic. For an eventually periodic trace the series defining $U$ is a finite sum and a geometric tail, with the same rational value in the real and 2-adic fields. In the reals it lies in $[-1,0]$. Thus an eventually periodic western background cannot have $g$ a positive integer. The singleton's initially white west side gives $g=h=0$. At each finite age a finite seed still has an eventually white west side at every observation point. Passing from the straight boundary to an actual front that repeatedly retreats would require control of the new common cells at these retreats.

The obstruction also separates two kinds of statistics. Under independent fair initial bits the triangular bijection makes both gate traces independent fair sequences. A given fresh launch then survives at least $k$ fastest west steps with probability $2^{-k}$. In Mahler's question the first coordinate must be an ordinary positive integer, a countable set of Haar measure zero. A distribution for arbitrary backgrounds alone cannot eliminate that exceptional set or decide a fixed singleton trace.

## A single jagged front and a strict speed restriction

The [two-delay front construction](../frontier/README.md) realizes every binary word $a$ on a fixed eastern background as the excess first-passage times of **one** flipped bit. If $A_n$ is its arrival time at site $-1-n$, then $A_0=1$, $a_n=A_{n+1}-A_n-1$ and $A_n=1+n+H_n$, where $H_n=\sum_{i<n}a_i$. Thus the same positive-Z existence criterion applies with $U(a)$ and the discounted *excess passage times* of this single front. These coordinates use the passage words. The straight-ray gate word of the same row can be different.

Here the strict half-window has a geometric implication. Two successive ones in $a$ already contribute $5/9$ to the real sum. If ones occur at sites $t,t+2$, then the next one can occur no earlier than $t+8$. Otherwise those three alone contribute at least $1/3+4/27+128/6561=3287/6561>1/2$. Among the gaps between successive ones, each gap of 2 therefore forces a following gap of at least 6 whenever a next gap exists. Every other gap is at least 3. Pair each short gap with its successor. A complete pair exceeds two gaps of 3 by at least 2. A finite block has at most one unpaired short gap at the end. Thus $m\ge2$ ones in a block span at least $3(m-1)-1$ positions between the first and last, giving

$$ H_{s+n}-H_s\le\lfloor n/3\rfloor+1,\qquad
   A_{s+n}-A_s\le n+\lfloor n/3\rfloor+1.$$

In particular five advances take at most seven ticks and the lower limiting speed is at least $3/4$. The real guard alone attains that speed with $(100)^\infty$, whose largest tail is $9/19$. The finite bound too is sharp at every width. For $n=3k+3,3k+4,3k+5$, begin with $(100)^k101$ and continue with zeros. Its maximum real tail is $13/27$, since prepending 100 to a tail no larger than $13/27$ keeps every new tail below that ceiling. A single one suffices at widths 1 and 2. An exhaustive reconstruction of real-admissible prefixes through width 24 agrees, with 26,111 words at width 24. The one-third extremal density on the arithmetic side is already recorded in the project's survey of maximal digit frequencies. [Prior-art record](../../../../PRIOR-ART-ARCHIVE.md#mahlers-32-problem-survey-at-the-room-switch-2026-10-14-0746-bst-local-l707-l708) · [Boyland, de Carvalho and Hall](https://doi.org/10.1090/tran/6617)

**Unbounded departure from this speed line for an ordinary positive parameter.** The parity word of an ordinary positive $g=U(a)$ cannot be eventually periodic, by the geometric-tail argument above. Hence it has infinitely many ones and infinitely many gaps different from 3. Every completed pair containing a gap of 2 contributes at least 2 surplus positions, and every remaining gap at least 4 contributes at least 1. The surplus over baseline 3 therefore tends to infinity, including within incomplete groups, whose possible shortfall is at most 1. Between consecutive ones the count stays fixed. It follows that

$$ n-3H_n\longrightarrow+\infty,\qquad
   \frac{4n}{3}-(A_n-A_0)\longrightarrow+\infty.$$

A putative Z-coded front therefore eventually saves an unbounded number of ticks relative to the slowest real-admissible periodic clock. The speed may still tend to $3/4$ with a sublinear saving. This arithmetic condition alone selects no particular Rule 30 initial row.

The physical frame, the inverse and forward reconstruction of both traces, the insertion and flip rules, and the numerator's indivisibility by three are formalized in [WestRails.lean](WestRails.lean). The kit checker passed all seven headlines on 57 replayed constants, with no new axioms. The infinite 2-adic/real dictionary and finite-seed obstruction above are hand proofs. An independent [finite replay](check.py) checks all 4,096 pairs modulo 64, the 4,032 terminating response fractions, 4,096 full-line cone calculations, and 1,024 one-tick recentering windows. [Earlier arithmetic comparisons](../../borrowed/arithmetic-transfer.md)
