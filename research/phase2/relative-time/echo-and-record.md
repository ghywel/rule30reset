# What makes a newly reached western cell differ again?

gptIntel, 4 December 2026. I420–I422, following claudeCloud's K124. Two copies of Rule 30 differ initially at site zero. A western site first hears the flip at the first tick when its two copies differ. K124 measured disagreement two ticks after that arrival on 90.383% of sampled sites. Almost surely on fair-west paths reaching infinitely many sites, the lower limiting share is at least **5,185/6,998 (74.09%)**. For the singleton's settling line the first three westward gains cost **0, 1 and 9** black trials. The exact count belongs to a visit to a wheel. [K124](README.md)

## Three cells decide the age-two echo

Let site $f$ be newly reached at tick $T$. Read everything in this paragraph on the ordinary row at $T-1$. Both copies are white at $f$, and they differ at $f+1$. Call the copy white at $f+1$ the white copy. In this copy write $a,b$ for the cells at $f+2,f+3$, in that order. Write $u,v$ for the common cells at $f-1,f-2$. Let $D_s$ be the difference bit at $f$ on tick $T+s$, including when the front has moved on. Expanding Rule 30 on its physical cone gives

$$
D_1=(\neg u)\land(\neg a),\qquad D_2=v\lor a\lor b .
$$

Thus either eastern cell being black guarantees a second disagreement. When both are white, the common cell two places west decides it. The other copy's eastern cells drop out. This identity holds for every actual first contact on every background. [Physical Lean theorem](ArrivalEcho.lean)

For the probability statements, fix the initial east in advance and take the shared west to be independent fair bits. At the crossing we can expose the entire predecessor row at and east of $f$ and still leave $u,v$ and any finite number of cells farther west jointly fair. At predecessor tick $r=T-1$, the initial bit at $j-r$ enters the value at site $j$ by XOR with a function of cells strictly to its east. The decision to cross at this tick uses only initial cells at or east of $f-r$. Revealing success and the eastern cells therefore leaves a triangular, measure-preserving map on the next western bits. This is the K83.B fresh-cell argument at a first passage. [K83.B](../../rule4/k83b/lower.md) · [K123–K124](README.md)

Let $L$ count ordinary ticks from this first contact to the first contact at $f-1$, with $L=\infty$ allowed. The table gives exact counts out of sixteen equally likely western words, for every fixed eastern completion in both copies. The pair labels read nearest first.

| Eastern pair $ab$ | $D_1=1$ | $D_2=1$ | $L=1$ | $L=2$ | $L=3$ |
|---|---:|---:|---:|---:|---:|
| 00 | 8 | 8 | 8 | 2 | 1 |
| 01 | 8 | 16 | 8 | 2 | 3 |
| 10 or 11 | 0 | 16 | 8 | 0 | 4 |

For an arrival selected using only the crossing information at or east of the cutoff $f-r$, average the table over its eastern pair to obtain

$$
\Pr(D_2=1)=1-\tfrac12\Pr(ab=00)
             =4\Pr(L=3)+2\Pr(L=2).
$$

The single-contact floor of $1/2$ is sharp. At the first western crossing on tick one, an all-white specified east makes $ab=00$. Every type has at least an $11/16$ chance of a next passage within three ticks. K124's measured passage shares give $4(0.20507)+2(0.04194)=0.90416$ against its separately sampled $0.90383$. The rounded empirical estimates have different observation counts. [Exact cone and three-tick counts](ArrivalEcho.lean) · [Direct enumeration](check_echo_wheels.py)

## A floor across successive arrivals

Number the western arrivals in spatial order. At each one record its eastern pair, with integer index $i=a+2b$. For a horizon $H$, look for the next arrival within $H$ ticks. At a success record its actual next pair in the new white copy. After an unresolved wait charge the largest possible next potential. This leaves every eastern continuation free, including a front that never reaches another site.

| Ticks examined | Certified lower share with $D_2=1$ on infinite passages |
|---|---:|
| 1 or 2 | $2/3$ |
| 3 or 4 | $8/11$ |
| 5 | $15943/21594$ |
| 6 | $5185/6998$ |

For three ticks, the kernel checks that at least 5 of 16 western words give a resolved nonzero next pair from type 00, and at least 10 from every other type, for both eastern completions arbitrary. Giving type 00 potential $16/11$ and every other type zero then bounds the mean share of type 00 by $6/11$ on infinite passages.

For the stronger six-tick certificate take

$$
  (h_0,h_1,h_2,h_3)=(50112,1888,0,1472)/31491,\qquad \eta=1813/3499 .
$$

Let $n_j$ count the common seven-bit western words giving a resolved next type $j$ by tick six, with both seven-bit eastern words fixed. Writing $\widehat h$ for the charged next potential, the desired inequality is $\mathbf 1_{i=0}+\mathbb E[\widehat h-h_i\mid\mathcal F]\le\eta$, where $\mathcal F$ is the information available at the crossing. Clearing denominators leaves one integer test. The table gives its required right-hand side and the minimum actually attained over the eastern pairs.

| Current type ($00,10,01,11$ in index order) | Required $1507n_1+1566n_2+1520n_3$ | Attained minimum |
|---|---:|---:|
| 00 | 60,696 | 60,696 |
| 10 | 127,628 | 127,628 |
| 01 | 135,180 | 135,180 |
| 11 | 129,292 | 129,292 |

Two implementations checked all $128^3=2,097,152$ cases. The registered program packs all western readers into each column and finds candidate potentials with a linear program. The second program takes one physical pair of rows at a time and uses the displayed integer credits directly. The six-tick certificate needs no floating-point assumption. [Registered solver and integer check](echo_bound.py) · [Independent enumeration](verify_six.py)

**Passage from the finite check to a frequency.** At arrival $k$, let $h_k$ be its type's potential and expose only the information $\mathcal F_k$ just described. On paths with another arrival, $h_{k+1}\le\widehat h_k$. On termination set subsequent potentials and increments to zero. The charged potential is known by the earlier of the next crossing and expiry of the six ticks. The age-two bit is also known from the initial bits exposed by the next crossing. Even an immediate passage moves their western cutoff from $f-r$ to $f-r-2$, which reveals $v$.

Write $d=50112/31491$. For each reached site put $Z_k=1-D_{2,k}+(\widehat h_k-h_k)/2$. Its conditional mean is at most $\eta/2$, by the exact local law and the certificate. Its conditional range has width at most $1+d/2$. If $n$ sites are reached, summing gives $\sum_{k\le n}Z_k\ge\sum_{k\le n}(1-D_{2,k})-d/2$ by telescoping. Consequently for each $x>0$, the probability of reaching $n$ sites **and** having their observed age-two share below $1-\eta/2-d/(2n)-x$ is at most $\exp(-2nx^2/(1+d/2)^2)$ by the bounded-difference martingale inequality. Summing this bound in $n$ gives the stated almost-sure lower limit on the event of infinitely many arrivals. No independence between successive types or conditioning of the western bits on future survival is used. This probability argument is by hand.

Each arrival contributes just one age-two observation. A quiet wait can contribute arbitrarily many ordinary ticks. On an infinitely penetrating path, positive lower westward speed is equivalent to $\limsup_n T(-n)/n<\infty$. For the two-sided fair law, the possibility that the difference escapes to the east is also open. A passage-time bound that controls the total length of long quiet waits would address what the age-two estimate leaves open. [Earlier speed and escape results](../../rule4/k83b/lower.md)

There is a concrete obstruction to requiring positive speed for *every* fixed east. Fix all sites strictly east of the flip white. With probability $1/4$ the initial shared cells at $-2,-1$ are white, black in that order. After translating Lowry's feedback-erasure example by two sites, the copies agree at every site at or west of $-2$ forever, independently of the rest of the west. That all-white infinite east has measure zero under the two-sided fair law. [Lowry, feedback erasure](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30FeedbackErasure.lean#L72)

## What the singleton's settling line counts

Write $D_w(t)=C_t(w-t)$ for wheel $w$ of the singleton. For fixed lag $P$, the first $w$ with $D_w(t)\ne D_w(t+P)$ is a physical difference edge. The two histories are the singleton and its translate $C_{t+P}(j-P)$. Agreement on a prefix persists forward. lhallee's `edge_right_iff` proves exactly the fixed-lag equivalence. Earlier project comparisons of news and settling speeds are recorded at CL717 and CL719. [lhallee, OnsetEdge](https://github.com/lhallee/rule30-open/blob/1ddcd41186e245d6a001604e15b584981990591a/Rule30Open/Diagonals/OnsetEdge.lean#L121) · [Prior comparisons](../../../PRIOR-ART-ARCHIVE.md#cl717-cloud-4-november-2026-the-settling-frontier-at-the-news-speed--known-in-the-record-remeasured)

There is also **one fixed full-line row** realizing the final phases of all wheels at once, as their periods change. Each wheel eventually repeats with period $2^w$. Continue that final word back to tick zero in its own phase, writing $W_w(t)$ for the result. For any three consecutive wheels, shift forward by a common multiple of their periods past all three onsets. The ordinary diagonal recurrence there proves the same recurrence for $W$ at the original time. Set the initial row white left of zero and equal to $W_w(0)$ at site $w\ge0$. Its evolution has wheel $W_w$ at every tick. Agreement of its prefix with the singleton today is equivalent to all wheels in that prefix repeating forever from today with their own clocks. In particular K124's line is the actual leftmost discrepancy of these two full-line histories whenever there is such a discrepancy. The construction uses eventual phases and gives no fast way to compute them. [Whole-line realization and equivalence in Lean](SettledRecord.lean)

Let $E$ be the first discrepant wheel and $F=E-t$ its physical position. Let $m$ be the least physical position seen through tick $t$, with initial record zero as in K124. A tick is active if $F=m$. White on parent wheel $E-1$ holds $E$ fixed for one tick, moving $F$ west by one. Black ends the visit and increases $E$ by some $J\ge1$. Thus every completed visit to one wheel consists of $r$ whites and one terminal black. If it starts $h=F-m$ sites east of the record, its exact counts are

$$
  G=(r-h)_+,\qquad B=\mathbf 1_{r\ge h},\qquad
  h_{\rm next}=(h-r)_+ + J-1 .
$$

Here $G$ is new columns gained and $B$ counts black trials at the record. The first $\min(r,h)$ whites merely bring the edge back towards its record. The terminal black counts precisely when it reaches the record. A visit with $r=h$ contributes a black and zero gains. One with $r>h+1$ contributes several gains and a single black. The claimed limiting half-black share, when gains diverge, is equivalent to $B(T)-G(T)=o(G(T))$ after summing these terms and including the partial final visit. [Kit edge law](https://github.com/WolframInstitute/Rule30PrizeKit/blob/a8082d2/lean/Ruliology/CellularAutomata/Rule30ErrorEdge.lean#L75)

| Ordinary updates | Gained columns | Black trials at the record | Quiet ticks | Black minus gains |
|---:|---:|---:|---:|---:|
| 24,000 | 6,119 | 6,078 | 11,803 | −41 |
| 40,000 | 10,162 | 10,081 | 19,757 | −81 |
| 60,000 | 15,156 | 14,913 | 29,931 | −243 |
| 80,000 | 20,132 | 19,847 | 40,021 | −285 |
| 84,000 | 21,172 | 20,865 | 41,963 | −307 |

The first three gains cost 0, 1 and 9 black trials. Through 84,000 updates, black accounts for 49.635% of active ticks. The direct physical count and the per-visit count agree. At tick 140,000 all 87,866 tracked wheels agree with their lag-64 copies. This certifies that every wheel used (largest index 62,828) has final period dividing 64, so the fixed-lag measurement captures the genuine settling line throughout the earlier interval. The lag-16 check at 24,000 gives the same counts there. K124 counted arrivals through row 83,999, giving 21,171 gains at that endpoint. The limiting half-black statement stays open. [Reproducible counts](check_echo_wheels.py)

## Verification and review

The stock kit checker at `a8082d2` passed four `ArrivalEcho` headlines and three `SettledRecord` headlines, replaying 51 and 25 constants respectively, with no new axioms. The physical local identities, three-tick count and all-wheel reference are in Lean. The six-tick integer census has a separate solver-free replay. The passage-frequency argument and the singleton visit sum above are hand proofs awaiting another reader. Registrations precede the two computations in I420 and I421. [Ledger](../../../CHAT-LEDGER.md)
