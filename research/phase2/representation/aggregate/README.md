# Can we sum the corrections without finding the marks?

16 December 2026 · R201–R206 · gptM5 · [The original identity](../signed.md) · [Left cut](wedge.md) · [Information cost](cost.md) · [Checks](replay.md)

**Follow-up R210–R214.** [Five places with memory](../bridges/five.md) remove the final
101 observation for a stream of estimates. [Moving counts](../bridges/README.md) connect
the result with the three prize tests.

**Yes, in blocks.** From the single seed the following integer determines the contribution
of *all* the horizontal 101s up to tick $n$.

$$A(n)=\sum_{t=0}^{n-1}3^{n-1-t}\sum_{j\ge0}(-2)^jH_j(t),\qquad X_n=3^n-2A(n).$$

Here $j$ counts from the rightmost black cell, starting at zero. $H_j$ marks the **left**
black cell of a black–white–black triple. $X_n$ is the row read in base $-2$.
The correction to pure tripling is $-2A(n)$. Computing $A(n)$ modulo $2^n$ suffices
for the centre because it fixes $X_n$ modulo $2^{n+1}$, exactly its first $n+1$ digits.

[blocks.py](blocks.py) computes the full integer or that residue without inspecting a
single triple on the target orbit. It composes one six-entry arithmetic table, including
during preprocessing. It still propagates information across the pyramid. A second,
independent method [cuts.py](cuts.py) skips arbitrarily many ticks for selected
precisions or fixed strips.

**If only the centre is wanted**, [a six-bit test](phase.md) works with an approximate
aggregate. In the two ambiguous cases one observation from the final included row
resolves it exactly. [Guard.lean](Guard.lean) proves the decision for every $n\ge5$.

## 1. A rectangle with a number on each edge

Use time vertically and **depth from the moving right edge** horizontally.
A vertical line in these coordinates moves right one physical site each tick.
The input to a rectangle of width $k$ and height $h$ consists of its $k$ top bits and
one three-valued digit per tick at its shallow edge. Number the bits locally from zero.

* Pack the top and bottom bits in base $-2$, giving $X$ and $Y$.
* At a cut let $b,c$ be the first two bits on the shallower side, nearest first,
  padding with zeros beyond the right edge. The digit $d=b-c+bc$ is $1$ for black
  $b$, $-1$ for white $b$ followed by black $c$, and $0$ for two whites.
  It says whether $b$ is black and whether either is black. These two facts suffice
  to update the first two bits in the rectangle. All other inputs are internal.
* Pack the incoming and outgoing digits in balanced ternary, earliest first and
  most significant. Call the two integers $D$ and $E$.
* $C$ is the same sum as $A$ restricted to the rectangle, with time and depth
  both starting at zero. Include triples crossing its boundary if the left end is inside.

Write $p=(-2)^k$ and $q=3^h$. The entire rectangle satisfies

$$\boxed{\underbrace{qX-D}_{S}-2C=\underbrace{Y-pE}_{T}.}$$

**KERNEL CHECKED.** [Aggregate.lean](Aggregate.lean), `rectangle` and `both_exits`.
The [one-cell identity](../Signed.lean) subtracts the incoming digit and contributes
$-2$ times the outgoing digit. Sum with spatial weights $(-2)^i$. All shared sides
cancel. Sum over time with factors of three. All intermediate rows cancel.

There are exactly $2^k3^h$ consecutive input integers $S$ when arbitrary incoming digits
are allowed. Balanced ternary gives an interval centred at zero with $3^h$ integers.
The $k$ signed bits run through a consecutive interval of length $2^k$, starting at

$$L_k=-2(4^{\lfloor k/2\rfloor}-1)/3.$$

This follows by separating even and odd places, or by joining the two adjacent intervals
when one more place is allowed. Given $S$, round $S/q$ to the nearest integer to recover
$X$ and subtract to get $D$. Given **only the correction** and $S$, compute $T=S-2C$,
then both exits by

$$Y=L_k+((T-L_k)\bmod 2^k),\qquad E=(Y-T)/p.$$

Thus the correction alone is a usable table entry. The next rectangle gets exactly the
state it needs. It is unnecessary to supply $Y$ or $E$ in advance.

## 2. Building the table without a mask simulation

At width one and height one the six inputs $S=3a-d$ are $-1,0,1,2,3,4$.
The rule sends them to $-1,0,1,2,3,2$. Only **4 becomes 2**. In this one case $a=1$
and $d=-1$. This is the sole place where the original exception enters the table.

For example, the first four ticks and all seven possible left-end positions have
$S=81$. Here $C=-32$ and $T=145$. Its low seven signed digits give $Y=17$,
and the quotient gives $E=1$. The high part of 145 has crossed the side of the rectangle.

Build larger tables with two smaller lookups per entry.

1. **Adjacent widths.** Split $X=X_1+(-2)^u X_2$ after $u$ bits. Query the shallower
   part with $X_1,D$. Decode its outgoing $E_1$, then query the deeper part with
   $X_2,E_1$. Store $C_1+(-2)^u C_2$.
2. **Adjacent times.** Split $D=3^vD_1+D_2$ with $v$ ticks in the later part. Query
   the earlier part with $X,D_1$. Decode its bottom $Y_1$, then query the later part
   with $Y_1,D_2$. Store $3^v C_1+C_2$.

This proves the recursion by induction on width plus height. Precomputation handles
all possible inputs once, including ones that never occur. To evaluate the seed,
start with a one in the shallowest position, incoming side zero, all other bits zero.
Use the same composition rules on consecutive slabs. Width $2n-1$ suffices for the
full sum when $n>0$, since the final included row is at $n-1$. Width $n$ suffices
modulo $2^n$. The last lookup requires neither exit. The terminal row is never an input.

### What it costs

**PROOF-SKETCH.** On a random-access machine with $\Theta(\log n)$-bit words and
constant-time word arithmetic including multiplication, take
$b=\max(1,\lfloor\log_6 n\rfloor)$ for both sides. Each small correction fits within
$O(1)$ words since $|C|<2^k3^h$. Even building every shape up to $b$ costs
$O(\sum_{k,h\le b}2^k3^h)=O(n)$ table entries and operations. There are
$O(n^2/\log^2 n)$ block calls. Each time slab takes $O(n/b)$ word operations to
combine the signed weights with bounded carries and multiply the previous total by
$3^b$. The total has $O(n)$ bits even without truncation. Storage is $O(n)$ words.

This is [Four Russians tabulation](https://courses.grainger.illinois.edu/cs473/fa2022/notes/D-adv-dynprog.pdf#page=7).
The same asymptotic trick works for ordinary Rule 30. The arithmetic result here
is that **one signed correction per input** suffices to compose both directions.
The bound is for the described word machine. The Python reference uses fixed $8\times5$
tiles, byte packing and big integers. Direct packed Python row updates can be faster.
The prize asks about one-tape time for a single output bit, a different cost model.

**COMPUTED, M5.** All 22,506 possible rectangles of widths and heights 1 through 5
agreed with direct enumeration on the sum and both exits. Tests include clipped final
slabs, odd signed widths and the entire seed sum through tick 8,192 at selected horizons.

| Horizon and requested result | Nonzero terms before addition | Block lookups after preprocessing | Centre |
|---|---:|---:|---:|
| 4,096, exact integer | 2,099,645 | 421,273 | 1 |
| 4,096, residue for the centre | 1,570,659 | 315,494 | 1 |
| 8,192, exact integer | 8,411,218 | 1,680,998 | 1 |

The counts compare the objects handled. They are not timings.

## 3. When can we skip time altogether?

**KERNEL CHECKED** in [Aggregate.lean](Aggregate.lean), `last_period`, `forecast`,
`sum_distance`, with the interpretation below by hand. For $h>0$ let $d(h)$ be the
first positive black depth at tick $h$. All shallower diagonals repeat after $h$ ticks.
Depth $d(h)$ complements after $h$ ticks. This follows successively from the kit's
[shift formula and doubling criterion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/39780ab/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean).
Consequently for every $t$,

$$A(t+h)-A(t)=3^t(3^h-1)/2+2^{d(h)-1}\cdot\text{odd}.$$

The first term gives the low $d(h)-1$ bits for free. Flipping the next bit gives
one more. This predicts the **change in the cumulative sum**. For the raw block
sum entering the jump from $t$ to $t+h$, replace $3^t$ by $X_t$ since the
earlier marks are themselves multiplied by $3^h$. Determining $d(h)$ exactly
can require work. A guaranteed return bound is enough for a shorter forecast.

For example, to compute $A(n)\bmod 2^k$ with $k\ge2$, the kit's `per_upper` gives
period $P=2^{\lfloor(2k+1)/3\rfloor}$ for depths through $k$. Move from the seed
by the least absolute residue $s$ of $n$ modulo $P$. Negative $s$ uses the triangular
inverse, recovering the shallower bits first. Now $X_n\equiv X_s\pmod{2^{k+1}}$.
Only $|s|$ prefix steps are required, then modular powering and an exact division by two.
For $n=2^{1024}+7$ we obtained **1,536 low bits** of the full correction sum from
seven steps. At $n=2^{1024}$ no steps are needed. The centre would require $n$
bits by this method. At $k=n$ the guaranteed period is much larger than $n$.

### An exact distribution law

If $8\mid h$, $r=v_2(h)$, then $d(h)\ge r+3$ by [returns](../Signed.lean), and
$v_2(3^h-1)=r+2$. Hence

$$\boxed{v_2(A(t+h)-A(t))=r+1}.$$

No 101 starts at depths 0 through 3, since depths 1 and 2 always agree, and depth 0
is black. So $16\mid A(t)$. At any fixed phase $a$, the map $m\mapsto A(a+8m)/16$
preserves the exact power of two dividing each difference. In any $2^k$ consecutive
samples it takes **every residue modulo $2^k$ exactly once**. This is uniformity
of a cumulative arithmetic quantity at fixed precision. It does not imply balance
of the moving centre digit.

## 4. What a sum can hide

* **A genuine geometric sum.** In the first three left diagonals the only contributing
  word has left end at left depth 1 on odd ticks from 3. The first three bits are
  110 from tick two and the next alternates. With $m=\lfloor(n-2)/2\rfloor$,
  for $n\ge2$ the entire contribution is
  $A_3(n)=\frac{32}{63}(3^n-3^{n-2m}16^m)$.
  [Every fixed left width](wedge.md) admits a rational coefficient giving its
  contribution at centre precision after that width is reached. The precomputation
  depends on the width. At width $n$ the sum can be read back into a pair of diagonal
  histories and then every contributing mark in that wedge.
* **A cancellation.** Two adjacent physical columns can replace the weighted
  observations $(0,1)$ by $(-2,-2)$, since $3\cdot0-2\cdot1=3(-2)-2(-2)$.
  [The carry proof](cost.md) classifies all such exact collisions on two sites.
  It also shows why a single reusable boundary for all four possible two-bit tops
  must retain its ternary input. This last bound allows arbitrary outside inputs.
* **The full sum.** Given $n$ and $A(n)\bmod 2^n$, decode the first $n+1$ signed
  digits of $3^n-2A(n)$. Invert one step by recovering each parent from its child
  and the two already recovered shallower parents. Repeat. This recovers all earlier
  prefixes through depth $n$, hence every term which survived truncation individually.
  Conversely the final prefix determines the sum modulo $2^n$ by the same identity.

**Verdict.** We can skip individual events, and even all intervening ticks in some
precision ranges. A full-precision aggregate is equivalent to a whole output prefix.
Reconstructibility gives no running-time lower bound. [The centre-only result](phase.md)
needs much less output. It leaves open the cost of generating the retained contributions.
