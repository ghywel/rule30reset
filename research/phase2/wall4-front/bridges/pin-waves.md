# Three extra pins beyond a run

**14 December 2026.** The table and even copies are **KERNEL CHECKED** in
[Pins.lean](Pins.lean). The wave deductions are **PROOF-SKETCH**.
A pin is a future cell whose value we can
certify from the current row. One useful place to look is just **outside** the
triangle determined by a constant run. The first three cells along its western
side have formulas valid at any depth. They also separate a newly born
correction wave from the error still visible in the predicted colour.

## A direct filter for a proposed row

At time zero let sites $L,\ldots,R$ have colour $c$, with black written as 1.
Take any positive $t$ with $2t\le R-L+1$. The familiar triangle gives white
at $L+t,\ldots,R-t$ because either uniform colour becomes white in one tick.
Read the three bits just west of the run, **nearest first**, and XOR each
with $c$ to get $A,B,C$. Put $p=t\bmod 2$, $q=p\oplus c$.

| Future site | Exact colour |
|---|---|
| $L+t-1$ | $A$ |
| $L+t-2$ | $B\oplus qA$ |
| $L+t-3$ | $C\oplus q(A\oplus B)\oplus pAB$ |

Thus a white run copies its three western neighbours exactly on **every even
tick** in range. On odd ticks its third pin is $C\oplus(A\lor B)$. If $A=1$
even the value of $B$ is dispensable there. At the other end, a black run
also pins $R-t+1$ white. The first update at $R$ is white regardless of
$R+1$, giving a white block $L+1,\ldots,R$ to propagate.

For example, take `10100000000` with $L=3$ and $R=10$. At tick 4 the
interior has shrunk to nothing, but sites 4 through 6 must still read
`101`. Reject any candidate disagreeing on these sites. A matching candidate
may still be wrong elsewhere. Overlapping tests of the same site count once.

**Derivation.** Write $U_j(s)=X_s(L+s-j)$. In the moving frame

$$U_j(s+1)=U_j(s)\oplus(U_{j-1}(s)\lor U_{j-2}(s)).$$

At $s=0$ the two inputs $U_0,U_{-1}$ equal $c$. From $s=1$ through $t-1$
both are zero by the run width. The first update gives the table with $p=1$.
Thereafter $U_1=A$, $U_2$ toggles by $A$, and $U_3$ toggles by
$A\lor U_2=A\lor B$. This proves all three entries.

**Longer jumps.** The same update with the two boundary bits fixed white
returns the first three coordinates after two ticks. If the first $k$
return after $P$, coordinate $k+1$ receives identical XOR increments in
each of two successive blocks of length $P$ and returns after $2P$.
So for $k\ge3$, $2^{k-2}$ is a sufficient period. For a white run at
$t$ divisible by that period, simply copy the first $k$ western bits to
their moving positions. For a black run at $t\equiv1$ modulo the period,
copy the one-tick result. The same run-width condition applies. These are
easy sufficient periods. [The wave calculation](../composition/sources/README.md)
gives stronger general bounds.

**Alternating blocks also work.** A checkerboard stays fixed in physical
coordinates. If the known block alternates, write $c=X_0(L)$ and
$u=X_0(L-1)$. The first western pin is $u\oplus p$ because the moving
boundary OR is always one. For the second pin, XOR $X_0(L-2)$ with
$p$ if $u\ne c$, or with $(\lfloor t/2\rfloor\bmod 2)\oplus cp$
if $u=c$. Indeed the two inputs to its OR toggle together, so the OR
either stays black or alternates starting at $c$.

## What the correction waves do

Return to the constant run. Compare the row to a uniform background $c$, with a separate impulse for
each changed bit as in [R162](../composition/README.md). On the three
western sites the only error made by adding the isolated responses is the
third entry's $pAB$. Yet a new correction is born there **every tick** if
$A=B=1$. At a preceding tick $s\ge1$, put $r=(s\bmod 2)\oplus c$. The
product of the damage bits one and two is $A(B\oplus rA)$. The contribution
internal to the first impulse is $rA$, leaving $AB$. At tick zero the two
bits are simply $A,B$. No
earlier birth can reach both positions. The moving third site copies
each new correction forward, so the accumulated errors cancel on even
ticks. This is the adjacent-pair parity in R162 with arbitrary additional
edits farther west.

## A limit on filtering from sparse pins alone

Now allow any fixed background $x$ and treat the initial flip mask $d$ as
unknown. Write $D_s$ for the actual damage and $B_t(i)$ for the single-site
birth indicator at position $i$ and tick $t\ge1$. For a function of $d$,
$\partial_a$ means XORing its values with mask bit $a$ set to 0 and to 1.
Set $a=i-t+1$, $b=a+1$. Then

$$\boxed{\partial_a B_t(i)=D_{t-1}(i+1),\qquad
              \partial_b\partial_a B_t(i)=1.}$$

Indeed the birth is $D_{t-1}(i)D_{t-1}(i+1)$ XOR the internal products
of individual waves. The first damage bit flips with $d_a$, its leftmost
ancestor. The second is independent of $d_a$ and flips with $d_b$. An
individual wave launched at $(j,s)$ must reach $i+1$ by tick $t-1$ to
contribute, so $j-s\ge b$. Its launch therefore cannot depend on $d_a$.
Here we use ordinary light cones for all earlier births, which follow
inductively from the same product rule. In particular the birth itself
depends only on mask bits from $a$ eastwards.

Consequently, fixing everything except $d_a,d_b$ leaves **one or three**
of the four choices giving a birth. Flipping $d_a$ changes the birth
precisely when the right product input is damaged. A zero there kills
this sensitivity, though an internal product can still give a birth.

There is an exact distinction between pinning a colour and pinning its
correction history. Pick any finite list of spacetime targets $(i,t)$
whose indices $i-t$ differ pairwise by at least three. At **each** target
we can prescribe both its physical colour and whether a correction is born.
Fix all mask bits outside the disjoint triples $i-t,a,b$ arbitrarily.
Work from east to west. Choose $d_a,d_b$ for the requested birth, then
choose $d_{i-t}$ for the requested colour by left permutivity. That last
choice leaves the birth unchanged. Later choices preserve both answers.

For births alone, spacing two suffices using only the pairs $a,b$.
With independent fair bits in these $n$ pairs, every requested word has
conditional probability between $4^{-n}$ and $(3/4)^n$. The bounds are
attained by disjoint adjacent products at tick 1. In particular every other
birth at a fixed site can be prescribed over an arbitrarily long finite
window. This freedom concerns **different possible initial edits**.
For one fully specified row and edit mask the tables above are deterministic.
There is no probability assumption about the single seed.
