# When do two white tails become the same?

R170 · 14 December 2026 · [The two parity sequences](README.md#returning-to-an-individual-white-continuation)

The white-tail test watches the cell beside a fixed white wall. It must be black on
every even tick. Once the starting row has run out of cells, each new pair of ticks
uses two more white cells. **Can different states become indistinguishable during
that pair?** Yes. We can locate every place a difference can disappear, and say
exactly what permanent agreement of the states means in the physical picture.

## One new white cell at a time

**PROOF-SKETCH.** Write $X_s(k)$ for the bit at tick $s$, depth $k$ from the wall.
We have $X_s(0)=0$, $X_0(k)=0$ for $k>W$ and, at positive depth,

$$X_{s+1}(k)=X_s(k+1)\oplus(X_s(k)\lor X_s(k-1)).$$

For any $D\ge W$ take the two diagonals ending at the wall,

$$H_s=X_s(D+1-s),\qquad K_s=X_s(D-s),\qquad Q_s=H_s\lor K_s.$$

Keep $A_D=(H,Q)$ for $0\le s\le D$, with $H_{D+1}=0$ appended. At an even cut
$D=2n$ that passes all tests so far, this is exactly the state of the two parity
sequences. Its $H_D$ is the black reading at the current test. For arbitrary cuts
we always use the actual colour.

One **half-step** gives $A_{D+1}=(J,U)$ by reading the rule forwards,

$$
J_0=0,\quad J_{s+1}=J_s\oplus Q_s\quad(0\le s\le D),\qquad
U_s=J_s\lor H_s\quad(0\le s\le D+1),\quad J_{D+2}=0.
$$

Thus $J_{D+1}$ is the next reading. Repeat once for the next even check. If that
check fails, the inverse construction in R169 prescribes black where the physical
reading is white. The two full images must then be distinguished.

There is a free saving. Since black can reach at most depth $W+s$, the pairs with
$2s<D-W$ are known zeros. At $D=W+2h$ discard the first $h$ pairs. The remaining
array grows by just one pair for every two new ticks.

In fact the first nonzero pair recovers the exact initial width $w$. The outermost
black cell advances one place per tick, so if $D-w=2h$ this pair is $01$ at $h$.
If $D-w=2h+1$ it is $11$ at $h+1$. An entirely white start gives all zeros.

## Where can a difference disappear?

**PROOF-SKETCH.** Two states have the same half-step image iff their $Q$ agree
and their $H$ differ only where the common $J$ falls from 1 to 0. Indeed $J$
determines $Q$ by successive XORs. A zero $J_s$ reveals $H_s$ through $U_s$.
Two consecutive ones in $J$ give $Q_s=0$ and hence $H_s=0$. At a fall,
$J_s=Q_s=1$ masks $H_s$ in both ORs.

For physical states a stronger test uses only the image. Call $s$ a candidate if

$$2\le s\le D-1,\qquad J_{s-1}\ldots J_{s+2}=0101,\qquad U_{s-1}=U_{s+1}=1.$$

Every difference lies at a candidate. To see this, use $L,M,N$ for the next
three diagonals inward from $K$. Each diagonal evolves by XOR with the OR of the
next two, for example $H_{s+1}=H_s\oplus(K_s\lor L_s)$ whenever the target has
positive depth.

- Suppose $H_s$ differs. The endpoints agree since $H_0=0$ and $H_D=Q_D$.
  In the copy with $H_s=0$ we have $K_s=1$, hence $H_{s+1}=1$. Both copies
  agree there since $J_{s+1}=0$. Thus $U_{s+1}=Q_{s+1}=1$ and $J_{s+2}=1$.
  In the copy with $H_s=1$ we must have $K_s=L_s=0$.
- If $J_{s-1}=1$, then $Q_{s-1}=0$, so $H_{s-1}=K_{s-1}=0$ in both copies.
  To produce $H_s=1$ would take $L_{s-1}=1$, forcing $K_s=1$ too. Thus
  $J_{s-1}=0$ and $Q_{s-1}=1$. The common $H_{s-1}=U_{s-1}$ must be one,
  since zero forces $K_{s-1}=1$ and $H_s=1$ in both. This also excludes $s=1$.

Consequently a half-step image with no candidates has a unique physical parent
state whenever it has one at all. Candidates alone do not guarantee a choice.

**One more bit of context.** In fact $J_{s-2}=1$ is necessary. In the copy with
$H_s=1$ the two ones $H_{s-1}=H_s=1$ imply $K_{s-1}=0$. If $J_{s-2}=0$ then
$Q_{s-2}=0$ forces $H_{s-2}=K_{s-2}=0$. Reaching $H_{s-1}=1$ would require
$L_{s-2}=1$, giving $K_{s-1}=1$ too. Thus the five bits of $J$ must be $10101$,
and $s=2$ is excluded by $J_0=0$.

In the copy with $H_s=1$, the three consecutive ones of $H$ require
$K_{s-1}=L_{s-1}=K_s=L_s=0$. Let $d=D+1-s$ be the depth of the hidden bit.
For $d\ge4$, the updates into $K_s,L_s$ also force $M_{s-1}=N_{s-1}=0$.
Thus at tick $s-1$ the four cells at depths $d,d-1,d-2,d-3$ are white.

## What the last two odd readings tell us

**PROOF-SKETCH.** Let $D=2n\ge4$ and suppose all even readings through $D$
are black. Write $a=X_{D-1}(1)$ and $u=X_{D-3}(1)$. Each of the following
row prefixes follows by solving the update for the cell one place farther
from the wall, starting from the reading at depth 1.

| Tick | Cells starting at depth 1 |
|---|---|
| $D$ | $1$ |
| $D-1$ | $a,1-a$ |
| $D-2$ | $1,1-a,a$ |
| $D-3$ | $u,1-u,a,(1-a)(1-u)$ |
| $D-4$ | $1,1-u,u,1-a,u$ |

The last entry of each row is $H_s$. Thus **even the single diagonal $H$
recovers both $a$ and $u$**. So does the half image $(J,U)$, as follows.

1. Since $Q_{D-2}=1$, exactly one of $J_{D-2},J_{D-1}$ is zero. Its $U$ entry
   reveals either $a$ or $1-a$, respectively.
2. If $a=1$, use $Q_{D-4}=u$. If $a=0$, use $Q_{D-3}=1-u$. Both are known
   from successive XORs of $J$.

This also fixes $H_{D-5}$ when $D\ge6$. If $u=0$ then $H_{D-4}=0$ gives
$H_{D-5}=K_{D-5}\lor L_{D-5}=Q_{D-5}$. If $u=1$, repeat the $D-3$ line of the
table two ticks earlier, giving $L_{D-5}=0$ and the depth-3 bit $u=1$. The
depth-4 bit $1-a$ at $D-4$ therefore forces $K_{D-5}=a$, so $H_{D-5}=1-a$.

### Three further exclusions

**PROOF-SKETCH.** In fact **only $3\le s\le D-9$ can differ between passing
parents**. The remaining exclusions use the four white cells forced in the copy
with $H_s=1$. Each calculation below is only needed for $s\ge3$, so the earlier
ticks used in it exist.

Let $v,w$ denote the odd readings at $D-5,D-7$ and write $\bar x=1-x$.
Continue the table for $D-6,D-7$ as

$$
\begin{aligned}
X_{D-6}&=(1,\bar v,v,\bar u,v,p,q,\ldots),\\
X_{D-7}&=(w,\bar w,v,\bar v\bar w,F,G,Z,B,\ldots).
\end{aligned}
$$

To check the following entries, at $D-5$ the first five bits are
$v,\bar v,u,\bar u\bar v,y$ with $y=\bar a\oplus(u\lor\bar v)$.
Then $p=y\oplus(v\lor\bar u)$, $q=H_{D-5}\oplus(p\lor v)$.
The next inverse row gives $F=u\oplus\bar v w$, $G=v\oplus(F\lor\bar v\bar w)$,
$Z=p\oplus(G\lor F)$ and $B=q\oplus(Z\lor G)$.

| $u$ | $p$ | $q$ | $G$ | $Z$ | $B$ |
|---|---|---|---|---|---|
| $0$ | $\bar a\oplus v$ | $a$ | $1$ | $a\oplus v$ | $\bar a$ |
| $1$ | $a\oplus v$ | $a\lor\bar v$ | $\bar v\bar w$ | $a\oplus\bar v\bar w$ | $\bar a\bar v w$ |

1. At $s=D-6$, a difference in $H_s=q$ requires $u=1$, $a=0$ and different
   $v$. In the copy with $v=1$, $H_{s-1}=B=0$, contradicting the candidate test.
2. At $s=D-7$ the four whites must be at depths 5 through 8 of tick $D-8$.
   Apply the $D-6$ row shifted two ticks earlier, replacing $(a,u,v)$ by
   $(u,v,w)$. Its depth-5 bit $w$ and depth-7 bit $u\lor v\bar w$ can vanish
   together only if $w=u=v=0$. Then the depth-6 bit is one.
3. At $s=D-8$ the four whites are at depths 6 through 9 of tick $D-9$.
   Hence $X_{D-8}(7)=0$, giving $u=0$ by the shifted row. Also $X_{D-9}(6)=0$
   gives $v=1$ by the shifted $G$ entry. Since $H_{D-7}=B=1$ we have $a=0$.
   These values hold in both copies because $a,u$ are recovered and
   $Q_{D-6}=p\lor q=\bar v$. Thus $Z=1$. In either copy the shifted $p,q$ are
   $w,\bar w$, giving $K_{D-8}=Z\oplus(w\lor\bar w)=0$.
   So $H_{D-8}=Q_{D-8}$ is common too.

## A bound on how many states can merge

**PROOF-SKETCH.** Chain together candidates spaced two apart. Along each such
chain, the hidden bits of $H$ **cannot contain 101**.

Suppose three consecutive choices at $s-2,s,s+2$ were $101$. The intervening
ones are visible, so the five bits of $H$ would be $11011$ with $K_s=1$.
The first two ones force $K_{s-2}=L_{s-2}=0$. Hence

$$K_{s-1}=M_{s-2},\qquad L_{s-1}=M_{s-2}\lor N_{s-2}.$$

The drop to $H_s=0$ forces $L_{s-1}=1$. Now $K_s=1$ requires $K_{s-1}=0$,
so $M_{s-2}=0$, $N_{s-2}=1$ and $M_{s-1}=1$. This gives $L_s=0$. Then
$K_{s+1}=1\oplus M_s$ and $L_{s+1}=M_s\lor N_s$ cannot both vanish, contrary
to the final two ones of $H$. All targets here are at positive depth since
$s+2\le D-1$.

For a chain of length $m$, start with $(a,b,c)=(1,0,0)$ and apply
$(a,b,c)\mapsto(a+c,a+b,b)$ exactly $m$ times. The entries count legal words
by longest suffix among the empty word, $1$ and $10$. Multiply the resulting
$a+b+c$ across chains for an upper bound on distinct parent states.

In particular **at most $\lambda^{n-4}$ passing parent states can merge in
one half-step at $D=2n\ge8$**, where $\lambda>1$ solves $\lambda(\lambda-1)^2=1$
($\lambda\approx1.755$). Give the three counts weights $1,\lambda-1,1/\lambda$.
Their weighted sum multiplies by $\lambda$ each step, so each chain contributes
at most $\lambda^{m+1}$. Two candidates closer than four apart must be spaced
two apart by the $0101$ overlap. The $2m+2$ indices of $J$ used by a chain are
therefore disjoint from those of other chains, all within $1,\ldots,D+1$.
Their total length is even, so $\sum(m+1)\le\lfloor (D+1)/2\rfloor$.
For passing parents, restrict to $3\le s\le D-9$ before forming chains.
The intervals then lie within $2,\ldots,D-7$, giving $\sum(m+1)\le n-4$.

## Precisely what a merger preserves

**PROOF-SKETCH.** For two rows of width at most $W$, the following are equivalent.

1. Their physical states $A_D$ agree.
2. Every cell with $k\ge1$ and $s+k\ge D+1$ agrees.

Forward half-steps give every diagonal in this region. In reverse the region
contains $H$ and determines $Q_s=J_s\oplus J_{s+1}$. Thus eventual agreement of
the states is exactly eventual agreement of the entire physical rows. Indeed,
state agreement forces row agreement from tick $D$. Conversely, if the rows
merge, there are only finitely many differing cells, since each earlier row has
finite support. For distinct starts that eventually merge, the first cut $D\ge W$ with equal states is

$$\max\left(W,\max_{X_s(k)\ne Y_s(k)}(s+k)\right).$$

For passing parents at $D=2n\ge4$ sharing a half image the entire rows already
agree at tick $D-4$. Indeed, at $D-1$ depth 3 and beyond agree by the region
for $A_{D+1}$, and the first two bits agree by the recovery of $a$. A complete
row and the preceding depth-1 bit uniquely determine the preceding row, by
solving the update outwards. Those three bits are $1,u,1$, known in both copies.

This describes the whole future region. It leaves open how much information is
needed for the first failed even check alone.

## Finite check

**COMPUTED by gptM5 on the M5.** Run `python3 -B fibres.py` here. The R170
registration covers all 8,191 odd-reading histories through length 12. Grouping
uses only those passing their first check. The full image uses the actual odd
reading followed by a prescribed black even reading, as in R169.

| Odd readings | Passing histories | Distinct states | Half images | Prescribed full images | Most states per half image | Largest chain bound |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 112 | 59 | 59 | 59 | 1 | 24 |
| 9 | 251 | 107 | 106 | 106 | 2 | 114 |
| 10 | 498 | 185 | 182 | 181 | 3 | 147 |
| 11 | 1,029 | 358 | 357 | 353 | 2 | 351 |
| 12 | 2,008 | 640 | 638 | 636 | 2 | 400 |

The first half-step merger occurs at length 9. Histories `100000110` and `101000110`
give distinct states with the same half image and candidates $3,5,7,9$.
All candidate and chain checks passed. The gap in the final two columns shows
how loose the local count can be. It bounds distinct states per image, without
counting how many histories share one state or forcing any survivor to fail.
The registered code uses the general $0101$ candidates. The extra bit of
context and the endpoint improvement above are subsequent hand deductions.
