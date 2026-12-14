# When one solved cell forces the rest

**PROOF-SKETCH, pending a carrying read.** Let $X$ be a partly known
row and $Y$ its next tick. A probe supplies the actual value of a
previously unknown cell. A guess has the same implications only
*conditional* on its being right. As in [the pin scanner](pin-scanner.md),
black is 1, white is 0, and all known cells are imposed together.

There is a basic limit. If **either** answer at one fixed cell always
decides every target cell, there are at most two target patterns. Every
varying target equals that probe or its opposite. A genuinely nonlinear
cascade must depend on the answer, on where we probe, or both.

## One branch solves everything

Take $m\ge1$. On sites $0$ through $2m$ put $X(2j)=a_j$ and
$X(2j+1)=b_j$, with white immediately outside. The only child pins are

$$Y(2j+1)=0,\qquad 0\le j<m.$$

By Rule 30 this requires $a_j=b_j\lor a_{j+1}$. Thus $a_j$ is the OR
of $b_j,\ldots,b_{m-1},a_m$. These $m+1$ input bits are free. In
particular $a_0,\ldots,a_m$ form a run of ones followed by zeros,
allowing either run to be empty.

The **unseen child cells** $Y(0),Y(2),\ldots,Y(2m)$ have exactly the
following possibilities.

* If $Y(0)=0$ then $a_0=0$, since $Y(0)=a_0\lor b_0=a_0$.
  Every parent bit in the interval is forced white. So are all the
  remaining child cells in the interval.
* If $Y(0)=1$ then the remaining even child bits can be **anything**.
  Take all $a_j=1$. Each $Y(2j)$ for $1\le j\le m$ is then
  $1\oplus b_{j-1}$, freely selectable.

No two of those child cells are always equal or always opposite.
The all-white answer triggers an arbitrarily long cascade, but under
uniform sampling of compatible parents it has probability $2^{-(m+1)}$.
A test with a spectacular best case can have very little average value.

## Every solution can have a one-cell certificate

Use a different spacing. Put $m$ blocks $(a_j,b_j,0)$ in the parent
starting at site zero, followed by $(a_m,1)$, with white exterior.
Pin $Y(3j)=Y(3j+2)=1$ for $0\le j<m$.

For $m=2$, this leaves the following picture.

```text
site    −1  0  1  2  3  4  5  6  7  8
X        0  ?  ?  0  ?  ?  0  ?  1  0
Y        ?  1  ?  1  1  ?  1  1  ?  1
```

There are exactly **four** possible children. The white cell among the
four question marks can be at $-1,1,4$ or $7$. All three others must be
black. Finding the white at site 4, for example, fixes the entire child
and gives parent `10011001` on sites 0 through 7.

To prove the general case, expand the two child pins in each block.

$$a_j\lor b_j=1,\qquad b_j\oplus a_{j+1}=1.$$

Hence $b_j=1-a_{j+1}$ and $a_j\ge a_{j+1}$. Every choice of the
number $q$ of leading ones in $a_0,\ldots,a_m$ determines exactly
one parent. There are $N=m+2$ possibilities, $0\le q<N$.

In order from left to right, the unknown child cells are

$$Y(-1)=a_0,\qquad
Y(3j+1)=1\oplus a_j\oplus a_{j+1},\qquad
Y(3m+1)=1-a_m.$$

The extra black in the parent forces $Y(3m)=Y(3m+2)=1$.
Exactly the $q$-th unknown child, numbered from zero, is white.
Every other one is black. For $N\ge3$ no two of the unknown children
are always equal or always opposite. Yet **every** possible child has
one cell that identifies it completely.

## Which cell should we solve?

Assume each probe has the same cost. The goal is to determine the full
child, with access either to child cells alone or to both rows.

| Allowed probes | Least number fixed in advance | Least worst-case number chosen as we go |
|---|---:|---:|
| Child only | $N-1$ | $N-1$ |
| Parent and child | $N-1$ | $\lceil\log_2 N\rceil$ |

Each child probe asks whether $q$ equals one index. A black answer rules
out only one possible position. Even with adaptive choice, all the first
$N-1$ answers could be black.

Each parent probe instead compares $q$ with an index, since $a_j=1$
exactly when $q>j$. Split the remaining ordered choices as evenly as
possible. The first comparison pins at least $\lfloor N/2\rfloor$ children
on either answer. Continuing by binary search attains the information
bound of $\lceil\log_2 N\rceil$ probes. In contrast, $r$ comparisons
chosen in advance divide the ordered possibilities into at most $r+1$
classes. Another $s$ child probes add at most $s$ classes. Hence even a
mixed fixed set needs $r+s\ge N-1$, attained by reading all $a_j$.

These examples count information. They give no guarantee that the
best probe is cheap to compute on the original seed, or that any
specific mask occurs there. When deciding which cells to calculate
next, a useful distinction is how many alternatives each answer leaves,
as well as how many cells a lucky observation could settle.

## Choosing probes for arbitrary masks on triples

Here is a separate guarantee for any **one row** constrained by allowed
patterns on at most three consecutive sites, including individual pins.
It applies directly to such masks, even if they describe only an outer
approximation to a physical row.

First let a probe reveal two adjacent bits for one unit of cost. Use
known dummy neighbours outside the row. Let $C$ be the least worst-case
number of probes to identify a completion. Store a subproblem for each
interval $[l,r]$ and each setting of the two bits immediately before and
the two immediately after it. Reject infeasible subproblems. A unique
completion costs zero.

Choose a pair $j,j+1$ with $l-1\le j\le r$, respecting any known boundary
bit. For every possible answer $v$, the unknown parts on $[l,j-1]$ and
$[j+2,r]$ are independent. No triple can meet both. Take $v$ as the
new inner boundary at each side, omitting empty intervals. Check any
constraint now wholly specified and require each side to be feasible.
For a nonunique interval the exact cost is

$$C=\min_j\ \max_{v\ \mathrm{feasible}}
\left(1+C_{\rm left}(v)+C_{\rm right}(v)\right).$$

The costs add even if queries can be interleaved. Completing the two
sides in succession gives the upper bound. For the lower bound an
adversary answers each probe on its own side so that the remaining
optimal cost there drops by at most one. The other side is unchanged.
This follows directly from the definition of a worst-case optimum,
and no adjacent probe can touch both sides.

For a length-$n$ row the table takes $O(n^2)$ space and $O(n^3)$ time.
Each boundary has four settings and each split at most four answers.
Feasibility and uniqueness follow by counting completions capped at
two, using any one split, multiplying the side counts and summing over
answers.

For individual probes with optimum $D$, this gives $C\le D\le2C$.
A pair can simulate any single query, and two single queries suffice
for a pair. To improve the upper bound, try both orders within each
chosen pair. Charge for the first bit only when both colours are
possible, and the second only when both remain possible after the
first answer. Use these charges in place of 1 throughout the same
recursion. This still costs $O(n^3)$ and when the two bounds agree
the individual policy is optimal. If the masks involve at most two
consecutive sites, one known bit already splits the row and the same
argument gives the exact individual optimum directly.
