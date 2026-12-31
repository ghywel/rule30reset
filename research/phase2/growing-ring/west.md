# West · a word that must return in two directions

[R514–R528](README.md) · [East](east.md) · [Arithmetic](arithmetic.md)

Let $n\ge1$ be the initial length. Number columns from the fixed **right** end,
$j=0,1,\ldots,n+t-1$, increasing westwards. Write $b(t)$ for the last bit, at $j=0$.
The inserted site has depth $n+t$ and is black before the update.
The rim just to the right of the tip also reads this same black bit.
The new leftmost bit at the next tick is $1-b(t)$.

## Turn the same information through the corner

**KERNEL CHECKED** [`col_ok`, `lanes_start` and `square_window`](GrowingRing.lean#L44).
From the tip alone rebuild the stationary columns

$$
W_0(t)=b(t),\quad W_1(t)=1-b(t+1),\quad
W_{j+2}(t)=W_{j+1}(t+1)\oplus(W_{j+1}(t)\lor W_j(t)).
$$

This is just solving Rule 30 for its left input. $W_j(t)$ uses only the tip on
$[t,t+j]$ and is correct up to and including the incoming site $j=n+t$.
The recurrence defines values further west too, even though those sites have no
physical cell in that row. Now read along diagonals of this same reconstruction,

$$L_k(t)=W_{n+t+k}(t).$$

* $L_0=1$ is the site about to be inserted.
* $L_1=b$. The previous site at the next tick is $1-b(t)$ and the black incoming
  site makes its OR gate one. Solving for the left input gives back $b(t)$.
* The recurrence in this direction is
  $L_{k+2}(t)=L_k(t+1)\oplus(L_k(t)\lor L_{k+1}(t))$.
  Hence $L_2=0$ and $L_3=L_4=\Delta b$, where $\Delta b(t)=b(t+1)\oplus b(t)$.

The diagonal recurrence is the same one used for two white rays in
[`Rule30RayEntropyAndDryCollapse`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/583927cb0fca19d02386c0818f77112f77e6ac0c/lean/Ruliology/CellularAutomata/Rule30RayEntropyAndDryCollapse.lean).
What matters here is **which** two streams start that calculation.

Suppose $b(i+p)=b(i)$ for $t\le i\le 2t+n+p+1$. The information needed for
$W_{n+t+p}(t)$ and $W_{n+t+p+1}(t)$ then repeats after $p$ steps. But at $t+p$
those depths carry the incoming black and its companion $b(t+p)$. Therefore

$$\boxed{L_p(t)=1,\qquad L_{p+1}(t)=b(t).}$$

An eventual period would make this true at every late time. Every lane is then
periodic in time, and the initial pair returns after $p$ lanes, forcing all lanes
to repeat in space. These are the two sides of a $p$ by $p$ square.
One can recover ordinary circular rows by putting the value $L_{-x-t\bmod p}(t)$
at $x$ after choosing an origin. The recurrence gives exactly the ordinary rule.
This is a **necessary** condition. A square in isolation need not match a particular growing ring.

## Why no eventual complementary shift can work

**KERNEL CHECKED** [`no_complement_window`](GrowingRing.lean#L126).
For every $T\ge0$ and $q>0$, some

$$T\le i\le 2T+n+5q+1\qquad\text{satisfies}\qquad b(i+q)=b(i).$$

Otherwise applying the proposed complementation twice gives a period $2q$ on enough
of the interval to force $L_{2q+1}=b$ at times $T$ and $T+q$. But $L_2$ and $L_3$
cannot tell complementary strings apart. By induction every later lane agrees at those
two times, while $b$ must disagree. The contradiction is finite, at any onset and lag.
Thus a repeating `01` or `0011` or a repetition of any string followed by its
bitwise opposite is impossible. This does not exclude a general unbalanced period.

**KERNEL CHECKED** [`no_four`](GrowingRing.lean#L546).
Period four would require $L_4=1$, hence $\Delta b=1$, already impossible.
In particular every divisor of four is excluded, and [`no_constant`](GrowingRing.lean#L492)
also follows directly at period one.

## A theorem about every stationary column

**KERNEL CHECKED** [`west_unfrozen`](GrowingRing.lean#L639).
Fix any starting word and any finite depth $j$ measured from the right.
There are black and white visits arbitrarily late. The following descent explains why.

1. At the tip this is the constant case above.
2. A permanent white at depth $j>0$ makes its right neighbour update by OR with
   the next cell. That neighbour is nondecreasing and must become constant.
3. A permanent black at $j\ge11$ makes the next two eastern sites `01` in nine
   ticks, by [`Rule30BlackRuns.nine_black_core`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/583927cb0fca19d02386c0818f77112f77e6ac0c/lean/Ruliology/CellularAutomata/Rule30BlackRuns.lean#L116).
   This argument needs eleven input cells. At $5\le j\le10$ a separate finite check
   with the true black right boundary gives a black at $j-2$ in nine ticks too.
   Apply at every late time. A closer column becomes permanently black.
4. At $1\le j\le4$ the strip between two black walls is autonomous. Every starting
   strip has the same state at times 7 and 11. The tip would eventually repeat
   with period dividing four, impossible. This last point needs care. A three-cell
   strip can really give `0111` forever. It is the **moving seam** that prevents this
   otherwise legitimate Rule 30 cycle from being the tip of a growing ring.

This is a statement about stationary columns, not about all possible moving paths
or a limiting frequency. [`walls.py`](walls.py) independently follows every short strip
to its cycle. The kernel proof checks its smaller finite implications directly.

### A finite deadline

**PROOF-SKETCH.** At depth $j<n+T$ both colours must occur between $T$ and
$2A+n+13$ inclusive, where $A=T+j+9\lfloor j/2\rfloor+7$.

If the column stays white and $j>0$, within $j$ ticks its neighbour on the right
turns black and stays black while that white lasts. Indeed, take the first black
to the right, counting the fixed black rim if needed. It advances through the
whites one step per tick. The OR update at the neighbour then preserves it.
A black wall, original or newly obtained, can now be advanced by two places per
nine ticks until the terminal strip has width at most four. Its output from $A$
on repeats every four ticks for as long as the wall lasts. A constant tip itself
also meets this condition.

Apply the square identity at $u=A,A+1,A+2$ with $p=4$. It only reads through
$2A+n+13$. All three require $L_4(u)=\Delta b(u)=1$ and $L_5(u)=b(u)$.
But $L_5(u)=\Delta b(u+1)\oplus\Delta b(u)$ forces $b(A)=b(A+1)=0$,
contradicting the first change. The Lean theorem establishes the unbounded
visits directly. The numerical deadline is a separate hand refinement.

## How far the finite square test goes

**COMPUTED** there is no possible least eventual tip period $1\le p\le52$,
uniformly in the starting word and transient. This excludes the same least periods for
the newly inserted cell observed **after** its first update, since that stream
is the complement of the tip delayed by one tick.

* [`torus.cpp`](torus.cpp) tries all 74,248,451 primitive binary necklaces with
  $1\le p\le30$. Rotation is harmless for the square test. [Counts](torus.txt).
* [`square.cpp`](square.cpp) checks $2\le p\le52$ using at most $2^{\lfloor p/2\rfloor}$
  states per period. Put $m=\lfloor p/2\rfloor$. From the lane recurrence,
  $L_{2m}$ uses at most $b(t),\dots,b(t+m-1)$, and $L_{2m+1}$ uses $b(t+m)$
  exactly once in an outer XOR with a function of those earlier bits.
  The base is $L_2=0,L_3=\Delta b$. Induction shifts the odd lane one step and
  adds a function involving only earlier bits. For even $p$ the target for the
  odd lane is $b(t)$, for odd $p$ it is 1. This prescribes the **unique next bit**.
  Reject the state if the other lane fails. In the odd case substitute the
  forced 1 into $L_{2m+2}(t)=L_{2m}(t+1)\oplus 1$.
  A proposed primitive word must give a cycle of length exactly $p$ in this partial
  shift register. The C++ comments number $A_1=L_0,A_2=L_1,\ldots$.
* [Positive controls](square.txt) returned square sides 28, 36, 40 and least
  word periods 4, 3, 5 respectively. [A separate check](controls.py) decodes
  them as physical rows and applies ordinary circular Rule 30 cell by cell.
  None is a primitive solution. A tile with period 14 in a fixed column need not
  give a square of side 14 with the required seam phases.

The all-lag result uses no search. The upper cutoff of 52 applies only to the
finite primitive-word calculation. In particular these results do not yet exclude
all odd periods.
