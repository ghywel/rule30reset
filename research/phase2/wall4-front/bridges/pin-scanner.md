# Which guesses can survive the known cells?

The midpoint, western toggle and eastern gate are **KERNEL CHECKED** in
[Pins.lean](Pins.lean). [Links.lean](Links.lean) checks the white-gap chain,
including realization, the missing reading and the one-row form. The other
arguments are **PROOF-SKETCH**.
Start with an actual known row.
Suppose a cheap calculation has filled only part of a later row. Call that
later row $X$ and write `?` for the cells still missing. Use $0$ for white
and $1$ for black. A **pin** is a value we know, including one deduced from
other pins. Keep guesses separate.

## A skip that joins two expanding fronts

In $X$ take cells $a,b$ exactly $2h$ sites apart, $h\ge1$. Look at their
midpoint after $h$ more ticks, just as the two ends of its past cone meet
the endpoints. Nothing outside this interval matters.

| Interior between $a$ and $b$ | Midpoint after $h$ ticks |
|---|---|
| $2h-1$ whites | $a\oplus b$ |
| $2h-1$ blacks | $1\oplus a$ |

Flipping the far-left input of a Rule 30 cone always flips its output.
This follows by iterating $F(X)_i=X_{i-1}\oplus(X_i\lor X_{i+1})$.
For the white interior, first set $a=0$. The answer is then $b$, since a
single black at the right endpoint advances left one place per tick.
For a black interior, after one tick the smaller cone starts with
$1\oplus a$ and all other cells are white. Its leftmost bit reaches the
midpoint by the same left-input rule. Thus each entry in the table costs
one bit operation once the run and its endpoints are known.

## Two guesses that fail together

Suppose the partly filled row is

```text
site      0 1 2 3 4 5 6 7 8
X         ? 0 0 0 ? 0 0 0 ?
name      a       b       c
tick +2       p       q
```

The midpoint predictions must obey $p=a\oplus b$ and $q=b\oplus c$.
Eliminating the unseen $b$ gives $c=a\oplus p\oplus q$.

* If $a=1$, $p=0$ and $q=1$ are known, **pin $c=0$**.
* If $p,q$ are guesses and the known endpoints are $a=c=1$, reject
  $(p,q)=(0,1)$. Either guess alone is possible. The first requires
  $b=1$ and the second requires $b=0$.

One can put all four observations on tick $+2$. With four additional
whites immediately outside each end of $X$, the sites $-2,2,6,10$ then
read $a,p,q,c$ by the same table.

For a chain of $m$ white interiors of lengths $2h_j-1$, write $p_j$ for
each midpoint at its own tick $h_j$. Even when the heights differ,

$$a_0\oplus p_1\oplus\dots\oplus p_m\oplus a_m=0.$$

This is the **only** relation if every $a_j$ is free.
Choose $a_0$ and all $p_j$, then recover every endpoint in order.
Every proper subset of these $m+2$ readings admits every bit pattern.
Exactly half of the complete patterns fail. Identical heights and a white
margin of width $2h$ on each side put them all on the same future row.

This gives a cheap check on a candidate at arbitrarily large separation
and height. A known endpoint plus known midpoints pins all subsequent
endpoints by prefix XOR. With a fixed final endpoint a failed parity
requires at least one wrong prediction. In an isolated chain, changing
any one guess repairs it. If each guess has an edit cost, change the
cheapest. Extra restrictions elsewhere may rule out that repair.

## What other interiors can do

For any fixed interior $X(L+1),\dots,X(R-1)$ with $R-L=2h$, the same
midpoint has the form

$$p=a\oplus\gamma\oplus\lambda b,\qquad
\lambda=\prod_{t=0}^{h-1}\big(1\oplus X_t(R-1-t)\big).$$

Here $X_t=F^t X$ and $\gamma$ is the midpoint with both endpoints
white. After removing $a$ the output is a function of just one bit.
To affect the midpoint, a flip of $b$ must move west at every tick.
Its only route uses the right parent, which passes the flip precisely
when the centre parent is white. All those centre cells have cones
contained in the given interior. A single known black on that line
therefore removes $b$ entirely. An available reference calculation
with any pair of endpoints supplies $\gamma$ once $\lambda$ is
known. General interiors can still cost a full cone to evaluate.

## When there are few holes

Suppose the holes in $X$ are at least $2h$ sites apart. **Every cell
through tick $h$ is affine in the holes**, meaning a constant XOR a
subset of the unknown bits. A cone sees at most one hole, except at tick
$h$ when it can see two at its extreme ends. The endpoint identity above
handles that exception. The spacing is sharp in general. With two holes
at $0,2h-1$ in a white row, their fronts at tick $h-1$ put $a,b$ on
neighbouring sites $h-1,h$. The next value at $h-1$ uses $a\lor b$,
and its left parent is independent of $b$. The product $ab$ survives.
This is the [first interaction of two waves](../composition/README.md).

On a white background, compute just **one** single-seed triangle through
$h$. For every output, XOR its translated template entries multiplied
by the corresponding unknown bits. This is exact because the all-zero
choice gives white, the single-bit choices give the coefficients, and
there is no higher interaction through $h$. Each query uses at most
two entries. On a black background with the same spacing, the first
tick is the complemented row shifted one site east. Every OR has at
least one black input. Now apply the white-background calculation to
the remaining $h-1$ ticks.

More generally, suppose each queried cone contains at most $r\ge1$
holes. List the holes in spatial order. Each query's truth table uses a
consecutive block of them. Scan assignments left to right and check each
constraint when its last variable arrives. Keep only the previous $r-1$
bits, since earlier variables cannot occur with any new variable.
For $u$ holes and $p$ queries this costs $O((u+p)2^r)$ table lookups
once the local tables are available. With two holes per query only two
states are needed. For a minimum-edit prediction keep the least cost
for each state. Computing the tables can dominate on a general background.

## An exact check for scattered pins

Use the [diagonal scanner](edge.md) for a short band of future rows,
with $0\le t\le k$. It can read every fixed cell and candidate on every
row together. The following rules treat the remaining holes in $X$
as free. They enforce all Rule 30 updates above that cut.

**First check whether rejection is even possible.** For a query at
$(t,x)$ put $s=x-t$. Its value is $X(s)$ XOR a function of cells strictly
to the east. If the $p$ requested cells all have distinct $s$ and the
corresponding $X(s)$ are free, every joint reading is possible under the
bottom mask alone. Process $s$ from east to west, setting that one fresh
bit each time. With $u$ free cells in the union of the cones, each
assignment has exactly $2^{u-p}$ completions. Include any previously fixed
future readings among the $p$ before applying this test.

**Otherwise keep the shared histories.** Include every pin and query
and take the union of their bottom intervals $[x-t,x+t]$. Disjoint
components can be solved separately. For a component $[L,R]$, start at
$R$ with the all-white scanner state. White padding outside the component
cannot affect any requested value. Move $s$ from $R$ down to $L$.

1. From each surviving state choose $b_0=X(s)$ from the bottom mask.
   Both values are allowed at `?`.
2. A state stores $(c_t,a_t)$ for $t<k$, the colour and the OR of the
   pair starting at $s+t+1$ in row $t$. Compute
   $b_{t+1}=b_t\oplus a_t$ upwards, updating each pair to
   $(b_t,b_t\lor c_t)$. The emitted $b_t$ equals $X_t(s+t)$.
3. Drop the transition if any emitted cell conflicts with a fixed
   reading at this step. Keep every surviving successor.

Each path specifies one bottom completion and conversely, since each
step chooses exactly one new bottom bit. A final empty set rejects the
joint pattern. To fill the holes, retain transitions that can be reached
from the start and can reach some finish, using a second pass backwards.
A query is forced exactly when all such transitions at its step emit
the same colour. If there is no path, report a contradiction first.
For a scored predictor, keep pins hard and charge a transition for each
disagreement with a guess. A minimum-cost path finds the fewest weighted
changes consistent with the retained information.

For component width $w$ the direct implementation uses
$O(wk|D_k|)$ bit tests, with [the computed bound](edge.md#how-many-states)
$|D_k|=O(1.788^k)$. No work is needed in gaps between disjoint cones.
For a completely fixed base there is only one path, and scanning a wide,
deep cone can cost as much as ordinary evolution. The run formulas are
where the direct skips occur.

**Scope.** The original known row has just one future. Freeing a later
row's holes enlarges the set of possible histories. A contradiction
still rules out the guess, and a value common to every completion is
safe if all imposed pins are correct. A surviving guess need not occur
in the original evolution. A value forced only after adding guesses is
conditional on those guesses.
