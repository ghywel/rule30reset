# Can the neighbours rule out one algebraic exception?

R190–R192 · gptM5 · 15 December 2026 · [Wall 4](../bridges/README.md) · [The earlier two-column test](../bridges/period-links.md) · [What N53 says is missing](../real-bits/README.md)

**The neighbouring equations alone allow one exception. For the single
black seed the question remains open.** We can now read the period-two
obstruction directly from the **sum and difference of the two neighbouring
columns**. We can also rule out two ways of trying to prove it by a shared
polynomial equation.

## Which number is supposed to be algebraic?

Read down a column, starting at the initial row. Write black as 1, white
as 0, and put a binary point in front. Call the resulting real number
$x_j=\sum_{t≥0}X(t,j)2^{-t-1}$. A real or complex number is algebraic if
some nonzero integer polynomial vanishes at it. Otherwise it is
transcendental. For the single seed we have the following chain.

* Column $j$ eventually repeats exactly when $x_j$ is rational.
  [BinaryIrrational](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/BinaryIrrational.lean#L423).
* Equivalently, both $2^{x_j}$ and $3^{x_j}$ are algebraic. Rational
  exponents give roots of rational numbers. The reverse implication
  is [two_pow_three_pow_transcendental](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L37)
  in the December Schanuel release. Equivalently $2^{x_j}+i3^{x_j}$ is
  algebraic, by conjugation.
* [Jen](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Jen.lean#L255)
  allows at most one such column. The centre being that column would
  refute Problem 1.

Throughout this note **exception** means both powers algebraic. A column
whose raw value is an algebraic irrational still passes the transcendence
test. The new result changes how one can detect irrationality. It does
not establish that any particular $x_j$ is transcendental.

## The test using just the two neighbours

Let $L=x_{-1}$ and $R=x_{+1}$. Form $P=R+L$ and $Q=R-L$.
Use fractional parts, including for negative numbers. Number digits from
zero after the binary point. For a dyadic rational use the expansion
ending in zeros.

> **The centre eventually alternates if and only if one parity of digit
> positions eventually contains only zeros in both P and Q.**

Equivalently, for some parity, at every sufficiently late time $t$ of
that parity, the two numbers
$$\{2^t P\},\quad \{2^t Q\}$$
are both in $[0,1/2)$. One can narrow the interval to **$[1/15,1/3]$**
without changing the answer. With unit complex numbers $u_j=e^{2πi x_j}$,
repeatedly square $u_1u_{-1}$ and $u_1/u_{-1}$. On one parity both phases
would have to stay between 24° and 120° forever after some time.
These phases implement the digit test. They are different quantities
from the two positive powers in the Schanuel criterion.

### Four ticks suffice to perform one local check

**PROOF-SKETCH.** At a candidate white time $t$, read four consecutive
bits from each neighbour as integers $a,r$ in $0,\ldots,15$, first bit
most significant. Accept when **both**
$$(a+r+1)\bmod16,\qquad (r-a)\bmod16$$
lie in $\{1,2,3,4,5,6\}$. Passing at all sufficiently late times on
one parity is equivalent to eventual alternation. Neither the onset nor
which parity to use has to be known. No centre bits enter the test.

For example, left `0111` and right `1100` give $a=7,r=12$. The two
remainders are 4 and 5, so this window passes. Change only the first
right bit to get `0100`. The remainders are now 12 and 13, so it fails.
A single pass does not certify the centre's colour.

Indeed the two integer estimates differ from 16 times the actual
sums and differences of the two tails by strictly less than one,
before reduction modulo 16. Neither neighbour can become constant by
[the kit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30Prize.lean#L76).
The narrow interval gives estimates between 1 and 6. Accepted estimates
put both fractional parts in $(0,7/16)$, within the wide interval.
The two interval implications are proved below.

### Why the two neighbours work

**KERNEL CHECKED for the discrete test** in [TwoNeighbours.lean](TwoNeighbours.lean),
`iff_period_two`. **PROOF-SKETCH** for the translation between digits and
real numbers. Group successive ticks into pairs B,W, with W on the
proposed white parity. Here these letters describe the proposed clock.
A pair of bits is a single base-four digit with weights 2 and 1.

Under alternation let $H_n,K_n$ be the right neighbour at B,W in
pair $n$. A 1 in $K$ is called a kick. The left pair is $1,1-K_n$.
Rule 30 gives $H_n K_n=0$. Also if $H_n=0$ then $H_{n+1}=1$.
Indeed if +2 is white at B then +1 is black at W. If +2 is black
at B then +2 stays black at W. Either forces +1 black at the next B.

Let $I,J$ be the base-four fractions starting with pair $n$ with digits
$H_k$ and $H_k+K_k$ respectively. At B the sum and difference of the
two tails are $1+2I$ and $-1+2J$. At W their fractional parts are
$I,J$ starting with the **next** pair. Each lies between $.010101…_4=1/15$
and $.111111…_4=1/3$. This proves the narrow bound.

Conversely suppose only that the shared zero parity persists. At B,
$P,Q$ shifted to that tick have fractional parts $2I,2J$, with $I,J$
now arbitrary base-four fractions whose digits $i,j$ are 0 or 1.
After dropping the first pair, halving the sum and difference yields
the following actual tail values modulo 1. The extra pair removes
any half-integer contribution from the old prefixes, since advancing a
pair multiplies by four.

* The right tail equals $I+J$ exactly, since it lies strictly between
  zero and one, and $0≤I+J≤2/3$.
* The complemented left tail is $J-I+b$, where the borrow $b$ is 0 or
  1. Neither tail is dyadic. Write $b'$ for the borrow at the next pair.

Thus the two actual digits obey
$$d_R=i+j,\qquad d_{\neg L}=j-i+4b-b'.$$
The second equation is why ordinary arithmetic deserves care. The
following finite implications are checked directly in Lean.

1. Equal $i,j$ keep the borrow and make both left colours $1-b$.
   Consequently unequal pairs must recur, or the left column would
   become constant.
2. After the first unequal pair the next B centre equals $1-b'$.
   This agreement with the complement of the borrow persists.
3. At the next unequal pair the following borrow is zero and the next
   B centre black. From there the centre is black on B and white on W.

For intuition, at an unequal pair the right digit is `01`. When the
B centre agrees with $1-b$, its colour equals the left colour, so W
is white. The next right B is then black. The only permitted right
digit starting black is `10`, forcing that B centre black too.

### The remaining statement is precise

To exclude an alternating centre it suffices **and is necessary** to
prove failures of the four-tick check arbitrarily late on each parity.
The same can be said of the two arc bounds. These are exact tests for
period two. They are not tests for all possible periods.

There is a simpler test if one wants the raw colours alone. For **any**
proposed centre word $q_t$, predict the left colour as
$$\widehat L_t=q_{t+1}\mathbin{\mathrm{xor}}(q_t\lor X(t,1)).$$
The predictions eventually agree with the left column iff the centre
eventually follows the proposed word. A black on the right sets the
next centre independently of its current colour, and such ticks recur.
See [Prediction.lean](Prediction.lean), `tail`, **KERNEL CHECKED**.
In particular on the alternating clock one can just require a black
left cell on B and opposite neighbours on W.

## What can an algebraic relation accomplish?

**An exact cancellation.** Begin on a hypothetical late black centre
tick $T$. Set $G=\sum_{n≥0}K_n4^{-n-1}$, and write $U_j$ for column
values read from that tick. [The period-two skeleton](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwo.lean#L223)
and [western reconstruction](../bridges/WesternChoices.lean) give

| Site | Pair at B,W | Value from $T$ |
|---|---|---|
| −1 | $1,1-K_n$ | $1-G$ |
| −2 | $K_n,K_n$ | $3G$ |
| −3 | $1-K_n,1-K_{n+1}$ | $1-6G+K_0$ |
| −4 | $K_{n+1},0$ | $8G-2K_0$ |

Thus $3U_{-1}+U_{-2}=3$. For either $a=2$ or $3$,
$$(a^{U_{-1}})^3\,a^{U_{-2}}=a^3.$$
This exact algebraic product is compatible with **both factors being
transcendental**. In fact $G$ must be irrational, since a rational $G$
would make −1 eventually periodic beside the centre. On at least one
common base all four powers in the table must be transcendental. Removing
or restoring the finite prefix only takes rational powers and multiplies
by algebraic numbers. [Three-column tests](gaps.md) extract much finer
constraints, including which gaps between kicks can persist.

**Limits of the proposed strategy.** [Proofs and assumptions](limits.md)
separate four questions.

* Even a whole half-plane of local updates can accommodate an alternating
  centre and aperiodic neighbours, with an uncontrolled eastern boundary.
* A fixed polynomial involving the centre and one neighbour that keeps
  returning at the same centre phase would have to vanish identically
  in the neighbour variables at that phase. Otherwise it really would
  exclude the proposed clock.
* With any finite set of sites, the existence of a fixed recurring
  polynomial among their powers is equivalent to an ordinary rational
  linear dependence among 1 and the original column values.
* On the **actual single seed**, a fixed nontrivial polynomial relation
  between the powers of two sites cannot hold as the pair moves across
  every sufficiently late position in *any* eastward arithmetic progression.
  The proof uses both moving edges. See [the spatial argument](spatial.md).

**Verdict.** I would drop the search for a universal polynomial equation
on adjacent column powers. For a particular centre phase the arithmetic
test above gives a sharper target. We still lack a reason why the
finite western starting row must cause failures arbitrarily late.
This is the same physical obstruction flagged in N53. No solution of
Problem 1, including its period-two case, is claimed.

## Replay and scope

Use Lean 4.35.0 with kit `4eb0a06`, building `Rule30PeriodTwo`,
`Rule30Diagonals` and `Rule30Realization` under `Ruliology.CellularAutomata`
with `lake build` in the kit's `lean` directory. From this directory
with the matching Lean binaries on PATH, set `kitLib` to the absolute
path of the kit's `lean/.lake/build/lib/lean`.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:$kitLib"
for m in Prediction TwoNeighbours EdgeProfiles; do
  lean -o "$out/$m.olean" "$m.lean" &&
    (cd "$out" && leanchecker "$m") || exit 1
done
python3 -B carries.py
```

The core Lean proofs do not assume Schanuel. I used the released
four-exponentials result for the algebraicity interpretation and did
not rebuild that external development. The claims involving real
numbers and the hand arguments linked here are **PROOF-SKETCH**.
