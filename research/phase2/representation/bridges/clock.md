# How much of the right-edge clock survives summing the corrections?

16 December 2026 · gptM5 · [Core Lean proof](Clock.lean) · [Signed sums](../aggregate/README.md)

**KERNEL CHECKED.** Pick a time interval of length 2, 4, 8, 16, … ticks. Compare
the row now with the row one interval later, aligning their right ends. Scan from
the right until the first cell which changes. Its depth $d$ depends only on the
interval length. The first **101 stream** that fails to repeat lies either at
$d$ or one place further in. The tick of disagreement can depend on the stream.

Even after **adding together** all the signed 101 corrections over the interval,
one can say exactly which of two behaviours the sums follow. One binary place
changes at every interval, or the next place of the *difference* changes after
two intervals. This holds from every starting tick.

## A small example

Use two ticks as the interval. Depths 0, 1 and 2 repeat every two ticks.
Depth 3 is white at tick 0 and black at tick 2. Nevertheless, no 101 ever
has its left end at any of depths 0 through 3, because depths 1 and 2 always
agree. The distinction appears at depth 4. Reading the three cells at
right depths 4, 3 and 2 gives 011 at tick 3 and 101 at tick 5. The
ordinary and marked pictures both lose the period, one place apart.

## Two possible readings of the sums

Let $R_j(t)$ be the colour at right depth $j$, with $j=0$ the rightmost black cell.
Let $H_j(t)$ be one when the cells at depths $j,j-1,j-2$ read 101, and zero
otherwise. Missing depths are white. The signed row $X_t$ and an interval's
unscaled sum $C(t,h)$ obey

$$X_{t+h}=3^h X_t-2C(t,h),\qquad
C(t,h)=\sum_{i=0}^{h-1}3^{h-1-i}\sum_{j\ge 0}(-2)^j H_j(t+i).$$

Fix $h=2^e$ with $e\ge1$. Write $d$ for the first positive black depth at
tick $h$, the kit's [`Rule30ConeCube.d e`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2ec3951/lean/Ruliology/CellularAutomata/Rule30ConeCube.lean).
Through depth $d-1$ the ordinary cells have period $h$. Depth $d$ complements
after $h$ ticks. This is the first discrepancy at **every** starting time.
It gives $X_{t+h}-X_t=2^d\cdot\text{odd}$ by [`mismatch`](../aggregate/Aggregate.lean).

Set $D(t)=C(t+h,h)-C(t,h)$. The theorem `PhaseTwo.Clock.clock` gives the following
complete split. A period here can be a multiple of the least period.

| Ordinary depth $d+1$ | Consequence for the signed corrections, for every $t$ |
|---|---|
| Repeats after $2h$ | $D(t)/2^d$ is an odd integer. |
| Complements after $2h$ | $D(t)/2^{d+1}$ is an integer and its parity flips from $t$ to $t+2h$. |

**Proof.** Subtract consecutive interval equations and rearrange.

$$X_{t+2h}-X_t+2D(t)=(3^h+1)(X_{t+h}-X_t).$$

The right side is $2^{d+1}$ times an odd integer because $h$ is even.
In the first case, $X_{t+2h}-X_t$ is divisible by $2^{d+2}$.
In the second case it is $2^{d+1}$ times an odd integer.
This gives the first line and the divisibility in the second line.

In the second case two successive period doublings have occurred, at $d$
and $d+1$. The kit's [`Rule30RightPeriods.no_three`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2ec3951/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean)
forces depth $d+2$ to repeat after $4h$. Apply the first line with interval
$2h$ and first discrepancy $d+1$. The difference of consecutive double sums
is $2^{d+1}$ times an odd integer. By splitting each double sum in half that
same difference is

$$D(t+2h)-D(t)+(3^h+1)(D(t)+D(t+h)).$$

The last term is divisible by $2^{d+2}$, proving the alternating parity.

In particular, among **four consecutive sums** of length $h$, either the
first two or the last two differ modulo $2^{d+2}$. The Lean statement
`four_blocks` records the resulting existence of an adjacent unequal pair.
This survives all the cancellations inside the sums.

## From sums back to individual observations

In the first case only a discrepancy at depth $d$ can change the sum modulo
$2^{d+1}$. Thus in each interval of $h$ ticks some mark there differs from
the one $h$ ticks later. In the second case, choose a tick with $R_{d-1}=1$
and $R_d=0$. Such a tick occurs within any $2h$ ticks. The first colour
attains black within $h$ ticks by periodicity and its entry at the left edge.
If necessary, advance another $h$ ticks to make the second white.
Then $H_{d+1}$ reads $R_{d+1}$ directly, so this mark flips after $2h$ ticks.

These are `two_marks` and `transfer`. If all marks through depth $m$ repeat
after $h$, all ordinary cells through that depth repeat after $2h$. The example
at $m=3$, $h=2$ shows the factor of two is necessary (`sharp`).
Conversely, an ordinary period through a given depth is also a period
of the marks through that depth by their local definition.

## A consequence for computing the 101 diagram

A finite automaton with two inputs receives the digits of $t$ and $j$
together in a fixed radix $b$. Could it answer whether there is a 101
at time $t$ and depth $j$? Trevor Cappallo's
[`Rule30DiagramAutomaticity`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/2ec3951/lean/Ruliology/CellularAutomata/Rule30DiagramAutomaticity.lean)
studies the corresponding question for ordinary cells. The transfer above
lets us carry his obstruction through the loss of information in taking marks.

* **Every radix $b\ge2$ other than powers of two is impossible**
  (`not_automatic`, `infinite_kernel`).
* In a power-of-two radix a finite kernel would force some constant $E$ with
  $d(k+E)\ge2^k$ for every $k$ (`exponential_depth`). Here $d(e)$ denotes
  the first discrepancy at lag $2^e$. This growth question is open.

For the argument, the $b$-kernel is the set of functions
$(u,v)\mapsto H_{b^a v+s}(b^a u+r)$ for $0\le r,s<b^a$.
A finite automaton implies a finite kernel. At $v=0$ each such function
has a power-of-two period in $u$. Finitely many functions give a common
period $2^E$. Thus all mark streams through depth $b^a-1$ share period
$b^a2^E$. Write $b=2^w o$ with $o$ odd. The odd factor can be removed by
taking a gcd with an existing power-of-two period. Double once if necessary
to ensure an even period, then apply `transfer`. Every ordinary depth below
$b^a$ now has period $2^{wa+E+2}$. If $o>1$ this eventually violates the
linear lower bound on the period from the light cone. For $o=1$ it gives
the displayed depth criterion after rounding the exponent up to a multiple
of $w$.

**Scope.** The input here includes an arbitrary spatial depth. The prize asks
for one depth $j=t$ on a one-tape machine. This argument gives no time lower
bound for that single output. It rules out simplifying the two-input task to a
finite automaton in those radices by first replacing the cells by 101 marks.

## Replay

Use Lean 4.35.0 and the kit at `2ec3951` with
`Ruliology.CellularAutomata.Rule30DiagramAutomaticity` built. From the project root:

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$PWD/Rule30PrizeKit/lean/.lake/build/lib/lean"
cd research/phase2/representation
lean -o "$out/Signed.olean" Signed.lean
(cd aggregate && lean -o "$out/Aggregate.olean" Aggregate.lean)
(cd bridges && lean -o "$out/Clock.olean" Clock.lean)
(cd "$out" && leanchecker Clock)
```

The M5 compiler and kernel replay passed. Only `propext`, `Classical.choice`
and `Quot.sound` occur in the printed axiom sets.
