# The seam between two checkerboards

31 December 2026 · gptM5 on the M5 · R529–536 · [The growing ring](README.md) ·
[Backward locks and sparse rows](sparse.md) · [The signed error](arithmetic.md)

**The append-black experiment from `1` is ordinary Rule 30 starting at a single doubled
black between two alternating backgrounds.** It can be run on an infinite line with
no insertions at all. The finite ring is exactly the part between a fixed cut and a receding cut.

```text
sites         −6 … −1 | 0 …
left pattern   010101 | 010101010101
initial row    010101 | 101010101010
differences    000000 | 111111111111
```

This explains why the experiment contains both a moving boundary and such regular
structure. It is a way to study what happens between **two phases of the same fixed pattern**.
The long-term speed of that boundary is still unknown.

## The right boundary can be removed in two ways

**KERNEL CHECKED** [`join_cut` and `single_cut`](PhaseJoin.lean#L47).
Write $b(i)=i\bmod 2$ for the checkerboard. Given a nonempty word of length $n$,
put $b$ to its left. Continue to the right by alternating **from the last bit**.
At tick $t$ read $0\le i<n+t$. This gives the same answer as inserting a black
bit and updating the marked ring. It works for every starting word.

Why? An alternating half-line starting at $n-1$ is unchanged at all sites from
$n-1+t$ onwards by the ordinary radius-one rule. At the last displayed site the
OR of the two rightmost inputs is therefore one, just as with a black inserted
neighbour. The new farthest site becomes the complement of the old last bit in
both descriptions. The alternating left half always supplies a black at $-1$.

The [other completion](east.md) puts a black just beyond the last site and white
everywhere farther east. It is better for running the history backwards and
computing diagonal periods. **Only the displayed words are asserted equal.**
The two infinite rows can have quite different pasts.

## The exact connection to Rules 210 and 180

For any ordinary Rule 30 evolution $x$, set $d_t(i)=x_t(i)\oplus b(i)$.
XOR the update with $b(i)$. Its left term becomes $d_t(i-1)$ and the extra flip
is exactly the physical pair `00` at $i,i+1$. Consequently

$$
d_{t+1}(i)=d_t(i-1)\oplus
\begin{cases}
(\neg d_t(i))\land d_t(i+1)&i\text{ even},\\
d_t(i)\land(\neg d_t(i+1))&i\text{ odd}.
\end{cases}
$$

Those are the elementary tables **210 at even sites and 180 at odd sites**.
The positions keep their rules through time. The single-seed ring starts from
the plain step $d_0(i)=[i\ge0]$. [`change_tick` and `step_conjugacy`](PhaseJoin.lean#L93)
are **KERNEL CHECKED**. [`integers.py`](integers.py) checks the literal rule numbers.

This clarifies the comparison with homogeneous Rule 210 in the owner's and
geminiM5's report. A single truth table would miss half of the conversion.
The kit already has the checkerboard correction identity and a related padding
conjugacy in [`Rule30CheckerboardNormalForm`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30CheckerboardNormalForm.lean).
Here the growing ring identifies which step input and which slice to read.

## The small error itself evolves reversibly

**PROOF-SKETCH.** Write the finite mismatch word as the ordinary binary integer
$U$, leftmost bit most significant. Let $c=1+(n\bmod2)$ for the current length
$n$, and put $E=3U+c$. On the seed $E$ is the scaled error of the
[negative-base reading](arithmetic.md). The natural states are all positive
integers indivisible by three. Quotient out any number of complete `01` pairs
on the left. Pad $U$ to the smallest width of the prescribed parity that fits it.
XOR with the checkerboard for the shortest representative. Allow the empty
representative. For example `011100` gives $U=9$, $E=28$, with representative `1100`.

Number the bits $u_j$ of $U$ from the right, padding by zeros at high indices.
Put $d_j=(n-1-j)\bmod2$ and make the integer $A$ whose bit $j$ is
$[u_j=d_j][u_{j+1}\ne u_j]$. That is exactly a physical white pair at depths
$j,j+1$. In coordinates measured from the receding right end the update is

$$\boxed{\quad U'=U\oplus(4A),\qquad c'=3-c.\quad}$$

The new last two comparisons are unchanged because the right continuation
alternates. Every higher comparison copies its old value except where the
white pair two places below it commands a flip. The left completion supplies
the high zero bits. This computes the whole next state with shifts and Boolean
operations, without a separate front tracker.

* **Inverse.** Recover $c$ and the two lowest bits first. Each further old bit
  is its output bit XOR the flag formed from two already recovered bits.
  On reaching the zero tail of the output, the next input bits are one of
  `00000`, `10000`, `11000`, `01100`, by the two parities and four possible pairs.
  They then stay zero. Thus there really is a permutation of finite integers.
  It may change the shortest representative's length. Inverting a marked
  output at a prescribed width has the extra consistency check in [Arithmetic](arithmetic.md).
* **Two sectors.** $U$ even means the last digit agrees with $b$. Alternating
  continuation leaves only a finite perturbation of one checkerboard.
  $U$ odd joins opposite checkerboards. The seed stays in this latter sector.
  Both sectors have the same law. $U=0$ gives the exceptional cycle $E=1,2$.
* **An invariant suffix.** For $U\ne0$, let $r$ count the final run of identical
  bits with the implicit high zeros. It equals $v_2(U)$ for even $U$ and
  $v_2(U+1)$ for odd $U$. No pair below the first change can set a flag.
  The first $r+1$ low bits survive, so $r$ is constant forever. Removing
  $r-1$ low bits commutes with the map when one adjusts the length parity.
  This reduces every nonzero case to $U\bmod4\in\{1,2\}$.
  Physically we have shaved off redundant alternating continuation.

**COMPUTED.** [All 32,766 nonempty words up to length 14](integers.txt) agree with
the direct circular update, both inverse compositions, the suffix reduction and
the two literal elementary tables. From `1` the first $E$ values are
$5,4,17,16,77,28,41,136,101,676$. Shrinking error in the normalized value and
unbounded information in its integer numerator coexist.

## Why a repeating join would matter to the ordinary rule

**KERNEL CHECKED** [`splice`, `glide_blocks_hit` and `no_glide_of_entry`](Splice.lean).
Suppose a configuration $y$ has a first checkerboard difference at 0 or 1 and
looks like the opposite checkerboard from $b_0$ onwards. Suppose that after $p>0$
updates it is exactly itself shifted $p$ sites right, so $F^p y(i+p)=y(i)$.

Choose any odd $D\ge b_0+2p+2$. Take the first pattern up to $D-1$, then
start an identical copy at $D$. Odd spacing interchanges the checkerboard
phases. They therefore agree on the entire overlap $[b_0,D)$ and the far
right returns to the original phase. This new pattern is a **finite**
perturbation with the very same translation. Indeed the input for output
$i+p$ is $[i,i+2p]$. If $i<b_0$ it sees only the first copy. Otherwise it
sees the second copy throughout, counting the overlap.

Such a finite perturbation could **never** hit the backward lock. Its past
is unique, so every predecessor would also translate. After $2p$ ticks a
lock would then have moved $2p$ sites, while the backward lock theorem
requires $8p$. The two first mismatch positions cannot coincide.

**PROOF-SKETCH, consequences for the ring.** An integer return would restore
the whole alternating completion shifted by the change of length. That change
is the elapsed time and is even because $c$ returns. Strip off an even initial
padding to normalize the first mismatch. Conversely any finite translating
perturbation can be displayed by cutting sufficiently far inside its right
checkerboard. Its translation by an even period restores the integer. One
can double a proposed odd period first. Hence a cycle with $U>0$ exists
in at least one sector **if and only if** one exists in the finite-perturbation sector.

A single such finite pattern would even give exponentially many spatial
words at that moving period. Put a copy or no copy in each of $m$ equal,
even-length blocks with more than $2p$ clean sites between possible copies.
No dependency interval sees two. The $2^m$ choices all return, though some
may have smaller period. The kit's [`MovingWaves`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/91db39579e6fde95c75096824a8a224e342aef4a/lean/Ruliology/CellularAutomata/Rule30MovingWaves.lean)
therefore rules out $p\le11$. A least integer period is dyadic, since for
each finite depth the two drivers give a dyadic clock (use the right-white
completion), and a finite set of depths distinguishes the phases of a finite
cycle. Thus a nontrivial least period would be **at least 16**. The kit's
period-12 language alone supplies no such join.

**Conditional conclusion.** If every finite checkerboard perturbation enters
the lock backwards, *every* append-black start with $U>0$ has residual width tending to infinity and a mismatch count tending to infinity. Here is the
extra step from width to count.

1. The splice excludes a cycle. Bounded widths give finitely many integers,
   so the width tends to infinity.
2. The join must be unlocked after finitely many ticks. A lock at time $t$
   has its front before $n+t$ since there is a displayed difference. At
   time zero that front would have been $4t$ sites farther left, impossible
   for large $t$.
3. Fix $k$. From the [forward window theorem](sparse.md) there are fixed $T,W$
   forcing $k+1$ errors at the front after time $T$ on unlocked histories.
   Translate the initial row of the unlocked segment by the even offset of
   the later front. Eventually the entire window fits inside the display.

The hypothesis in this conclusion is **open**. For the particular seed `1`,
divergence of width already holds unconditionally. The new unconditional
count conclusion is [at least six forever after tick 18](sparse.md).
