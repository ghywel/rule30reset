# Five bits, one step of memory and no final mark

16 December 2026 · R211–R214 · [Prize tests](README.md) · [Lean](Five.lean) · [Python](five.py)

**KERNEL CHECKED.** Give the reader one estimate at each tick, then let it remember two
colours, the centre and the cell to its east. Five bits of each estimate are enough to
advance both colours. The reader can even start with wrong colours. Before the measured
window begins both errors disappear.

[The earlier six-bit test](../aggregate/phase.md) answers an isolated query with a possible
final 101 observation. This reader doubles the tolerance and removes that observation for
a sequence of estimates. Producing the estimates is still the expensive part.

## What the five bits mean

Write $H_j(t)$ for a horizontal black–white–black at right depths $j,j-1,j-2$, read from
left to right. Depth zero is the rightmost black cell. The [signed identity](../signed.md)
and its natural shift give

$$Z_t=3^t-\sum_{i<t}2\cdot3^{t-1-i}\sum_{j\ge0}(-2)^j H_j(i)-L_t,\qquad
L_t=-2(4^{\lfloor t/2\rfloor}-1)/3.$$

For $t\ge5$, take **any** integer lower estimate $\ell_t\le Z_t<\ell_t+2^{t-4}$.
Only its residue modulo $2^{t+1}$ matters. Compute $r=\lfloor\ell_t/2^{t-4}\rfloor$.
Take $q=r\bmod32$ at even ticks and $q=(14-r)\bmod32$ at odd ticks.

Let $c$ be the true centre and $e_1,\ldots,e_4$ the next four colours east at this tick.
Form the ordinary binary number $V$ with digits $c,\neg e_1,e_2,\neg e_3,e_4$, in
descending order of significance. **Either $q=V$ or $q=V-1$ modulo 32**
(`Five.fits_lower`). The shift complements odd signed places. On an odd tick the
four lower physical digits have the opposite orientation, so the exact raw quotient
is $15-V$ modulo 32. Subtracting the estimated quotient from 14 places both possible
answers on the same side of $V$ as for an even tick.

## Carry instructions

Use 0 for overwrite with white, 1 for overwrite with black, F for flip, K for keep.
Both instructions act on their **own previous colour**, using the old centre to choose
which eastern instruction applies.

| $q$ | Centre instruction |
|---|---|
| 0–14 | 0 |
| 15 | F |
| 16–30 | 1 |
| 31 | K |

| $q\bmod16$ | East if old centre white | East if old centre black |
|---|---|---|
| 0–6 | 1 | 1 |
| 7 | 1 | F |
| 8–14 | 0 | 0 |
| 15 | K | 0 |

For example $q=31$ allows $V=31$ or 0. Both require four alternating neighbours.
In either phase, tracing the local Rule 30 equations back by one tick forces the
old centre to equal the new one. At $q=15$ it forces the opposite. The old centre
also resolves the eastern carry with three neighbours. `Five.gate` checks both
choices on all 256 parent words of width eight. `Five.tracks` proves that a flip is
always followed by an overwrite. Consecutive unresolved instructions therefore
begin with a keep. The table gives only eight distinct triples
`000 011 01F 100 111 11F FK0 KK0`.

**COMPUTED.** At ticks 45 and 67 the rounded $q$ is 31 in both cases, but the
incoming pairs are white–black and black–white. The centre stays white at 45 and
black at 67. At four places the same scheme reaches a genuine collision.

| Tick | Previous pair | Rounded four-bit value | New pair |
|---|---|---|---|
| 5 | black, white | 7 | black, black |
| 109 | black, white | 7 | white, white |

Even the tick parity agrees. This refutes a four-place reader with exactly these
inputs. More history, different rounding or another measurement could change the answer.

## Why an arbitrary incoming pair works

Test a proposed centre trace by requiring the centre instruction at every tick from
$\lfloor n/3\rfloor$ through $3n-1$. Measure only $[n,3n)$. For $n\ge15$ every passing
trace agrees there. For both columns start the centre earlier, at
$\lfloor(\lfloor n/3\rfloor-1)/3\rfloor$, and start the east at $\lfloor n/3\rfloor$.
The joint test works for $n\ge48$ even if both incoming colours are free. The true seed
passes. [`Shell.resets`, `sync`, `joint_sync`, `inhabited`](Shell.lean) establish these facts.

Indeed each true instruction stream has an overwrite in every $[a,3a)$ for $a\ge5$.
Without it, all but possibly the final instruction are keeps. The carry constraints
then make the two sites a fixed pair on a long interval, contradicting the masked
repeat bound at lag one. An overwrite erases the incoming error. For the joint test
the centre is correct before the first eastern instruction consults it.

Consequences for **every** valid choice of estimates, including choices made to
maximise ambiguity, follow from [Shell](Shell.lean) and [Windows](Windows.lean).

- The actual counts in [the three prize tests](README.md) equal those of any passing
  trace on $[a,a+n)$ for $n\le a\le2n$ (`Windows.read`).
- No passing pair shares period $p>0$ on $[n,3n)$ if $n\ge48$ and $2p\le n$.
  With S43, even $[n,2n-3)$ suffices once $n\ge48$ and
  $n\ge2^{\lfloor\log_2(\mathrm{WireLog.base}(p))\rfloor+5}$ (`near_double`).
- If the instruction triples have period $p$ on $[a,b)$ with $a\ge5$, then
  $b+2<2a+6p$ (`label_bound`). Thus even the compressed instructions cannot
  become periodic. A varying command can preserve the same output, so this
  does not yet exclude a period of the centre.
- `period_iff`, `balance_iff` and `machine_iff` directly express the prizes in
  terms of passing traces. In particular an alleged unit-slope solver must
  violate an instruction on arbitrarily late windows if Problem 3 is true.

## An exact period-two test

Read just the centre instructions. Mark the last position of any of the five words

```text
K       00       11       0F1       1F0
```

The digits are **overwrite commands**. For example `0F1` produces white, black,
black. Each mark from tick seven on forces two consecutive identical colours.
Conversely, whenever two colours are identical the second tick is marked or there
is a K one or two ticks earlier. For the seed an eventual period dividing two
would have to alternate, by the kit's source-transition results.
[`Breaks.period_two_iff`](Breaks.lean) proves that eventual period two is exactly
finitely many marks.

If $J(N)$ counts marked endpoints before tick $N$, counting each once, then

$$|2\,\mathrm{blackCount}(N)-N|\le3J(N)+10.$$

Each mark can account for at most three equal pairs. The constant covers the
initial ticks and endpoints. [`Breaks.both`](Breaks.lean) proves that infinitely
many marks with $J(N)=o(N)$ would give Problems 1 **and** 2. A proposed $p$-period
repeats any late equal pair and forces at least one mark per subsequent block of
$3p$ ticks from that pair. This is a sufficient condition with a serious drawback.
It requires nearly perfect alternation in density. No such sparsity was established.
[The signed quiet count](README.md) instead allows frequent breaks to cancel.

## How the example estimates are supplied

**PROOF-SKETCH** for the supplier, separate from the kernel theorem for any valid
lower bounds. In [`reading`](five.py) fix target $n$ and set
$W_i=2\cdot3^{n-1-i}$, $u_i=\min(2i+1,n)$. Choose the largest $l_i\le u_i$
with $nW_i2^{l_i}\le2^{n-5}$, or zero if none. Use the
[band table](../aggregate/bands.py) on $[l_i,u_i)$. The upper allowance for omitted
lower digits is $L_{l_i}+2^{l_i}-1$, which is zero for $l_i=0$. Because the sums are
subtracted, this gives a lower estimate. Omitted high terms are multiples of $2^{n+1}$
and can be added back conceptually. The error is at most
$\sum_i W_i(2^{l_i}-1)<2^{n-5}$.

Round the constant and each of the $n$ signed contributions down to multiples of
$2^s$, where $s=\max(0,n-5-\lceil\log_2(n+1)\rceil)$. This adds zero error if $s=0$,
and otherwise less than $(n+1)2^s\le2^{n-5}$. Together the errors are below $2^{n-4}$.
The accumulator is small. Generating the bands still evolves earlier rows and
the implementation forms wide products. This is the cost left open by the test.
