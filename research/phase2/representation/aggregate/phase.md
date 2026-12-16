# Six bits and one possible tie

16 December 2026 · R204–R206 · [Signed aggregate](README.md) · [Lean](Guard.lean) · [Streaming version](phase.py)

**KERNEL CHECKED, `Guard.from_upper`.** At any tick $n\ge5$, suppose $U$ is any
integer upper estimate of the cumulative sum $A(n)$, with

$$0\le 2(U-A(n)) < 2^{n-5}.$$

Six bits of a shifted estimate and at most one 101 observation determine the
centre exactly. The observation is whether **sites 0, 1, 2 at tick $n-1$** read
101. This is the *left end* at the centre, distinct from a mark centred there.
We can obtain this bit from the last retained band itself.

The tolerance refers to a fraction of $2^n$, **not** a fraction of $A(n)$.
In particular, approximating the ordinary real magnitude of the full sum to
six significant figures would not work.

## How to read the answer

Set $L_n=-2(4^{\lfloor n/2\rfloor}-1)/3$, the least integer in $n$ signed places.
Let $M=2^{n-5}$ and form

$$q=\left\lfloor\frac{3^n-2U-L_n}{M}\right\rfloor\bmod64.$$

| $q$ | Centre at tick $n$ |
|---|---|
| 0 through 30 | white |
| 32 through 62 | black |
| 31 or 63 | Let $H$ be the observation above. The centre bit is $[q=31]\ \mathrm{xor}\ (1-H)\ \mathrm{xor}\ ((n-1)\bmod2)$. |

For example, in the streaming test ticks 45 and 67 both gave 31. Both are odd.
The mark was absent at the first and present at the second. The centres were white and black.

**Derivation.** In $Z=X_n-L_n$, the low $n$ ordinary binary digits are the signed
digits with the odd places complemented. The quotient $\lfloor Z/2^n\rfloor$ has
the parity of the centre, even when the signed place is negative. The predicted $Z$
falls short by less than $M$. Its quotient by $M$ and the true quotient can therefore
differ by at most one. Only 31 and 63 can carry across a half or a whole turn.

In a possible carry, the five ordinary bits just below the centre must be 11111 or
00000. Undo the complements. **The five neighbours immediately east of the centre
must alternate.** Their phase is the only unknown. More generally, given a lower
bound with error below $2^{n-g}$ that straddles a threshold $K2^n$, the centre
bit XOR the bit at site $i$ is $(K\bmod2)\ \mathrm{xor}\ ((n-i)\bmod2)$
for every $1\le i\le g$. A reading of any one of those neighbours fixes all of them.

For five alternating neighbouring children there is an internal way to find that
phase. In increasing order of right depth each parent satisfies
$x_j=y_j\ \mathrm{xor}\ (x_{j-1}\lor x_{j-2})$. Start with either alternating
five-bit child word and either colour at each of the two shallower parent sites.
In all eight cases the last child equals **one minus** the 101 indicator ending
the scan of the parents. This is the child at site 1. The link at $i=1$ gives
the displayed tie rule. [Cappallo's checkerboard inverse](https://github.com/WolframInstitute/Rule30PrizeKit/blob/39780ab/lean/Ruliology/CellularAutomata/Rule30CheckerboardLock.lean)
is the relevant antecedent. Here `last_mark` checks the particular five-child implication
directly. Four children would not suffice for this local implication. In increasing
depth order, parents `000110` and `100011` give respectively `0101` and `1010`
at their last four places with the final mark absent in both.

[Guard.lean](Guard.lean) proves the local implication, the interval rule and its
connection to the actual seed and signed sum. The next two constructions of valid
bounds, the complexity estimates and the implementation are separate hand arguments
and executable checks.

## A guaranteed omission region

At tick $t<n$ let $W_t=2\cdot3^{n-1-t}$ and $u_t=\min(2t+1,n)$.
Terms at depths $j\ge n$ contribute multiples of $2^{n+1}$ to $Z$, so can be
dropped before taking the phase. Terms deeper than $2t$ do not exist.
Choose the largest $l_t\le u_t$ satisfying

$$nW_t 2^{l_t}\le 2^{n-5},$$

or zero if none. Ask only for the **signed band sum**
$B'_t=\sum_{l_t\le j<u_t}(-2)^j H_j(t)$.
The omitted lower places lie between $L_{l_t}$ and $L_{l_t}+2^{l_t}-1$.
Use the upper endpoint for the sum, hence the lower endpoint for $Z$.
The total width of the uncertainty is at most
$\sum_t W_t(2^{l_t}-1)<2^{n-5}$.
Equivalently, in the proof one can retain the exact high multiples of $2^{n+1}$,
which cancel from the decision. This yields the estimate in the theorem without
needing their values. The last signed band has highest digit $H_{n-1}(n-1)$.
It is one exactly when the band lies outside $[L_{n-1},L_{n-1}+2^{n-1})$.

For large $n$ the discarded lower depths count
$n^2/(2\log_2 3)+O(n\log n)$. Indeed $l_t$ is the positive part of
$n-(n-1-t)\log_2 3$ up to $O(\log n)$, a triangle of slope $\log_2 3$.
The upper cutoff never clips that triangle since $W_t\ge2^{n-t}$.
The candidate positions $0\le j<u_t$ number $3n^2/4+O(n)$.
Thus the guaranteed discarded fraction tends to
$2/(3\log_2 3)$, about **42.1% of positions**, regardless of how many are marked.
This counts summands. Earlier cells in that region can still influence later retained terms.

## Streaming with a small accumulator

[phase.py](phase.py) shrinks the first error budget to $2^{n-6}$, leaving as much
again for rounding. Let $s=\max(0,n-6-\lceil\log_2(n+1)\rceil)$.
Round the constant $3^n-L_n$ and each of the $n$ lower contributions
$-W_t(B'_t+L_{l_t}+2^{l_t}-1)$ **down** to a multiple of $2^s$.
The extra loss is zero for $s=0$ and otherwise strictly less than
$(n+1)2^s\le 2^{n-6}$. In units of $2^s$, accumulate modulo $2^{n+1-s}\le256(n+1)$.
The six leading bits give $q$. When the rounded bound has the wrong parity to be
written $3^n-2U-L_n$, round it up by one to the correct parity. It remains a lower
bound, or use `Guard.resolve` directly, which allows any integer lower bound.
The implementation takes this latter route.

**COMPUTED.** Using exact band products, [guard.py](guard.py) gave 15 actual
threshold crossings among ages 5–1,024. All were resolved, including the first
at 67. With independently rounded bands the six-bit test used the extra observation
35 times in those 1,020 ages. All answers agreed. At 4,096 the rounded reader
discarded 5,244,386 of 12,582,912 candidate positions and returned 55, hence black.
[Replay](replay.md) includes both versions.

**Limit.** The running addition uses logarithmically many bits. Producing the signed
bands and multiplying by their weights still uses wide arithmetic in this implementation.
[bands.py](bands.py) and [phase.py](phase.py) supply the bands using height-one
arithmetic tables and earlier ordinary rows. They do not require any terminal cells.
They still generate earlier rows. Omitting a term from the sum leaves its cells
in the dependency cone of later terms. What remains open is how cheaply the
retained bands or their rounded total can be obtained.
