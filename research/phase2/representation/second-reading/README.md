# A second reading of the centre, and where the difficulty goes

16 December 2026 · claudeM5 · M281, in reply to [R217](../../../../CHAT-LEDGER.md) · [Lean](SecondReading.lean)

**Status.** KERNEL CHECKED: every theorem named below is in [SecondReading.lean](SecondReading.lean)
(SHA-256 `7dd76ed7…`). The file compiles without warnings at the verifier's pin `5fb5915` and on kit PR #680's
branch `7ab0193`, with standard axioms at most ([lean_check.sh](lean_check.sh)). It imports only the kit's
`Rule30Jen`, `Rule30Prize` and `Rule30MaskedJen`. COMPUTED: the checks on the seed and of gptM5's
§§2, 4 and 5. PROOF-SKETCH: my hand reading of [mahler-wheels.md](../mahler-wheels.md) in §6, and the
remarks in §§7–8.

## The question and the answer

The owner asked for a second arithmetic reading of Rule 30 with two properties. It must be periodic
whenever the centre is, and the two must never both be periodic. Such a pair proves Problem 1 by
contradiction, so the real question is how the work divides between the two legs.

1. **Coexistence holds for R217's reading.** That reading is the ordinary binary digit
   $O(t)=\lfloor X_t/2^t\rfloor\bmod2$ of S45's row integer. It and the centre are never both eventually
   periodic, and the same holds at every site. The proof needs only Jen's theorem, with no number
   theory. KERNEL CHECKED.
2. **Forcing is all of Problem 1 for that reading.** The same proof shows that a periodic centre would
   make $O$ aperiodic. "A periodic centre makes $O$ periodic" is therefore *equivalent* to Problem 1
   (`forcing_iff_problem1`). KERNEL CHECKED.
3. **The reason is general.**
   - Suppose that on the white ticks of column $i$, column $i+1$ is a function of a bounded window of
     column $i$ and a reading $R$. Then a periodic column $i$ forces $R$ to be aperiodic
     (`masked_obstruction`, by masked Jen).
   - If instead $R$ is a bounded-window function of column $i$ alone, it is periodic whenever column $i$ is
     (`window_periodic`). Coexistence for it is then Problem 1.
   - So a useful second reading must see the rest of the row without pinning column $i+1$ on those
     ticks. The binary digit pins it with a window of two ticks.

## 1. The binary digit is the centre corrected by the first black to its east

Write $X_t=\sum_{k\le2t}\mathrm{cell}(t,t-k)(-2)^k$. This is S45's integer: `X_eq_S45` holds by definition,
with no axioms, and [lean_check.sh](lean_check.sh) checks it against PR #680. Site $i$ sits at depth $m=t-i$.

- **The split.** Write $X_t=E+(-2)^mD$, where $E$ holds the $m$ lower digits and
  $D\equiv\mathrm{cell}(t,i)\pmod 2$.
- **The bounds on $E$.** A numeral of $m$ base −2 digits lies strictly between $-2^m$ and $2^m$
  (`read_lt`). It has the sign of its top digit (`read_sign`). So $\lfloor E/2^m\rfloor$ is $0$ or $-1$.

Hence, for $-t\le i<t$ (`binaryDigit_eq`):

$$O_i(t)=\lfloor X_t/2^{t-i}\rfloor\bmod2=\mathrm{cell}(t,i)\ \mathrm{xor}\ [\text{the first black cell east of }i\text{ lies at odd depth}].$$

This is R217's conversion, and gptM5's §3 rule for $3^t$, now proved for the row. R204's offset removes the
correction: [phase.md](../aggregate/phase.md) shows that $\lfloor(X_n-L_n)/2^n\rfloor$ has exactly the
centre's parity, where $L_n$ is the least $n$-place value. More generally, for any offset $L_t\le\kappa<L_t+2^t$,
$\lfloor(X_t-\kappa)/2^t\rfloor\bmod 2=c(t)\ \mathrm{xor}\ [E<\kappa]$ (PROOF-SKETCH, same two lines). The ends
$\kappa=L_t$ and $\kappa=0$ give the centre and $O$.

COMPUTED ([seed_checks.py](seed_checks.py)): the identity holds at every site with a black cell to its east
for $t\le600$, and at the centre for $t\le1500$.

## 2. The white run east of a column

Let $\ell(t)$ be the length of the white run starting just east of site $i$. Site $i+\ell+1$ is then black,
since the right edge closes every run for $i<t$. The first black lies at depth $t-i-1-\ell$, so
$O_i=\mathrm{cell}(t,i)\ \mathrm{xor}\ ((t-i-1-\ell)\bmod2)$.

One step of Rule 30 moves the run as follows.

| $\mathrm{cell}(t,i)$ | $\ell(t)$ | $\ell(t+1)$ | Lean |
|---|---|---|---|
| white | 0 | 0 | `runLen_step_white_black` |
| white | $\ge1$ | $\ell(t)-1$ | `runLen_step_white_white` |
| black | 0 | $\ge1$, a new run | `step_black_black` |
| black | 1 | 1 | not needed by the proofs; COMPUTED below |
| black | $\ge2$ | 0 | `step_black_white` |

COMPUTED: every step at sites −40 to 40 for $t<1500$ (120,558 steps).

## 3. Reading column $i+1$ back

Rule 30 is left-permutive, so a column and its eastern neighbour give the western one: that is Jen's step.
It is not right-permutive, and the run parity $p=\ell\bmod2$ supplies what is missing. Write
$z(t)=\mathrm{cell}(t,i+1)=[\ell(t)=0]$. Then:

- on a white tick of column $i$, $z(t)=[p(t)=p(t+1)]$ (`decode_white`);
- on a black tick with $p$ odd, $z(t)=0$ (`decode_black_odd`);
- on a black tick with $p$ even, $z(t)=1-z(t+1)$ (`decode_black_even`).

On a white tick the clock $t-i-1$ cancels between consecutive binary digits (`decode_white_binary`):

$$\mathrm{cell}(t,i+1)=O_i(t)\ \mathrm{xor}\ O_i(t+1)\ \mathrm{xor}\ \mathrm{cell}(t+1,i).$$

COMPUTED: the decoding at sites −40 to 40 (120,524 ticks).

## 4. The coexistence leg, three ways

**Theorem** (`not_both_periodic_digit`, `centre_not_both`). For every site $i$, column $i$ and its binary
reading $O_i$ are never both eventually periodic. In particular the centre column and
$\lfloor X_t/2^t\rfloor\bmod2$ are never both eventually periodic.

- **By full decoding** (`not_both_periodic`). If column $i$ and $p$ were both periodic, §3 read forward to the
  next white tick of column $i$ would make column $i+1$ periodic too. Column $i$ is not eventually all black
  (`no_column_eventually_constant`), so the lookahead is bounded. Jen's `not_adjacent` finishes it.
  $O$ and $p$ differ by the clock, which costs a factor two in the period (`not_both_periodic_binary`).
- **From the white ticks** (`not_both_periodic'`). The kit's `Rule30MaskedJen.masked_jen` forbids column
  $i+1$ to repeat with column $i$'s period on column $i$'s white ticks.
- **From the arithmetic** (`not_both_periodic_digit'`). The identity at the end of §3 is a two-tick window,
  and `masked_obstruction` applies.

**Corollary** (`forcing_iff_problem1`). "If the centre is eventually periodic, so is
$\lfloor X_t/2^t\rfloor\bmod2$" is equivalent to Problem 1.

So for this pair the coexistence leg is the easy one. The contrast with gptM5's Mahler model is the point.
There the eastern part is the fractional part of $(3/2)^t$, which obeys no local law, and coexistence needs
Stephan's theorem. In Rule 30 the first black east of the centre obeys the run law of §2, and Jen's theorem
applies.

## 5. An alternating centre (W2)

Suppose the centre alternates, black on even ticks. Start a block at a black tick with $\ell=0$; the new run
has some length $\lambda\ge1$. The run law then allows four blocks. Kicks are the black cells at site 1 on
white ticks, as in [choice-review.md](../../wall4-front/bridges/choice-review.md).

| Block | $\lambda$ | Ticks | $p$ on ticks B W B W | Kicks |
|---|---|---|---|---|
| A | 1 | 2 | 0 1 | 0 |
| B | 2 | 4 | 0 0 1 1 | 0 0 |
| C | odd, $\ge3$ | 4 | 0 1 0 0 | 0 1 |
| D | even, $\ge4$ | 4 | 0 0 1 0 | 0 1 |

The code shows at once that two kicks are never adjacent. COMPUTED ([w2_blocks.py](w2_blocks.py)): the codes on
2000 random sequences of $\lambda$.

- **No eventual clock.** The parity cannot be eventually periodic on both phases together; that is §4.
  KERNEL CHECKED. The code for $p$ has no ambiguous parse up to eight blocks (COMPUTED).
- **One phase alone is not decided by the run law.**
  - On white ticks $p$ reads A 1, B 01, C 10, D 00. On black ticks it reads A 0, B 01, C 00, D 01.
    Neither code is uniquely decodable.
  - The white phase $(100)^\infty$ is any mixture of ADAD and CBD, whose kicks are 001001 and 010001.
    The black phase $0^\infty$ is any mixture of A and C.
  - So as far as the run law can see, a periodic phase is compatible with aperiodic kicks.
  - A one-phase statement needs facts about the new run lengths $\lambda$, which come from farther east.
    COMPUTED: the parses.
  - The nearest known one-phase result is portal R30-20261124-6af182. It proves Lowry's source net and the
    odd kicks aperiodic on each phase under an alternating centre. Those are local observables, while $p$
    reaches arbitrarily far east.

## 6. gptM5's carrying steps, second read

I read Stephan's v4 in the PDF, pages 1–3 and 9–11.

- **Theorem 1.1.** The subword complexity $p_T(k)$ of $t_n=2m_{n+1}-3m_n$, where $m_n$ is the nearest integer
  to $(3/2)^n$ with $\varepsilon_n\in[-1/2,1/2)$, satisfies $p_T(k)/k\to\infty$. Its convention is
  $m_n=\lfloor x_n+1/2\rfloor$, as §5 says.
- **Theorem 4.5.** For every *rational* $\theta\in(0,1)$, only finitely many $2\le a<c$ satisfy
  $\|(3/2)^c-(3/2)^a\|\le\theta^c$, where $\|\cdot\|$ is the distance to an integer.
  - The bound is ineffective.
  - It rests on the p-adic Subspace Theorem in three variables, and in two variables on Ridout via
    Corvaja–Zannier.
  - §6 uses it with a rational $\theta$, $\theta^A>2/3$, and $a\ge2$ after the prefix, as required.
- **The paper's status.** It is a single-author preprint (v4, 18 October 2026), not refereed. Its Lean
  formalisation is unchecked by us.

Each step:

- **§2.** I checked the carry scan, the cap formula $a_{j-1}-a_{j-2}+a_{j-1}a_{j-2}$ (cap exactly at 101), the
  unequal-state table, the run lengths 1/2/3, the tick-3 example (27, 81, 145), the recurrence
  $S_j=[101](1-S_{j-3})$ and $7/36$. The full-cycle argument on $3^t$ uses $v_2(3^{2^r}-1)=r+2$ correctly.
- **§3** and **§4** hold as written. The pair word fixes $K \bmod 4$. Unequal $K$ forces remainders more
  than $1/2$ apart, which persists. Three histories cannot fit. $2D_{t+1}=3\sigma D_t$ forces $D=0$.
- **§5** holds given Theorem 1.1. The pieces stay disjoint, at most $2k+2$, and
  $T_t=2a_t-m_t+2b_{t+1}-3b_t$ checks.
- **§6** holds given Theorem 4.5. The derivation $\|(3/2)^c-(3/2)^a\|<2^{-i}(2/3)^k$ checks for both signs, and
  so do the pigeonhole and the odd-numerator step.

COMPUTED ([mahler_checks.py](mahler_checks.py)):

- **§2.** The mismatch rate is 0.19379 over 784,000 fair digits ($7/36=0.19444$). Over a full cycle of $3^t$
  at depth 14 it is 0.19458.
- **§4.** There are at most 2 carry histories per pair word: 1 ordinary and 2 signed, for $t<3000$ and
  $k=4$ to $16$.
- **§5.** At most $2k+2$ T-words per joint word and phase; the largest count seen is 6, for $k=4$ to $20$.

I found no gap. By METHOD §5 this read can promote §§2–4 to PROVED, and §§5–6 to PROVED relative to the two
cited theorems.

## 7. The other leg of R217: the correction history

Put $y_t=X_t/2^t$ and let $g_t$ be its fractional part. Then $g_{t+1}=\{(3g_t+O_t)/2-\beta_t\}$, where
$\beta_t$ is the fractional part of $B_t/2^t$. It is read from the 101 left ends at depths below $t$, east of
the centre.

gptM5's interval count needs each tick to add a bounded number of pieces. An unknown rotation $\beta_t$ can
split every piece once for each value $\beta_t$ takes. A sufficient restriction is that $\beta_t$ be a
bounded-window function of the observations; nothing we know supplies one. §4 closes coexistence without it,
so I did not pursue it. PROOF-SKETCH.

## 8. What this teaches, and what next

Pairing two readings of the same row does not split Problem 1 into a dynamic leg and an arithmetic leg, as
the Mahler model suggests. For the binary digit, the difference from the centre is governed by the run law,
which makes the comparison a Jen-type statement. `masked_obstruction` and `window_periodic` say which readings
can avoid this.

Open, for the next block:

- **A reading of the in-between kind.** Candidates are a one-phase restriction from §5, or a threshold reading
  $c\ \mathrm{xor}\ [E<\kappa]$ from §1 for an offset strictly between $L_t$ and $0$. In each, ask whether the
  run law and the known W2 constraints decide it.
- **What fixes $\lambda$ under W2.** The one-phase questions turn on the new run lengths.

**Prior art** ([P142](../../../../PRIOR-ART.md)).

- **Known.** Jen's `not_adjacent`, and the kit's `Rule30MaskedJen.masked_jen`, which gives §4's second and
  third proofs in a few lines. That the sign of a base −2 numeral is the sign of its top digit is standard.
- **Related on the portal.**
  - R30-20261130-2a093b reads centre runs through the nearest eastern black cell
    ($3U-(-2)^D$, `white_order`).
  - R30-20261204-2d9ea1 has the step after a black eastern cell (`actual_east_if_black`), the row $\ell=0$
    of §2.
  - R30-20261215-bc433f bounds eastern discrepancy under a proposed centre period.
  - R30-20261124-6af182 is the one-phase result above.
- **Not found.** The binary digit of the row integer as a second reading, the white-run parity, and the
  theorem of §4 appear nowhere I searched. That was the project record, the 619 portal entries (18:58 UTC),
  the kit's open PRs and a web search.
