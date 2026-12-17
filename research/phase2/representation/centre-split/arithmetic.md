# Carrying a row across a change of colour

[Overview and tests](README.md) · [forecast.py](forecast.py) · [east.py](east.py)

**PROOF-SKETCH** unless identified as kernel checked or computed. The hypotheses
below concern a row already in hand. Sites increase eastwards. Write $x_i(u)$
for the bit at site $i$ after $u$ more steps, and omit $u$ at the start. One step is

$$x_i(u+1)=x_{i-1}(u)\oplus(x_i(u)\lor x_{i+1}(u)).$$

## 1. Read the first change from opposite ends of two numbers

Write $q=-2$, $W=\sum_{k\ge0}x_{-k}q^k$ and $E=\sum_{i=1}^t x_iq^{t-i}$.
Use finite white padding and keep the width $t$. Let $v_2$ count factors of two,
with $v_2(0)=\infty$. Two base $-2$ words first differ at the exponent
$v_2$ of their difference. Indeed after the common low part cancels, division
by that power of $q$ leaves an odd integer. The same argument works modulo
each power of two for infinite reference words with odd denominators.

For $E\ne0$ let $j$ be the leading exponent. The lower terms of like sign add
less than $2^j/3$ in magnitude and those of opposite sign less than $2\cdot2^j/3$.
Thus $2^j<3|E|<2^{j+2}$ and the sign determines the parity of $j$.
Take the largest exponent at most $\lfloor\log_2(3|E|)\rfloor$ with that
parity. The first black to the east is at $D=t-j$. Use $D=\infty$ for $E=0$.

The run lasts $r$ ticks including now. Its first opposite tick is offset $r$.

| Pin | Template for a constant pin, bit at distance $k\ge0$ west | Exact $r$ |
|---|---|---|
| Black | $[k\text{ even}]$ | $v_2(3W+1)$ |
| White, finite $D$ | $[k\ge D] [k=D\text{ or }k\text{ odd}]$ | $v_2(3W-a_Dq^D)$, where $a_D=-1$ for odd $D$ and $5$ for even $D$ |
| White, empty east | All zero | $v_2(W)$ |

Under a white pin, +1 is black exactly from offset $D-1$ onwards for the
duration of that pin. Before reaching +1 the leading eastern black advances one
place per tick, then the OR holds it there. For a black pin the OR at the pin
is already one. To check the templates, at offset $u$ use the same black word,
or for white put a one at $k>0$ precisely if $u+k\ge D$ and either $k$ is odd
or $u+k=D$. Substitution gives the rule at every western site and at the pin.
The first mismatch from this reference moves right one site per tick by the
left XOR, so its distance is $r$. [west_triangle](Boundary.lean) checks the
template throughout the triangle up to and including the mismatch ray.

The black template sums to $1/(1-q^2)=-1/3$ in the 2-adics. The white one sums to
$q^D/(1-q^2)$ for odd $D$ and $q^D+q^{D+1}/(1-q^2)$ for even $D$. Clearing the
odd denominator gives the table. For a white pin with first western black at
distance $d$, unequal $d,D$ give $r=\min(d,D)$ and equal finite distances give
$r>d$. For a nonzero finite row, all runs end. The expressions for black and
finite $D$ are nonzero modulo three, the remaining nonempty west gives $W\ne0$,
and the two outer black edges propagate outwards, preserving nonemptiness.

**Credit.** The constant templates and their triangular uniqueness are known.
See Perez Morales's [CenterRuns](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30CenterRuns.lean)
and onebluecloud's [RunReadoutFactors](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30RunReadoutFactors.lean),
which credits David Condrey for the templates. We consulted [Condrey's abstract](https://arxiv.org/abs/2609.09431)
and used the actual kit source for the mathematical comparison. The kit's $U$
uses positive powers of two. The coefficient for even $D$ here comes from the
negative base. Quint's [NullStokesAndTwins](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30NullStokesAndTwins.lean)
gives the western bijection for fixed east. [Inverse.lean](Inverse.lean) allows
the east to vary while the specified observations agree.

## 2. The western row at the change

**KERNEL CHECKED** in [Boundary.lean](Boundary.lean), including the last-tick
exception. Discard the matched digits and the first mismatch from $W$. Call
the remaining word $A$, with $x_{-r-1}$ at its low end. We can advance that tail
by the same operation used at the right edge of the entire pyramid. For raw
packed bits the operation is

```text
F(y) = y XOR ((y << 1) OR (y << 2)).
```

For signed values it is [S45's](../signed.md) $3Y-2B(Y)$ where $B$ places a
one at the western end of each 101. In what follows capital $F$ acts on the
digits, and a valuation uses the **signed value** of the resulting digits.

Attach $n$ extra low digits to $A$, obtaining $Y$. The list in the table runs
from low to high, so its first entry is the new units digit. After applying
$F$ exactly $r$ times, strip those $n$ digits. The remaining digits are sites
$-1,-2,\ldots$ at the switch, with one indicated exception. The new pin is $1-c$.

| Initial case | Extra low digits | $n$ | Correction after stripping |
|---|---|---:|---|
| White, $D>r$ including infinity | 1 | 1 | None |
| White, $D=r$ | Empty | 0 | None |
| White, $D=r-1$ | $1,p$ with $p=[r\text{ even}]$ | 2 | Flip the first retained digit |
| White, $D\le r-2$ | $1,p,p$ with $p=[r\text{ even}]$ | 3 | None |
| Black | $1,p,p$ with $p=[r\text{ odd}]$ | 3 | None |

For the proof set $B_j(u)=x_{u-r-j}(u)$ for $j\ge-1$. One physical tick gives, for $j\ge1$,
$B_j(u+1)=B_j(u)\oplus(B_{j-1}(u)\lor B_{j-2}(u))$. This is $F$ driven by the
pair $B_0,B_{-1}$ on and beside the mismatch ray. Put $k=r-u$. The two template
values, flipping the one on the ray, give respectively $10$, $00$,
$([k\text{ even}],1)$, two copies of $[k\text{ even}]$, or two copies of $[k\text{ odd}]$.
In the third case only, at $k=1$ the actual pair is $00$ instead of $01$.
The low digits in the table generate precisely these driving pairs because
a low one persists and flips each of the next two digits. The lone missing
input on the last tick flips $B_1$ only. This is the `driving_pair` and
`break_west` argument. Compare Nersissian’s [DepartureClock](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30DepartureClock.lean)
after Söderman for a two-step clock under a fixed white boundary.

## 3. A second length and a way to skip

On a white start the next run is black. On a black start assume for this
formula that the east at the white switch begins `01`. This holds if it did
initially, or after nine black inputs by [nine_black](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30FiniteBlackRuns.lean).
Write $Z$ for the signed reading of $F^{r+c}(Y)$. The next length is

$$s=v_2(3Z+C_n)+1-n.$$

| $n$ | Target digits starting at units | Target value | $C_n$ |
|---:|---|---:|---:|
| 0 | 010101… | $2/3$ | −2 |
| 1 | 101010… | $-1/3$ | 1 |
| 2 | 11110101… | $17/3$ | −17 |
| 3 | 11101010… | $-7/3$ | 7 |

For a white start put the required black template from site −1 outwards
above the final low digits. For $n=2$ those low digits have become 11.
Undo the one retained flip in the target too. This explains the corrected
constant −17 in R231. For a black start the three low digits at the break
are 100 in low-to-high order. The white template for $D'=2$ above them gives
1000110101…. One further application of $F$ sends this word to the last target
in the table. Triangularity preserves the first mismatch. Its exponent is
$n+s-1$ in every case, proving the formula.

For $h$ western digits at the break only $h+n$ low digits of the clock are
needed. The first active digit stays fixed and each higher digit can at most
double the period, since it flips according to the preceding digits. After
removing inert low zeros let $m$ be the active width. The all-zero word is
fixed. Otherwise reduce the exponent modulo

$$2^{\min(m-1,\lfloor(3m+6)/5\rfloor)}.$$

The second bound is bair82's [five_mul_prefix_exp_le](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30OddEdgePeriods.lean).
At fixed precision this cost is independent of $r$ once the input has been
read. For a fixed prepared word and phase, reaching a target prefix is also a
single residue class of clock times or impossible, since the finite clock is
a permutation. The implementation doubles precision until it sees a mismatch.
The bound is exponential in precision and short runs often save no steps.

## 4. The east at a fixed width after a long run

To forecast $h$ more ticks past a change, it suffices to recover the first $h$
cells on both sides of the new pin and evolve that small triangle.
[break_east](forecast.py) uses these cases for $h\ge1$.

- After $r\ge9\lceil h/2\rceil$ black inputs the prefix is 0101…. Apply the
  nine-black result successively at sites $0,2,4,\ldots$. Each new black
  stays black while its driver persists. For shorter runs use the direct cone.
- For white, an empty east stays empty. Otherwise put $\ell=r-D+1$. If
  $\ell\le-h$ all $h$ sites remain white. If $\ell\ge9\lfloor h/2\rfloor$,
  the prefix is 1010… by the same argument applied from site +1, black
  from offset $D-1$ through the switch.
- In the remaining case take $h+\ell$ bits starting at the leading eastern
  black. Follow its moving left edge for $\min(r,D-1)$ steps. Its map on a
  fixed width is $y'_j=y_{j-2}\oplus(y_{j-1}\lor y_j)$, with white padding
  to the left. Find a repeated state among at most $2^{h+\ell}$ states and
  reduce the remaining time modulo its cycle. If $\ell<0$ prepend $-\ell$
  zeros. Otherwise evolve $\ell$ steps with a white pin.

In every branch the amount of evolution at fixed $h$ is bounded independently
of the run length. Obtaining the original row and reading its large integers
still cost work.

## 5. Reading the next eastern distance

Let $b$ be the length of a black run and $D'$ the first eastern black at its
end. Write $G(e)_i=e_{i-1}\oplus(e_i\lor e_{i+1})$ for $i\ge1$, with $e_0=1$.
We need the leading zeros of $G^b(e)$, plus one. For $b\ge9$, $D'=2$.
For $1\le b\le5$ use the following repeating words $T_b$ from site +1 outwards.

| $b$ | Repeated block | Real value $\sum_{i\ge1}(T_b)_i q^{-i}$ | Loss $k_b$ |
|---:|---|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 1 | $-1/3$ | 1 |
| 2 | 001 | $-1/9$ | 0 |
| 3 | 101 | $-5/9$ | 5 |
| 4 | 000101 | $5/63$ | 3 |
| 5 | 110101 | $-11/63$ | 6 |

Let $L$ count the initial matches of $e$ with $T_b$ and $K_b=\sum_{i=1}^b k_i$.
Adding $2/3$ to $E/q^t$ complements the odd fractional positions and gives an
ordinary binary fraction. Do the same to the rational target. The first differing
binary digit therefore gives $L$ using integer arithmetic. Six extra places beyond
the finite width suffice because the targets contain a one in every full period.
The shifted fractions are nondyadic, so no binary endpoint convention intervenes.

**PROOF-SKETCH with finite checks.** Each $G(T_i)=T_{i-1}$. If $G(e)$ agrees with
$T_{i-1}$ for $m+k_i$ bits, $e$ agrees with $T_i$ for $m$. To verify this for
$1\le m\le |\text{block}_i|$, try all four final parent pairs at the right of
the output word. Reconstruct the parents by $e_{j-1}=y_j\oplus(e_j\lor e_{j+1})$
and discard those with $e_0\ne1$. [check_east.py](check_east.py) checks all
19 such lengths. For larger $m$ remove a full recovered block and repeat. Its last
digit is one, restoring the boundary, and its length is a multiple of the output
period. Ordinary forward propagation loses at most one site per step. Together,

$$\max(1,L-b+1)\le D'\le L+K_b+1.$$

Thus after the prefix comparison only input positions
$\max(1,L-2b+1)$ through $L+K_b+1+b$ are needed, at most **31 cells**.
When the left endpoint exceeds one, artificial boundary data outside the window
cannot reach a tested output. The prefix comparison itself can inspect a long word.

For $b=6,7,8$ reverse a block of zeros through $b$ applications of $G$ by the same
four-parent calculation. An empty inverse set excludes that length and every
longer one. Each surviving finite parent can be extended, since all required cells
lie in the recovered cone. The code checks lengths 0 through 18 and obtains sharp
maxima, using the looser bound 18 for its reader.

| Black ticks | Largest $D'$ | Eastern input attaining it, padded with white |
|---:|---:|---|
| 6 | 11 | 0011111111010001 |
| 7 | 11 | 11001001001101000 |
| 8 | 2 | 000000000 |

For any black start, this one distance at the switch gives the next white and black
runs by §§1–3. For a white start, first obtain the white and black lengths $r,s$.
Use §4 to supply as much east at the black start as the distance reader requests.
Accept a tentative prefix match only when the entire input window is available.
Increasing the width terminates on every finite nonzero row, since the true match
against the nonzero periodic word is finite. This gives four changes.

Sometimes even the extra observation is redundant. If $D=r+2$, the east starts
01 when black begins. If $s\ge9$ the same pair is forced at its end. Either way
$D'=2$. If $r-D+1\ge15$, site +1 has been black for at least 15 transitions
up to the start of black. For $s=1,2,3,4$ the next distances are $3,1,5,1$,
and for $s\ge5$ the distance is 2. This uses the local lemmas
`seed_of_black`, `black_run`, `white_run` and `white_val` of Cappallo's
[WhiteEighteenWall](https://github.com/WolframInstitute/Rule30PrizeKit/blob/16a7c7d/lean/Ruliology/CellularAutomata/Rule30WhiteEighteenWall.lean).
For $s\le8$ those lemmas give the delay until +1 is black under a subsequent
white driver. That delay is $D'-1$. One may extend the white driver for this
measurement even if the real white run is shorter. The east at the switch
is already fixed, and the fixed-east western bijection realizes any finite
continuation of the pin history with a suitable west. For $s\ge9$ use the
nine-black result directly.
