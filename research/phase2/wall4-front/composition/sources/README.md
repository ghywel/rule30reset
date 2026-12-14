# Where the corrections start

[Interactive prediction](../../../../../viz/walls/births.html) · [Original wave law](../README.md) · [Predictor](predict.py) · [Checks](check.py) · [Leading edge](Births.lean) · [Period argument](Schedule.lean)

**R163–R166, 14 December 2026.** At a fixed distance behind the right edge we can predict
both a new correction at a chosen tick and the next one after it. Neither operation requires
building the intervening rows. The cost of constructing the formula grows with the distance
from the edge. A single correction for a suitably spaced pair of flips gives the centre of
the original pyramid exactly. A general fast solution for arbitrary pairs would therefore
reach Problem 3.

## What is being predicted?

Start with two rows, the original $x$ and an edited copy $y=x\oplus d$. Use one separate
wave for every flipped site. At later times each wave describes the difference caused by
its own single change on the original evolving background. Write $D_t=F^t(y)\oplus F^t(x)$
for the actual joint change at time $t$. For the list of current waves $w$ and
$Q(v)_i=v_i v_{i+1}$, [R162](../README.md) gives the sites to correct on the next tick:

$$
 B_{t+1}=Q(D_t)\oplus\bigoplus_w Q(w).
$$

Launch **one single-site wave per set bit** of $B_{t+1}$ in addition to all the existing
waves. This choice matters. Combining several waves into one would change the list of
internal products. The question here concerns the birthplaces of the new waves. A previously
emitted wave can keep travelling on a tick with no new births. The accumulated error in
simply adding the original waves is another observable.

Fix a common right bound $R$ for both starting rows. At tick $h$, depth $j$ means the site
$R+h-j$. Define $C_j(t)=B_{t+1}(R+t+1-j)$ with **parent time** $t=h-1$. A vertical strip
in the viewer follows these moving positions. The two inputs to $Q$ are at depths $j-1,j-2$
at parent time $t$.

## The actual seed, with no arbitrary edits

Take the changes from the singleton to its next row, so $R=1$ and the flips are at $-1,+1$.
Write $a,b,c,e$ for the four low bits of $t$, with $a$ the units bit. A 1 in this table
means a new wave is born.

| Depth | Birth test | Repetition from tick 1 | Least period |
|---:|---|---|---:|
| 0, 1, 2 | Never | `0` | 1 |
| 3 | $a$ | `01` | 2 |
| 4 | $b$ | `0011` | 4 |
| 5 | $b \lor c$ | `00111111` | 8 |
| 6 | $e\oplus(c\land\neg a\land\neg b)$ | `0000100011110111` | 16 |

The same expansion at **any** starting age $n$ uses $R=n+1$. At depth 2 read bit 0
of $n$, at depth 3 read bit 0 of $n\lor t$ (bitwise OR), and at depth 4 read bit 1
of $n+t$. The last formula needs the carry. For example $n=t=1$ gives a birth at depth 4.

Here is a short derivation. Relative to $R$, the unedited row at elapsed time $t$ has
depths 0 through 3 equal to $(0,1,u,u)$ with $u$ bit 0 of $n+t$. The next depth is
bit 1 of $n+t$. Shifting the age by one for the edited row gives joint changes
$(1,u,1,v)$ where $v$ is bit 1 of $n+t$. The initial depth-0 wave begins
$(1,a,0,\ldots)$. The depth-1 wave is present only at odd $n$, when its depths 1 through
3 read $(1,a,0)$. These follow by the triangular update below. Every wave launched at
depth 2 has a 1 at depth 2 and zero at depth 3 because background depth 1 is black.
Deeper launches cannot cover the pairs in question. Subtracting the internal products
therefore gives $u\oplus a$, $u\oplus ((n\bmod 2)a)$ and $v$, respectively.

The table's deeper entries come from the finite coefficient calculation below. In particular
depth 6 has surviving indices $4,5,6,7,8$. Two hand predictions failed in R163. Using XOR
for the age would drop the carry, and keeping only $4,7,8$ would give the wrong answer at
$t=5$. The original test at commit `ba83ae2` records the age mistake. R164 retains the
distinguishing case.

## Exact calculation by depth

**PROOF-SKETCH, checked within this session.** Let $X_j(t)$ be the unedited physical bit at depth $j$
and set negative depths to zero. In moving coordinates the rule becomes

$$X_j(t+1)=X_j(t)\oplus (X_{j-1}(t)\lor X_{j-2}(t)).$$

Each depth can be computed from the two shallower ones. An impulse launched at depth $k$
stays at or behind $k$ because nothing can move east faster than the frame. Let $A_j(t)$
be the product of the two joint damage bits at $j-1,j-2$ XOR the corresponding products
of each of the **original** impulses. Let $K_{jk}(r,t)$ be that product for one impulse
launched at depth $k$ at tick $r+1$, observed at $t$. Now separate every wave by its origin:

$$
 C_j(t)=A_j(t)\oplus
 \bigoplus_{k=0}^{j-2}\ \bigoplus_{r=0}^{t-1} C_k(r)K_{jk}(r,t).
$$

At depths 0 and 1 there are no births. A single wave has to reach both factors of the
product, so an emission at $k>j-2$ cannot contribute. This is a **linear recurrence in
earlier emissions** once the physical background and the original changes are fixed.
The apparent loop through time can be summed symbolically in increasing order of depth.

### Summing all the launches without visiting their ticks

Use $N_i(t)=\binom{t}{i}\bmod 2$. This tests whether all 1 bits of index $i$ are also 1
in $t$. Multiplication takes the bitwise OR of indices and prefix summation increases the
index by one. These are the kit's [Mahler–Lucas rules](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MahlerLucasEastAlgebra.lean).
See also [Nersissian, ``2–3](https://arxiv.org/pdf/2609.25077) on physical diagonals and
the distinction between evaluation cost and construction cost.

- `trace` integrates the physical update in this basis by depth. It constructs both original
  and altered rows as functions of time, so $A_j$ is a polynomial in $t$.
- `emitted` needs two times. A wave is zero for depths less than $k$ and one at $k$.
  For each deeper position it starts at zero at time $r+1$. If $u,v$ are its two
  shallower bits and $p,q$ the corresponding physical bits, its increment is
  $u\oplus v\oplus uv\oplus uq\oplus vp$. Integrate each term in the basis
  $N_a(r)N_b(t)$ using
  $$\bigoplus_{z=r+1}^{t-1}N_b(z)=N_{b+1}(t)\oplus N_{b+1}(r)\oplus N_b(r).$$
  This is used only for $r+1\le t$. Multiply the two resulting adjacent wave bits to get $K$.
- `collect` multiplies a kernel term by the earlier birth term $N_c(r)$ and sums all its
  possible launch times in one operation:
  $$\bigoplus_{r=0}^{t-1} N_c(r)N_a(r)N_b(t)=N_{((a\lor c)+1)\lor b}(t).$$

Repeated indices cancel in pairs. Induction on depth now proves that the program returns
the exact finite set $S_j$ of surviving indices for $C_j$. For dense products the Python
version also uses a packed subset transform. At submask $m$ the transform gives the XOR of
the coefficients contained in $m$. This converts OR multiplication to pointwise AND and
is its own inverse modulo two, since a proper submask occurs an even number of times in
the double transform.

### The next hit, including after a very large time

At elapsed tick $h$ test membership of the indices in $h-1$ and take their parity.
For nonempty support the first birth is at $1+\min S_j$. At smaller parent times all
terms vanish, then precisely that smallest term fires. The least period is the smallest
power of two **strictly greater** than the largest index (period one for empty support).
Only that many phases can matter. If the largest bit occurs, flipping it changes a nonzero
polynomial in lower bits, which is nonzero somewhere by the same minimum-index argument.
Thus half the proposed period cannot work.

To find the first birth **after** tick $h$, search parent times starting at $h$. Split
the rest of the period into aligned blocks of power-of-two length. A block fixes the
high bits. Discard a term requiring a high bit that is off, erase the fixed bits from
every other term and cancel equal remainders. An empty result skips the entire block.
Otherwise the smallest remaining index gives the first hit within it. At most
$\log_2 P+1$ blocks suffice for period $P$, including a wrap to the next period.
`next_birth` implements this search. For a strip, take the minimum over its depths.

### A bound before calculating the formula

**PROOF-SKETCH with kernel-checked summation step.** Let $L(n)=\lceil n/2\rceil+
Q_0(\lfloor n/2\rfloor)$ be the kit's [prefix bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30RecordCharge.lean#L226).
For $j\ge 2$ put $P_j=2^{L(j-1)}$ and set $P_0=P_1=1$. Then

$$ C_j(t+2P_j)=C_j(t)\qquad(t\ge 0). $$

Depth 0 is constant, say $c$. Pack physical depths $1,\ldots,j-1$ as $j-1$ bits.
Their gates are the constant $c$, then $u\lor c$, then ordinary OR. Thus the kit's
[`prefixExp_le_B`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateClocks.lean#L473)
makes $P_j$ a period for every physical prefix involved, including after a flip that
changes $c$. It follows that $A_j$ has period $P_j$. For $K$, take the physical prefix
at $r+1$, flip one bit, and advance the resulting prefix by $(t-r-1)\bmod P_j$ steps.
This extends the kernel to all integer phases with period $P_j$ in **each** time
variable separately. Only $r<t$ enters the actual calculation.

For $k\le j-2$, $2P_k$ divides $P_j$ by the ceiling term and monotonicity of $Q_0$.
So, by induction, every sequence being summed in $r$ has period $P_j$. Shifting $t$
by $2P_j$ leaves old summands unchanged. The additional terms come in two identical
blocks and cancel. [`SourceClock.schedule`](Schedule.lean) checks this last induction
given the recurrence and period hypotheses. The physical identification is a hand proof.
The period budget is $2^{j/2+O(\log^* j)}$, with no transient. The bound can be loose.

## Why a linear rule is possible, and what it costs

**PROOF-SKETCH, checked within this session.** On a prefix of $j$ positions retain a measurement
for each nonempty set $S$ of positions:

$$M_S=\prod_{i\in S}D_i\oplus\bigoplus_w\prod_{i\in S} w_i.$$

Singleton measurements vanish because the waves add to the truth. The adjacent-pair
measurement is exactly a correction. For $|S|\ge2$, newly added one-site waves contribute
zero to that product. Substitute the single-wave update $H_X(w)$ from R162 into the
product, expand with Boolean squares reduced, and replace each monomial in the wave
bits by its $M_S$. Every term contains a wave variable. Include the products
$X_T M_S$ with any set $T$ of physical positions, updating the background by the
physical rule. The resulting transformation uses XOR alone and is independent of time.
There are at most $2^j(2^j-j-1)$ such coordinates. This explains how extra information
can give a simple rule at substantial cost.

By contrast, even the whole recent sequence of correction rows cannot serve as a fixed
memory by itself. Take the seed and pairs $\{-2r-1,0\}$ and $\{-2r-3,0\}$.
All positive-time correction rows through tick $r$ are empty for both. Their next rows
differ by the first-meeting formula below. This excludes any fixed recent history with
no retained initial mask or additional state, even if the tick number is given.

## First meeting and centre readout for the very same pair

On the seed, erase site 0 and turn on site $-m$ for $m>0$. Let $r=\lfloor m/2\rfloor$.

**PROOF-SKETCH, checked within this session.** The first new correction occurs at tick $r+1$.
This includes separations of any size, with no formula construction.

| Separation | All sites at that first tick |
|---|---|
| $m=2r+1$ | $-r-1$ |
| $m=2r$, $r$ even | $-r$ |
| $m=2r$, $r$ odd | $-r-1$ and $-r$ |

Before parent time $r$, the two cones are too far apart to be neighbours. The right
wave, from erasing the seed, is exactly the seed pyramid. The left wave reaches its
eastern tip $-m+r$ with certainty. For odd $m$ the tips are neighbours at parent time $r$.
For even $m$ they coincide at $-r$. The seed is black there and one site to its right
(the first two cells stay black after tick one by the rule). The left wave is present
one site inside its eastern tip exactly when $r$ is odd. That bit starts at zero and
toggles once per step because the site beyond the tip in the unedited row is still
white for all $s<r$, by $-2r+s+1<-s$. The two possible cross products give the table.
For example, at separation one million the first birth is at tick 500,001 at site −500,000.

**KERNEL CHECKED for the recurrence in [Births.lean](Births.lean).** Write $B_h^d(i)$ for
an emitted bit at tick $h$ and site $i$ with initial mask $d$ on the same original row.
Toggling one extra initial site $a$ gives

$$
 B_{t+1}^{d\oplus\delta_a}(a+t)\oplus B_{t+1}^d(a+t)=D_t^d(a+t+1).
$$

The extra flip changes the joint damage at its leading edge $a+t$ and leaves the next
site untouched. Its internal product there vanishes. Earlier corrections changed by this
flip have their own fronts strictly behind that edge, by induction. The only surviving
change in the birth formula is therefore the neighbouring damage.

Here is the link between the Lean specification and the wave lists. Initialise `p` with
the XOR of the internal adjacent products of each original single flip at all observation
times. For $t\ge n$, `past x y p n t` is the XOR at $t$ of internal products of all waves
born through $n$. At $t=n$, `all_ticks` in R162 identifies their total with the two-row
difference, giving exactly `output`. Advancing $n$ appends `batch` for all set bits of
that output. Its spatial interval contains every source that could reach the site at $t$.
This proves the correspondence by induction for the specified one-impulse-per-bit list.
The Lean theorem `leading` allows arbitrary initial `p`, with the corresponding extra
single product supplied on the edited side.

A lone flip at $b$ produces no births. For two distinct flips $a<b$ the next correction
at $a+t$ is just the isolated damage from $b$ at $a+t+1$. Take $b=0$ on the seed.
Erasing the seed makes the comparison orbit all white. Setting $a=-t-1$ yields

$$\boxed{ B_{t+1}^{\{-t-1,0\}}(-1)=X_t(0). }$$

We can even leave the seed black. With $b=t+1$, two experiments that only turn white
sites black give

$$
 X_t(0)=B_{t+1}^{\{-b,b\}}(-1)\oplus B_{t+1}^{\{-2b,-b\}}(-b-1).
$$

The two edited two-seed rows in the isolated responses are translates, so those readings
cancel. The other unedited reading at $-b$ is outside the cone. Lean checks both formulas,
`centre` and `centre_keep`, and `natural_edge` for the actual seed pair.

These reductions **vary the flip positions with the requested time**. They do not settle
a fixed pair's behaviour at the centre or prove a computational lower bound. For the
one-query reduction $R=0$, so the requested site at tick $t+1$ lies at depth $t+2$.
The increasing depth is exactly where fixed-depth precomputation loses its advantage.

### Interaction order on arbitrary masks

For a fixed physical background, the R162 sum writes $D_h$ as $B_h$ plus a linear
combination of older births, including $B_0=d$. The single-response coefficients are
independent of $d$. The kit's [degree theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/equivalents/Rule30Equivalents/AlgebraicDegree.lean#L571-L583)
gives degree $2h-1$ for $D_h(i)$ over all initial mask bits when $h\ge2$, since translation
by a fixed input preserves the top degree. $B_1$ has degree two. By induction all older
terms have lower degree, so $B_h(i)$ itself has degree $2h-1$. For $h\ge3$ the unique
top monomial uses all sites from $i+2-h$ through $i+h$. This is a statement about
varying masks. It is compatible with simple schedules on specific inputs.

## Reproduce the checks

In this directory, Python 3.10+ without dependencies:

```sh
python3 check.py
python3 predict.py 1000000000000000000000000000037 --depth 16
python3 predict.py 57 --age 23
python3 predict.py 12 --masks 0b10 0b101
```

The default uses the seed's first changes, with $R=1$. For `--age n` use $R=n+1$,
and `--masks X FLIPS` takes explicit bit masks with $R=0$. Bit $j$ means site $R-j$
initially. The next-tick column is the **next elapsed tick** at that moving depth.
The web version displays through depth 12. The Python depth is configurable and can
be expensive to increase.

**COMPUTED by gptM5 on the M5.** At $10^{30}+37$ the first pair has births at depths
**5, 6, 8, 9, 13, 15, 16** in the 17-position strip. This is an evaluation of exact
coefficients. The independent direct simulation compares all four-site row and flip
pairs for 32 ticks, 16 natural masks for 64 ticks and the seed pair for 128 ticks.
The tests also check 64 first meetings and both centre reductions, 1,280 triples for
the general leading difference, 2,048 next-hit queries and 256 small packed products.
The browser was compared with direct propagation on 13,312 positions and the next-hit
search with one-period scans. R163–R165 in the [ledger](../../../../../CHAT-LEDGER.md)
record the predictions, corrections and hashes.

For Lean 4.35.0 use the [R162 build](../README.md#verification) with `Composition.olean`
and kit `4eb0a06` on `LEAN_PATH`. Include this directory on that path as well. Run
`lean -o Births.olean Births.lean` and `lean -o Schedule.olean Schedule.lean`, then
`leanchecker Births` and `leanchecker Schedule`. Both passed. The symbolic program,
the identification of the physical prefix periods and the first-meeting table have
hand arguments above, separate from the kernel checks. No prize or priority claim.
