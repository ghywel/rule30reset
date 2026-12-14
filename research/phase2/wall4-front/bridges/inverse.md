# What has to survive a scan through k earlier rows?

**PROOF-SKETCH, pending a carrying read.** The exact state count for reconstructing a whole
column of inverse registers is a Wall 4 word count. It gives a smaller starting set for the
[joint scan](../../../m29/strip-carry.md) in the [every-k argument](../../../m29/every-k-chain.md).
It also distinguishes the cost of reconstructing all the registers from the question of
whether the scan ends at the true edge.

## One layer as an interaction test

Read a row from east to west. Given two parental guesses, eastern $u$ and current $v$,
reading a child bit $z$ updates the pair to

$$T_z(u,v)=(v,z\oplus(u\lor v)).$$

Write $A=00$, $C=10$ and $E=\{01,11\}$. A black input cycles $A\to E\to C\to A$.
A white input fixes $A$ and sends $C,E$ to $E$. This is the known
[three-class reset calculation](../../../m29/strip-carry.md#how-much-one-layer-reset-words-explain).

Start with a white input. One more common symbol makes all **three nonzero** starting
pairs agree. Therefore every later register bit $f$, including either bit at that step, obeys

$$f(u,v)=f(0,0)\oplus \delta (u\lor v),\qquad
\delta=f(0,0)\oplus f(1,0).$$

The effects of the two separate flips of $00$ are identical. Their XOR always predicts
zero change. The entire joint effect is the mixed difference
$f(0,0)\oplus f(0,1)\oplus f(1,0)\oplus f(1,1)=\delta$. Both register bits have zero
mixed difference exactly when the four starts have merged. This measures the interaction
at the end of an inverse scan. [R162](../composition/README.md) tracks forward waves.

Between successive white inputs, encode the classes immediately after white as $A=0,E=1$.
Reading $m$ black inputs and the next white has three possible actions on that bit.
The run between the two whites is called a reset when $m$ leaves remainder 1 modulo 3.

| $m$ modulo 3 | Action |
|---|---|
| 0 | Keep |
| 1 | Set to 1 |
| 2 | Complement |

Consequently an interval between white wheels, read from deeper to shallower, acts by
$b\mapsto\alpha b\oplus\beta$. The coefficient $\alpha$ survives precisely when that
phase has no reset. In a miss, $\beta$ is the parity of the number of runs of length 2
modulo 3. A wheel is a fixed depth from the moving left edge. For a permanently white
wheel $J\ge2$, the physical bit just after reading it is the previous tick's colour
at wheel $J-1$. Indeed the two previous colours at $J-1,J-2$ must agree by the wheel
rule. Thus a miss transports that physical source bit from the deeper white wheel
to the shallower one with the indicated parity.

The physical transfer and the chosen phase's short reset test are **KERNEL CHECKED**
in [ClockBirth.lean](ClockBirth.lean), `transfer` and `prescribed`. See the
[two boundary corrections](README.md#the-doubling-step-on-the-chosen-tick).

Across consecutive intervals the coefficients multiply. After the final white, one extra
symbol makes the mixed difference of **each** register bit equal this product, since
$T_z$ sends $A$ to $(0,z)$ and $E$ to $(1,\neg z)$. Wall 3's two-interval condition
requires this product to vanish on the **prescribed phase**. This test alone does not
force it to vanish.

## All layers together

Fix $k\ge1$. A physical register at site $i$ records the colours
$(r_t,c_t)=(X_t(i+1),X_t(i))$ at times $0\le t<k$ of one full-line evolution.
The input is the top bit $z=X_k(i)$. Put $c_k=z$ and $a_t=c_t\lor r_t$. The next
raw register, now at $i-1$, has entries

$$ (c_t,w_t),\qquad w_t=c_{t+1}\oplus a_t. $$

This is the [M34 scanner](../../../m29/claudeM5_strip_capacity.py) in chronological order.
Its reduced state is the word $q=((c_t,a_t))_{t<k}$ of three-class readings.
Let $Q_k$ contain exactly the physical reduced states.

**Any prescribed input word is possible from every such state.** Take $i=0$. The two
columns through time $k-1$ use only the $2k$ bottom cells in $[1-k,k]$. At each site $j$,
$X_k(j)$ is $X_0(j-k)$ XOR a function of the cells strictly to its east. This follows
by induction from the Rule 30 update. Hence input sites $0,-1,-2,\ldots$ successively
fix fresh bottom bits $-k,-k-1,-k-2,\ldots$. They preserve the chosen entrance.
Every path starting in $Q_k$ therefore has a physical realization. This is exact for a
finite input band with unspecified exterior. A specified deeper history can restrict the
entrances further.

**Exact state count.** Let $N(n)$ count all physical length-$n$ traces of adjacent
columns. Then

$$\boxed{|Q_k|=N(k+1)/4.}$$

Given $q$, choose $c_k,w_k$ freely by the same fresh-bit argument. These two bits
and $q$ determine the entire trace $(w_t,c_t)_{0\le t\le k}$. Conversely that trace
recovers $q$ using $a_t=w_t\oplus c_{t+1}$. This uses the
[K135 pair encoding](../../pair-rate/README.md). For either fixed next symbol $z$,
even the next raw register by itself recovers $q$ given $z$. So this many states are
necessary and sufficient for a deterministic scanner that emits the **full register
after every symbol**, including the first. A yes/no decision about coalescence may
require less information.

For example, [I445's count](../../pair-rate/intel/physical-counts.tsv) gives
$|Q_{28}|=85{,}444{,}954{,}748/4=21{,}361{,}238{,}687$. By
[S20](../../../rule4/k83b/LeanK83B.lean), $\log_2|Q_k|/k$ tends to the topological
entropy. Every $c$ word occurs by fresh western inputs, so $|Q_k|\ge2^k$.
The [Lean cover](../../../rule4/k83b/LeanK83BCover.lean) gives a constant times
$(1679211/714866)^k$ as an upper bound. The stronger
[width-14 computation](../../../rule4/k83b/claudeM5-k83b-read.md) puts the limiting
rate below 1.143992 bits per layer. The fair-measure entropy bound does not bound
this worst-case state count.

**Construction and sharp diameter.** Generate $Q_k$ from the all-white state by
following both letters until no new states appear. Any initial and final pair traces
can be placed $2k$ sites apart because their bottom intervals $[1-k,k]$ and
$[1-3k,-k]$ are disjoint. The resulting top word joins the two states in $2k$ steps.
This proves completeness and gives two transitions per state, each taking $O(k)$
bit operations to form.

No smaller diameter works. A length-$k$ all-white pair trace forces its entire
bottom interval white. Two adjacent white cells that remain white on the next tick
force both outside neighbours white on the earlier tick. Repeat on successively
wider white intervals. The state $A^{k-1}E$ in chronological order instead forces
bottom cell $1-k$ black. For $k>1$ the first $k-1$ pairs force $[2-k,k-1]$ white
and the final current bit is the XOR of $X_0(1-k)$ with zero. For $k=1$ this is
immediate. A singleton at $1-k$ realizes the state. At every distance $0\le m<2k$
the target white interval $[1-k-m,k-m]$ still contains $1-k$. Thus the shortest
path from this state to all white has length $2k$.

## What an edge certificate can keep

Run the joint scanner from all of $Q_k$, retaining the image set after each letter.
If the last letter is the black left edge at site $e$ and the exterior to its west is white,
the exact earlier edges are $e+k-t$ for $0\le t<k$ precisely when the final
register at sites $e,e-1$ is all white. White inputs continue that state indefinitely,
and a leftmost black moves one site west each tick. This establishes the criterion
for every physical completion of the given band with that white exterior.

To test whether a word synchronizes, view its final register as a
function of the $2k$ bottom cells. It is constant iff flipping any one of those
cells has zero effect on every background, since the binary cube is connected.
The fresh western bits must be solved again to keep the input word fixed. This is
a constrained damage experiment. To certify the white target, also check one output.

There is a width comparison even with **arbitrary** artificial entrances.
After $k-1$ letters all their states are physical. Extend the top word to the west
arbitrarily and continue the scan. Each constructed layer now satisfies the forward
rule at every site $i\le0$. For the pair at $1-j,-j$ after $j\ge k-1$ letters,
the easternmost output site required to verify the $k-1$ updates is
$1-j+(k-2)\le0$ when $k\ge2$. Complete the bottom row arbitrarily farther east.
For $k=1$ every entrance was already physical.

Thus if a width-$w$ edge word takes all physical states to white, **any** extension
by $k-1$ letters at the deep end takes every artificial entrance to white.
Conversely a certificate for all artificial starts covers all physical ones at the
same width. This compares two full joint-register tests. The schedule below discards
correlations between layers. Neither result supplies a uniform width in $k$ for
the prescribed recurrent phases.

## A fair input costs exactly ten letters per scheduled layer on average

Here the top input is a sequence of independent fair bits. What happens when we
read the next layer from the row just reconstructed? Its bits come from that
same input, so independence between layers needs an argument.

Number scan positions $i=0,1,\ldots$ going west. Let $P_0(i)$ be the top input.
At layer $d$ the register just before position $i$ is
$(P_d(i-1),P_d(i))$. Its next bit is

$$ P_d(i+1)=P_{d-1}(i)\oplus(P_d(i-1)\lor P_d(i)). $$

Start layer 1 at $s_1=0$. In layer $d$, read $P_{d-1}$ from $s_d$ through the
closing white of the first reset, consuming $L_d$ letters. Allow all four entrance
registers. With $j=s_d+L_d$, the common current bit is now $P_d(j)=1$. Read the
extra letter $z=P_{d-1}(j)$. The full pair has merged to $(1,1\oplus z)$.
Start the next layer at $s_{d+1}=j+1$, so its first input is $P_d(j+1)=1\oplus z$.
Every layer already cleared stays merged as the scan continues.

Condition only on the input through the closing white, leaving $z$ unexposed.
The reset test stops there without looking ahead. The remaining fair tail starts
at $z$. The map from that tail to $P_d(j+1),P_d(j+2),\ldots$ is bijective on
each finite prefix. The first bit is complemented, and each later bit is the next
fresh input XOR a function of earlier bits. Thus the new tail is itself fair and
independent of the stopped prefix. Induction makes the costs $\tau_d=L_d+1$
independent and identically distributed. Sharing the extra letter with the next
row through its complement is essential to this indexing.

The first white takes two letters on average. Each subsequent trial consists
of a black run, possibly empty, and its closing white. The probability of $m$
black letters is $2^{-m-1}$. Success means $m\equiv1\pmod 3$, of probability
$2/7$. The mean trial length is two, so the expected cost through the first
success solves $b=2+(5/7)b$, giving seven. One extra letter brings the total to ten.

For an exact tail bound put $G(z)=z/(2-z)$ and $S(z)=2z^2/(8-z^3)$, the generating
functions for a trial and its successful portion. Summing over failed trials gives

$$
 M(z)=\mathbb E[z^{\tau_d}]=\frac{zG(z)S(z)}{1-G(z)+S(z)}
 =\frac{z^4}{(2-z)(4-2z-z^3)}.
$$

All raw registers have therefore merged by width $\sum_{d=1}^k\tau_d$.
For $z>1$ sufficiently close to one, the fraction of length-$w$ words that fail
to merge is at most $M(z)^k z^{-w}$. At $w\ge(10+\varepsilon)k$ choose $z$
close enough that $M(z)<z^{10+\varepsilon}$, possible since $M'(1)=10$.
The bound then decays exponentially in $k$.

This is a sufficient schedule for agreement. The joint scanner may merge earlier,
and ordinary agreement need not give a white register. A worst phase of an aged
edge band can be exceptional among fair words. The gap between those two questions
is precisely why a counting bound alone cannot supply Every k.
