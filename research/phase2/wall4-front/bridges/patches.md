# A stripe can carry an arbitrary word into a future row

**PROOF-SKETCH.** Number sites from west to east. Write $X_s(i)$ for site
$i$ after $s$ ticks, with 1 for black and 0 for white. At tick 0, suppose sites
$0,\ldots,26$ alternate black and white, starting and ending black. Let $w$
be the six bits immediately to their west. Then **at tick 32 the same word
$w$ appears at sites 26 through 31, followed by black at 32**. The rest of
the row is arbitrary. Even the bit at site 32 on the starting row is irrelevant.

This gives seven checks on a prediction. If only part of $w$ is known, its
known bits still copy. If all of it is missing, repeated observations one
period apart can still contradict each other. The usual triangle inside this
27-cell block has already vanished at tick 14.

## Exactly what a constant run alone pins

**PROOF-SKETCH.** Suppose the only known cells form a constant run $[L,R]$.
For $t\ge1$ the complete set of universally pinned cells at tick $t$ is
$[L+t,R-t]$ for a white run and $[L+t,R+1-t]$ for a black run. Both intervals
pin white and may be empty. For a black run, the first update gives white
through $R$ because the black cell there masks the unknown eastern neighbour.
The remaining ticks use ordinary propagation through white.

For sharpness, at any $i$ with $i-t<L$ the free leftmost input $X_0(i-t)$
toggles the answer. Farther east than the claimed white-run interval, compare
all white with a single black at $i+t$. It reaches $i$ at tick $t$. Beyond
the black-run interval, compare all black with a row black through $i+t-2$
and white thereafter. Its first update leaves a single black at $i+t-1$,
which likewise reaches $i$. In both comparisons the specified run is intact.
Any extra pins there must use further information, such as its neighbours.

## A finite stripe and its western neighbours

Suppose $X_0$ alternates on
$[L,B]$, with $X_0(B)=1$. Write $A$ for the infinite checkerboard in that
phase. Set

$$H(s)=B+2\lfloor s/9\rfloor.$$

At every $s$ the entire interval $[L+s,H(s)]$, if nonempty, agrees with $A$.
To see this, extend the stripe infinitely far west while leaving its east
unchanged. On the extended row the kit's
[$2/9$ invasion theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MultiStrainHealing.lean#L218-L226)
gives agreement through $H(s)$. Translate its last black cell to $B$.
Everything at or east of $L+s$ is insensitive to the altered western cells.

There is one extra readout whenever $L-1+s\le H(s)$,

$$X_s(L-1+s)=X_0(L-1)\oplus(s\bmod 2).$$

Indeed the leftmost input of a Rule 30 cone enters by XOR. Every later input
agrees with the extended row. Changing the first input toggles the answer,
and $A(L-1+s)=A(L-1)\oplus(s\bmod 2)$. This extends the
[first western pin](pin-waves.md) beyond the ordinary triangle.

The same argument works with any established duration $T(j)$ of black drive
that forces the next $j$ white-black pairs. The extended row keeps $B$ black
forever, so take $H(s)=B+2\max\{j:T(j)\le s\}$. For instance the project's
[`faster_shield`](../../../black-run-transitions/Rule30FastBlackShield.lean#L351-L358)
gives $T(j)=9j-\lfloor j/5\rfloor$. The simpler $9j$ suffices here.

## Replacing the east by one black cell

Take $t\ge1$. Suppose the stripe retains at least one guaranteed site at each earlier tick,

$$ L+s\le H(s)\qquad(0\le s<t). $$

Keep everything through $L$, put a black cell at $L+1$ and set all cells
farther east to white. **At tick $t$ this replacement preserves the whole row
through $L-1+t$.** It gives a rightmost black cell even when the original row
had none.

For the proof put $U_j(s)=X_s(L-j+s)$. The two traces $U_0,U_1$ both
alternate through $s<t$ by the stripe and the extra readout. On the replacement
row the rightmost black cell advances to $L+1+s$. Thus it makes both traces
alternate too, by appearing in their OR terms. They start at the same values.
For $j\ge2$ the exact moving-coordinate rule on either row is

$$U_j(s+1)=U_j(s)\oplus(U_{j-1}(s)\lor U_{j-2}(s)).$$

Induction gives equality through $t$ for every $j\ge2$. For $j=1$ at time $t$
use the extra readout, since $L-1+t\le H(t-1)\le H(t)$.

Checking the stripe condition needs no loop over ticks. For width
$W=B-L+1$ and $t=9q+r$, $0\le r<9$, it amounts to $W\ge t$ if $q=0$, and
$W\ge7q+\max(2,r)$ otherwise. On each block of nine ticks the maximum
required width is at the last tick of the block included in the test.

## Reading out or testing a word

On the replacement row $U_1,\ldots,U_m$ have common period dividing $2^m$
for $m\ge1$. The first two traces $U_0,U_1$ have period two. Each additional
trace XORs in a periodic input and so returns after two input periods.
In particular at $t=16$ a stripe on $0,\ldots,14$ starting black carries
the four bits at $-4,\ldots,-1$ to $12,\ldots,15$ unchanged and pins site 16
black. No table of intermediate rows is needed.

For the six-bit example use the kit's
[`running_spec` and `physical_tower_ceiling`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30MahlerDegreeDynamics.lean#L900-L957).
Our $U_m$ has depth $n=m+1$ from the replacement edge. For
$n\le T_k$, $T_0=1$, $T_{k+1}=2^{T_k}$, a common period through depth $n$ is
$2^{\lfloor(n+k+1)/2\rfloor}$. At $n=7$ take $k=3$ to get 32. The stripe
condition holds with $W=27$, and $H(32)=32$. This proves the opening example.

For a general $t$, reduce it modulo a valid period on the replacement row.
At fixed small $m$ one may tabulate the resulting permutations. In order from
nearest to farthest, each output equals the corresponding initial bit XOR a
function of only the nearer bits and the stripe phase. Thus a complete predicted
word determines the input word uniquely. With a wholly unknown input, **no
single output word can be rejected on its own**. Test it against another time
or an independent pin. For example a black-ending stripe on $0,\ldots,32$
forces the six bits at sites $2,\ldots,7$ at tick 8 to recur at $34,\ldots,39$
at tick 40. Even a one-bit disagreement rejects that pair of predictions.
The finite stripe condition must cover the later tick. The period statement
alone applies to the replacement row.

## Rejecting a proposed two-tick repeat

**PROOF-SKETCH.** Here is another test on a partly known row $x$. The kit's
[`two_tick`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstChecks.lean#L154-L173)
is the following local identity in ordinary coordinates,

$$F^2(x)_i=x_{i-2}\oplus [x_{i-1}=x_i]\, (x_{i+1}\lor x_{i+2}).$$

The three inputs to XOR and multiplication use disjoint bits, so independent
unknowns can be propagated exactly for this one output. For example $10$
ending at $i$ leaves $F(x)_i$ open when the east is unknown, but pins
$F^2(x)_i=x_{i-2}$.

For $R-L+1\ge3$, the repeat $F^2(x)=x$ on $[L,R]$ is possible **exactly**
in the following cases. Each description starts at $L-2$.

* All white through $R+2$.
* Alternating through $R$, with the next two bits arbitrary.
* Alternating through $R-1$, then repeating that last bit at $R$, with at least
  one of $R+1,R+2$ black.
* Alternating through $R-2$ ending black, followed by $1100$.

Indeed a change ending at $i$ forces $x_{i-2}=x_i$, so alternation propagates
back to $L-2$. Take the last such change in $[L,R]$. If the final constant
run has length at least two, the first equal pair requires a black among the
next two cells. If it has length at least three, the next equal pair requires
two whites, forcing a black run of length exactly three followed by $00$.
If there is no change, $x_{L-1},\ldots,x_R$ are equal, and the test at $L+1$
rules out black. The tests at $L,R$ force the remaining cells white. Substitution
verifies each case. Thus an entire two-tick repeat on the line is either all
white or a checkerboard, while a finite predicted repeat has the two additional
boundary cases above. This test concerns horizontal intervals, leaving the
question of a period-two **column** open.
