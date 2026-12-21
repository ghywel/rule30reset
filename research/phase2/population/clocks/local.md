# Which clocks can update from their neighbours?

**PROOF-SKETCH. Hand proofs on finite rows in white space.** A black site carries
$A$, the number of **extra** ticks before it turns white. White has a
separate symbol. A tag $f(A)$ can keep the whole number, clip it, or
merge values in any other way.

Two distinct questions matter.

* If the visible tags are the only state, how far must a site read?
* If each site can keep extra information locally, can it update from
  itself and its two immediate neighbours?

The full clock needs four sites west and one east. **No fixed local
change of encoding can reduce that western speed.** For a short clock
the answer changes.

| Extra ticks kept, $\min(A,K)$ | Least western reach, visible labels only | Fewest states per site with radius one |
|---|---:|---:|
| $K=0$ (colour) | 1 | 2 |
| $K=1$ | 2 | 4 |
| $K=2$ | 3 | 6 |
| $K=3$ | 3 | 8 |
| $K\ge4$ finite | 4 | finite, construction below |
| Unbounded $A$ | 4 | impossible with local encoding |

The bounds allow every valid parent, with one parallel update per Rule 30
tick on the same sites. They make no claim about which parents the
single seed reaches. See [longer forecasts](horizon.md) for a fixed
number of ticks ahead.

## A rule using addition alone on clock values

Write $N=0$ on white sites and $N=A+1$ on black sites, the convention
in [Clocks.lean](Clocks.lean). Use ordinary Rule 30 to decide the child
colour. For a black child at site $j$, the new **extra** count is

| Cause | New $A$ |
|---|---:|
| Survival or birth from a western black | $N(j-2)$ |
| Birth from an eastern black, site $j-2$ black | 0 |
| Same birth, sites $j-2,j-3$ both white | 1 |
| Same birth, site $j-2$ white and $j-3$ black | $2+N(j-4)$ |

These are the [run and gap formulas](../rain/clocks.md) and
[`local_correct`](Clocks.lean#L115-L145). For example a survivor has
white immediately west. Its old $A$ is one if the next site west is
white too, and otherwise two plus that site's $A$. This explains the
first line without subtracting from a possibly saturated value.

Whenever a black input age is needed numerically, we add either one or
three to it. Thus clipping both the input and the answer at the same
$K$ is exact under iteration, as proved in
[`clip_local` and `bounded_run`](Clocks.lean#L198-L220) with cap $K+1$
on $N$. Full residues $A\bmod m$ also update exactly.

## A test for any tagging of ages

An update **closes** at west reach $r$ if the tagged child is a function
of the old tagged sites from $j-r$ through $j+1$. The eastern site is
necessary for colour. Extra eastern input never changes the answers
below since the counterexamples can agree all the way east.

* At $r=1$ closure holds exactly for constant $f$.
* At $r=2$ it holds exactly when $f$ is constant on $[1,\infty)$.
* At $r=3$ it holds exactly when $f$ is constant on $[2,\infty)$,
  **or** when the four classes $0,1,2,\ge3$ have four distinct tags,
  one tag per class.

**Proof for the short reaches.** Put white at $j-1,j$ and black at
$j+1$. The eastern black has age one. The last three lines of the
table can give every age at the newborn, depending on hidden sites
west. Fixing $j-2$ white still allows every positive age. Fixing
$j-3$ black with age zero then allows all ages at least three by
varying the hidden age at $j-4$. All these choices are realisable by
ending an alternating stretch at the chosen black and terminating it
with an equal pair to the west.

At reach three this forces a common tag on $[3,\infty)$. If that tag
differs from $f(2)$, the observer must distinguish age zero at $j-3$
from **every** positive age there. The latter makes $j-4$ white and
gives a newborn of age two. Next put the bits `01100` at $j-3$
through $j+1$. The black at $j-2$ can have any positive age $a$.
The one at $j-1$ has age zero, and the newborn at $j$ receives $a+1$.
Thus $f(1)$ must differ from every tag for ages at least two.
This forces all four tags to be distinct.

Conversely, constancy from age $r-1$ onwards suffices by computing the
last $r$ child colours ending at $j$ and reading their alternating
suffix. For the additional four-tag case the first line of the table
needs only $\min(A(j-2),2)$ when that site is black. The last line
only asks whether $j-4$ is black, revealed by age zero at $j-3$.
This saves one site for $K=3$.

### The general criterion

For $r\ge4$ set $d=r-4$. Closure holds **if and only if**, for all
$a\ge d$, the list

$$
\big(f(a), f(a-2), \ldots, f(a-2\lfloor d/2\rfloor)\big)
\quad\text{determines}\quad f(a+3).
$$

To see necessity put `110001` at $j-4$ through $j+1$. The leftmost
black carries age $a$. The next black has age zero and cuts off any
trace of $a$ farther east. The chosen newborn at $j$ has age $a+3$.
When $a\ge d$ the visible suffix west of the first black is alternating
and its black labels are exactly the list above.

For sufficiency, any $a<d$ is directly readable by encountering the
first equal pair in that suffix. Otherwise the list gives the needed
tag. This covers addition of three. To add one at $j-2$, ages zero
and one are visible from colours. For a larger age $a$, the black at
$j-4$ has age $a-2$, so use the very same procedure to add three.

**Examples.** A full residue modulo $m>1$ needs exactly four sites west.
Keeping just the yes/no test “is $A$ divisible by $m$?” for **odd**
$m\ge3$ needs exactly $m+1$. The desired test of $a+3$ equals the
test at $a-(m-3)$. Every shorter list misses the distinction between
$a=m-3$ and $a=m-1$ (for $m=3$ use the short-reach result).
For **even** $m\ge4$ no finite reach works. Arbitrarily long lists
at odd ages consist entirely of negative answers, while $a+3$ can
be divisible or indivisible. Merging states can destroy a local rule.

### Which finite alphabets work at some finite reach?

For a finite-valued $f$, two conditions are necessary and sufficient.

1. The sequence $f(0),f(1),\ldots$ is eventually periodic.
2. In the shortest repeating tail, starting at distinct phases and
   stepping backwards by two gives distinct infinite lists of tags.

Indeed the criterion above is a deterministic recurrence on a bounded
number of previous tags, so a finite alphabet forces eventual repetition.
If two phases give the same backwards lists, each shift backwards by two
also gives equal lists. Applying the criterion at every such shift adds
the matching tags three places ahead. Together these two comparisons
cover all residues of the period and would identify the phases.
Conversely let the periodic tail start at $T$ and have period $p$.
Take $d=T+2p$. At $a\ge d$ the first $p$ samples are in the periodic
tail and identify its phase. Smaller ages are read exactly as above.

For odd $p$ the second condition is automatic. For even $p$ the even
and odd subsequences must each have least period $p/2$ and must not
be cyclic shifts of one another.

## Can auxiliary state reduce the reach?

Allow each site to store extra information computed initially from a
fixed finite neighbourhood of the old labels. Its visible label must
be readable at that site. A **radius-one refinement** of this kind
exists exactly when $f$ is eventually constant.

### The obstruction travels four sites a tick

For any chosen $n$ one can arrange an eastern continuation so that
age $a$ at site zero produces age $a+3t$ at site $4t$ for every
$0\le t\le n$. All initial labels strictly east of zero are independent
of $a$. The population colours themselves still obey the usual speed
limit of one.

Here is a finite construction using the [checkerboard lock and its
eight cases](../../alternating-suffix/README.md#3-the-lock-costs-exactly-one-bit-per-cell-of-width-exact).
Use either prefix `11000111100` (letter 0) or `11000111010`
(letter 1). The first six bits perform the age transfer above.
Given a word $y$ with one of these prefixes, choose the two letters
just beyond the right end of the following backward recursion freely.
For $i=|y|-1,\ldots,0$ set

$$
x_{i+3}=y_i\mathbin{\mathrm{xor}}(x_{i+4}\lor x_{i+5}).
$$

Set $x_0x_1x_2=110$. The update of $x$ contains $y$ starting at site
four. For a prefix of $y$ with letter $e$, the eight choices of
$(e,x_{14},x_{15})$ give a prefix of $x$ with letter
$(\neg e)\land(x_{14}\lor x_{15})$ by direct substitution.
Repeating this construction $n-1$ times suffices. Choose any desired
initial age at zero by extending west. Since site one is also black
its age is always zero, so the whole labelled east is unaffected.

If $f$ is not eventually constant, choose ages $a,b$ with
$f(a+3n)\ne f(b+3n)$. A rule reading only $r<4$ sites west over
$n$ ticks at site $4n$ can see initial states only from site
$(4-r)n$ eastward. For sufficiently large $n$ their entire encoding
windows lie strictly east of zero. The two outputs would have to agree.
The argument even permits a bounded local decoder and an unbounded
auxiliary alphabet.

For **exact** $A$, even arbitrary nonlocal initialisation with finitely
many auxiliary symbols cannot suffice at $r<4$. At a fixed positive
horizon the input cone is finite, its original eastern labels are fixed,
and the desired outputs range over infinitely many ages. This last
argument assumes a same-site readout and a finite eastern reach.

### Construction and minimal small alphabets

If $f$ is constant from $K$ onwards, the colours at offsets $0$ through
$K$ west suffice to read it. Store the visible tag and colours at
selected offsets including $0,K$ with successive offsets at most three
apart. The three neighbouring states supply every colour needed for the
whole new window. Update these colours by Rule 30 and extract the new
tag. This is a finite radius-one rule.

For $K=0,1,2,3$ with clipped tags, store just the visible state and
the bit $K$ sites west. This uses respectively **2, 4, 6, 8** possible
states. At positive $K$ the white state and ages below $K-1$ each allow
both bits, while the last two ages determine the bit.

These sizes are optimal. For $K=1$ the three visible states alone
fail the short-reach test. For $K\ge2$ two separate requirements apply.

* **Age zero must split.** Compare initial solid black runs on
  $[1,2t]$ and $[0,2t]$. All sites from 2 through $2t$ have age zero.
  If they had only one state, the initial encodings would agree from
  site 2 eastward for sufficiently large $t$, by bounded encoding of
  the distant whites. After the first tick the leftmost survivor in
  the shorter run is at 1, in the longer run at 0. The common new
  east edge is at $2t+1$. The intervening white gaps shrink from both
  ends. At tick $t$, sites $t,t+1,t+2$ read `101` and `001`
  respectively. The last black has age at least two in one row and
  one in the other, though its radius-one cone begins at 2.
* **The two whites before a black must transmit more information.**
  At the eastern white the input triple has visible labels white,
  white, age one. Its output can have every age up to the cap. For
  $K=2$ at least one further split is necessary, giving six states.
  For $K=3$, seven states would leave only two states for white and
  one for age one, since splitting age one alone into two would yield
  only two outputs. The four ordered pairs of white states must then
  give four distinct output ages. In a two-white gap the eastern
  newborn has age zero, so the ordered pair is fixed. Put two black
  cells immediately before that gap. The western newborn can have age
  one, two or three by varying the age of the first of those blacks.
  Its input is the fixed pair preceded by a black of age zero, with
  only two states available. This is impossible.

## Controls

[`python3 -B local.py`](local.py) checks the tag rules at one endpoint
of every padded word through width 14, verifies the refined updates,
tests all eight lock pullbacks and follows paired examples through
64 ticks. [Output](local.txt). At tick 64 the differing extra counts
are 193 and 194 at site 256. All colour differences are at sites 64
or farther west.
