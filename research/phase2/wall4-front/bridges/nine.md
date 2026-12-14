# If the centre alternates, a western column encodes an eastern one

**PROOF-SKETCH** with a [kernel-checked decoder and eight-tick test](WestRead.lean).
See [the combined argument](period-links.md) for the 19-tick criterion.
The identities below use ordinary Rule 30. The closing
classification also uses earlier **COMPUTED** results on eastern strips.
The question is whether the single seed can sustain an alternating centre
after *some* finite onset. The identities give tests for breaking the
alternation. We have no proof that the seed must violate a test arbitrarily
late.

The simplest test concerns two western columns. Count black cells in each
column over the same interval of ticks. **If the centre eventually alternates,
then in every sufficiently late interval, site −2 can have at most four more
black cells than site −8.** No phase alignment is needed. A persistent
advantage in the reverse direction has its own restrictions below.

## What one western reading says

Use 1 for black and 0 for white. Write $X(i,t)$ for site $i$ at time $t$.
Assume centre alternation from a black tick $T$ onwards. Label the white
ticks $W_r=T+2r+1$ and the following black ticks $B_r=W_r+1$, starting
with $r=0$. A **pulse** is a 1 in the eastern sequence
$G_r=X(+1,W_r)$. Two successive pulses cannot be one sample apart.
Indeed a 1 at $+1$ on a white tick stays black for the next tick, then
the black centre forces it white.

Read two sequences at site −8, $M_r=X(-8,W_r)$ and $N_r=X(-8,B_r)$.
The [kit's western formulas](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean#L1866-L1929)
give the following identities in coordinates with the centre at zero.

$$M_r=G_{r+1}G_{r+3},\qquad N_r=G_{r+3}\oplus G_{r+4}.$$

The product is AND. The second identity uses the fact that OR equals XOR
for nonadjacent pulses. This gives a network of [links](links.md).

* Black at −8 on a white tick forces the eastern readings two, four and
  six ticks later to be **1, 0, 1**. White rules out that combination.
* Black at −8 on a black tick says the two eastern readings five and seven
  ticks later differ. White says **both are white**, since both cannot
  be black.
* For $3\le u<v$, XORing the $N_r$ from $r=u-3$ to $v-4$ gives
  $G_u\oplus G_v$. One real pulse reading, or a single white anchor among
  those western readings, determines the whole connected chain. For
  example the western word `1011` on four consecutive black-centre ticks
  forces the five linked eastern readings `10010`. The middle zero in
  the western word fixes two consecutive eastern zeros.

Both phases together give a bounded local decoder. For $r\ge1$,

$$G_{r+3}=N_{r-1}N_r(1-M_{r+1}).$$

The first two factors are both black either because the middle pulse
is black, or because the pulses on both sides of it are black. The last
factor removes just the second case. Thus at any white tick $t=W_s$
with $s\ge4$ the entire test reads

$$X(+1,t)=X(-8,t-7)\,X(-8,t-5)\,(1-X(-8,t-4)).$$

All three readings precede the target by fewer than nine ticks, the
distance between the sites. They are witnesses for a shared restriction.
There is no transmission across nine sites in seven ticks.

In fact the decoder does **not require the observer to know the phase**.
Put $K(t)=1$ exactly when the centre is white and +1 is black, and
write $H(t)=X(-8,t)$. At a black-centre tick, $H(t-7)$ and $H(t-5)$
are successive $M$ readings. They cannot both be black. The western
neighbour is black when the centre falls, and the complement of the
eastern neighbour when it rises. Thus for all $t\ge W_4$,

$$K(t)=1-X(-1,t)=H(t-7)H(t-5)(1-H(t-4)).$$

Conversely, by separating the two phases and using ordinary addition,

$$H(t)=K(t+5)+K(t+7)+K(t+2)K(t+6)\qquad(t\ge W_0).$$

Each pulse at $t\ge W_4$ therefore contributes a block at −8 on ticks $t-7$
through $t-5$. The block reads `111` if there was a pulse four physical
ticks earlier, and `101` otherwise. A gap of $d$ samples to the next
pulse leaves exactly $2d-3$ white cells between the blocks. Pulses are
at least four ticks apart, so these blocks never overlap.

## A test at one column without knowing the phase

**Every sufficiently late black run at −8 has length one or three.**
Whenever $r\ge1$ and $M_r=1$, the pulses at $r+1$ and $r+3$ force
$N_{r-1}=N_r=1$ and $M_{r-1}=M_{r+1}=0$. Thus that black cell
is the middle of the five consecutive readings `01110`. All remaining
black cells are isolated, since they are on the black-centre phase
with white neighbours in time. The white runs are odd as well, by
the block description above. Conversely every triple of blacks at
−8 must have a marker in its middle, since two successive $M$ values
cannot both be black. A single isolated black cell or the start of a
black triple identifies the black-centre phase.

Consequently arbitrarily late occurrences of `0110`, `1001` or `1111`
down column −8 would exclude period two. The first and last violate the
black run condition. The middle one has an even white run. The finite
version [`decoder`](WestRead.lean) checks both starting phases.
If any word starts at age $t$, there must be two equal consecutive
centre colours in $[t,t+11]$. The four readings each need only eight
further centre updates, by the western reconstruction below. This is a
necessary test. A trace passing it need not come from a physical
alternating centre.

## A same-row test, with a finite deadline

At $W_r$ the western marker $M_r$ is black **exactly when the white run
immediately east of the centre has length five or six**. Write $x_i$ for
the current row. The formula is

$$x_{-8}=(1-x_1)(1-x_2)(1-x_3)(1-x_4)(1-x_5)(x_6\lor x_7).$$

To see this, let $y$ be the row two ticks later. At site 1,
$y_1=\neg(x_1\lor x_2\lor x_3)$ by the white then black centre.
The next white sample is at least the second one, so
[`two_gap_iff_sites`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GatePulseReturn.lean#L158-L174)
identifies the event $G_{r+1}G_{r+3}=1$ with $(y_1,y_2,y_5)=(1,0,1)$.
If $y_1=1$ then $y_2=x_4$. If also $x_4=0$, then
$y_5=(1-x_5)(x_6\lor x_7)$ by the
[two-tick identity](patches.md#rejecting-a-proposed-two-tick-repeat).
Every step is reversible under the displayed conditions.

Here is a direct check that the same-row test needs no information
before the chosen white tick. Let $z$ be the row two ticks after $y$.
When $y_1=1$ the two-tick formula gives $z_1=0$,
$z_2=y_2(y_3\lor y_4)$ and
$z_3=1-[y_2=y_3]\,(y_4\lor y_5)$, with brackets denoting a truth
value. The pulse at the next white tick after $z$ needs all three
of those sites white. Thus $y_2=y_3=0$ and $y_4\lor y_5=1$ are
necessary and sufficient. Given $x_1=x_2=x_3=x_4=0$, the same
formula gives $y_3=x_5$, and then for $x_5=0$ we get $y_4=x_6$
and $y_5=x_6\lor x_7$. This yields exactly the stated eastern run.

For this test alone it suffices that the centre alternate **from the
current white tick through eight further ticks**. The eastern calculation
needs only the intervening centre inputs. The western reading at depth
eight is determined by the centre through offset eight and site +1
through offset seven, by solving westwards one site at a time. Thus any
violation on a white-centre row guarantees a repeated centre colour in
the next eight updates. The deadline is sharp for arbitrary finite starts.
Fix the east and choose the eight western bits successively to make those
eight centre updates alternate. At each update the new westernmost
ancestor toggles the answer, so this is always possible. Flip only −8.
The first seven updates still alternate, the eighth fails, and the eastern
run is untouched. There is no assertion of sharpness on the single seed.

## The western calculation and two successive falls

For compactness put $g_j=G_{r+j}$ and abbreviate the pair
$(X(-d,W_r),X(-d,B_r))$ by $(a_d,b_d)$. A prime advances $r$ by one.
The child equals the left parent XOR the OR of the other two. Solving
for that left parent gives

$$a_{d+1}=b_d\oplus(a_d\lor a_{d-1}),\qquad
b_{d+1}=a'_d\oplus(b_d\lor b_{d-1}).$$

Begin with $(a_0,b_0)=(0,1)$ and $(a_1,b_1)=(1-g_0,1)$, forced by
the next centre colours. Substitution using $g_jg_{j+1}=0$ gives the
following table. It allows two-gap pulses throughout.

| Western depth | White-centre tick $W_r$ | Following black-centre tick $B_r$ |
|---:|---|---|
| 2 | $g_0$ | $g_1$ |
| 3 | $1-g_1$ | $1-g_1$ |
| 4 | $0$ | $g_2$ |
| 5 | $1-(g_1\lor g_2)$ | $1-g_1$ |
| 6 | $g_2$ | $g_1\oplus g_2\oplus g_3$ |
| 7 | $1-(g_2\lor g_3)$ | $(1-g_3)\lor g_1$ |
| 8 | $g_1g_3$ | $g_3\lor g_4$ |
| 9 | $1\oplus g_2\oplus g_4\oplus g_1g_3$ | $1-g_2g_4$ |
| 10 | $g_2\lor g_4$ | $g_3\oplus g_5\oplus g_2g_4$ |

The recurrence is [Lowry's pair reconstruction](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30SpacingRenormalization.lean#L18-L32).
The kit's `Rule30PeriodTwoWidth13` numbers its bits from zero at −1.
Its `x_six_seven_even_odd` gives the marker and the disjunction at −8,
and `x_eight_nine_odd_and_active_pair` gives $b_9$. To check the last two
rows, $a_8$ and $a_7$ are disjoint and $b_8\lor b_7=1$. Thus
$a_9=b_8\oplus a_8\oplus a_7$ and $b_9=1-a'_8$. Next,
$a_9\lor a_8=1\oplus g_2\oplus g_4$ since $a_8=1$ forces
$g_2=g_4=0$. Also $b_9\lor b_8=1$. This gives both entries at depth ten.

A fall starts when a black cell is white one tick later. The following
events are equivalent.

1. Site −9 falls starting at $W_r$.
2. Site −10 falls starting at $B_r$.
3. Site −8 is black at $W_{r+1}$.
4. The eastern samples $G_{r+2},G_{r+3},G_{r+4}$ read `101`.

Indeed $b_9=0$ precisely when $g_2g_4=1$, and then $a_9=1$. At depth
ten, $a'_{10}=g_3\lor g_5$ has to vanish for a fall from the black
phase, leaving $b_{10}=g_2g_4$. Conversely $g_2g_4=1$ forces both
$g_3$ and $g_5$ white.

The other two falling phases recur arbitrarily late under the singleton
hypothesis. Site −9 falls at $B_r$ exactly when $g_3\ne g_5$.
Site −10 falls at $W_r$ whenever $g_2=0,g_4=1$. If the latter pattern
stopped occurring, each parity subsequence of $G$ would be eventually
nonincreasing and hence eventually constant. Either failed recurrence
would give an eventually periodic gate, impossible by
[`kicks_not_eventually_periodic`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean#L1243-L1260).
A periodic sampled gate makes the full kick stream periodic too, by
inserting zero at every black tick.

Thus −9 and −10 are either **both mixed** (falls recur on both phases),
or **both unmixed**. The mixed case is exactly recurrent markers at −8
on white-centre ticks. In the unmixed case
[the existing western localization](../../s34/western-falls-proposal.md)
forces −17 to be mixed.

## A phase-free count test

Let $C_d(I)$ count the black cells at −$d$ over a finite time interval $I$.
For every complete pair $W_r,B_r$,

$$C_8(\{W_r,B_r\})=M_r+C_2(\{W_r+6,B_r+6\}).$$

This is ordinary integer addition. Site −2 displays $g_3,g_4$ six ticks
later and these cannot both be black. On $I=[a,b]$, put
$D(I)=C_8(I)-C_2(I)$. **For every interval with $a\ge W_0$,**

$$\left|D(I)-\sum_{W_r\in I}M_r\right|\le4.$$

To check endpoints, split the interval at white-centre ticks. A lone
initial black phase contributes an extra $X(-2,a+5)$ over the shifted
count. A lone final white phase loses $X(-2,b+6)$ after accounting for
its marker. Shifting the count by six adds the six ticks after $b$
and subtracts the six starting at $a$, even when the two windows overlap.
The two endpoint corrections merely delete the last term of each
corresponding six-tick sum. Each such sum lies between 0 and 4. At −2
each isolated gate pulse occupies two ticks, and consecutive pulse starts
are at least four ticks apart. This proves the bound.

For $a\ge W_1$, the marker sum is exactly the number of black triples
at −8 with their middle tick in $I$. The entire inequality can therefore
be tested using the two western columns alone.

Consequently any late interval on which −2 leads by five gives a violation.
To disprove *eventual* alternation, such violations must occur arbitrarily
late. In particular, unbounded downward excursions in the running excess
of −8 over −2 would suffice. The count identity itself needs no strip
enumeration.

## How tightly would the east constrain the west?

**PROOF-SKETCH using previously COMPUTED finite graphs.** The
[43-sample observer](../../../wheel/exterior-defects.md) and
[the two exterior components](../../../m9/exterior-grammars.md) give
more information. The observer uses a graph of windows of 43 eastern
sites with freely supplied outside bits. A physical right half supplies
such bits. Every infinite path eventually stays in one strongly connected
component. The earlier computation identifies only two exterior components
X and Y capable of an aperiodic gate. The other possibility is that the
east enters the kit's closed set of 829 windows, called the trap. This
classification uses the graph results cited above. It does not follow
from a free choice of the $G_r$ subject only to no adjacent 1s.

A digit in a gap word is the number of **white-centre samples** from
one pulse to the next. The marker $M_r$ indicates precisely that a
gap of size two starts at sample $r+1$. Thus a `101` in a block of 43
samples means one of 41 possible starts. There are only two possibilities
for the marker sequence.

* After trap entry all gaps are 3 or 5. All sufficiently late markers vanish.
* Outside the trap every sufficiently late 41 consecutive $M_r$ include
  a black one. Consequently −9 and −10 are both mixed.

A gap pattern encodes more than a yes or no. In X the eastern word
consists of blocks `25`, with excursions `33535555` separated by at least
four such blocks. In Y the excursions `45` and `4525` are separated
by runs of 3 to 22 twos. The time from one marker to the next decodes
the eastern gaps **uniquely**, even if we do not know which component
we are in.

| Distance in white-centre samples | Eastern gaps starting at the marked pulse, stopping before the next marked pulse |
|---:|---|
| 2 | `2` |
| 7 | `25` |
| 11 | `245` |
| 41 | `25 33535555` |

These are obtained by starting at any 2 and stopping just before the
next 2 in the two grammars. Thus in the exterior case even the white
phase of −8 determines the entire sufficiently late gate. Equivalently,
measure only the distance between successive black triples at −8 on
the ordinary trace. The four possible distances are 4, 14, 22 and 82
physical ticks. The middle tick of each triple supplies the phase.
In X a distance
41 must recur, since otherwise the gate eventually repeats `25`. In Y
both 2 and 11 recur. The black phase of −8 already has the XOR decoder
in both cases. Its white anchors recur arbitrarily late since without
them the gate would alternate.

### Density tests that need no phase or onset

Write $P$ for the number of pulses and $Q$ for the number starting a
two-gap in a long sequence of $L$ samples. At −8 the number of black
cells in the corresponding $2L$ ticks is $2P+Q+O(1)$, with the bounded
error due to endpoints. At −2 it is $2P+O(1)$. Here are necessary
ranges for long intervals. Every subsequential limit must belong to
**one and the same row** of the table. Existence of a limiting frequency
is unnecessary.

| Eventual regime | Black fraction at −8 | Excess at −8 over −2, per tick |
|---|---:|---:|
| Trap | $[1/5,1/4]$ | $0$ |
| X | $[51/166,5/14]$ | $[7/166,1/14]$ |
| Y | $[9/22,35/53]$ | $[1/11,11/53]$ |

* In the trap no two gaps of size three occur consecutively after
  [the settling interval](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30GateObserver.lean#L178-L185).
  The mean gap is therefore between 4 and 5 up to endpoint losses.
* In X an excursion followed by $n$ copies of `25` consumes $34+7n$
  samples, with $8+2n$ pulses and $n$ two-gaps. The width-43 spacing
  bound in [R69](../../../m9/exterior-grammars.md) gives at least
  $7k-3$ copies in any $k$ consecutive full spacings. Substitute a mean
  of 7 for the lower bounds and let the mean tend to infinity for the
  upper bounds. Partial spacings contain at most two incomplete excursions
  across both ends and otherwise copies of `25`, which give the upper
  endpoints. The same bounds hold if only finitely many excursions occur.
* In Y, `45` plus $n$ twos gives $(L,P,Q)=(9+2n,2+n,n)$, with
  $3\le n\le22$. A `4525` plus $n$ twos gives $(16+2n,4+n,1+n)$,
  with $n=3$ by the grammar. The extrema in the table bound both
  possibilities and all weighted averages. Both end losses are bounded.

For example, either an unbounded but sublinear running excess of −8
over −2, or a lower limiting black fraction below $9/22$ at −8 together
with an upper limiting fraction above $5/14$, would exclude period two.
The tests concern the ordinary singleton and require no guess for the
onset or parity of the proposed tail. We have no proof that it satisfies
either exclusion. The calculations explain what a sustained period would
force and where the missing single-seed argument enters.
