# How many eastern alternatives can the centre hide?

**PROOF-SKETCH.** A finite strip, a genuine eastern half and the single-seed orbit
give three different answers. The strip can invent exponentially many alternatives.
On the actual orbit, even a growing strip at both ends of the recording must leave
many possibilities if the centre settles into a period. These results do not decide
whether it does.

## Observations

Write $c_t$ for the centre, $e_t$ for its eastern neighbour and $m_t=c_t\lor e_t$.
The mask $m$ reveals the neighbour only on white centre ticks. Given $c$, it says
exactly which western bit was necessary at each step,

$$a_{-1}(t)=c_{t+1}\mathbin{\mathrm{XOR}}m_t.$$

A recording at age $s$ uses the $n+1$ centre readings through $s+n$, the $n$ masks
at ticks $s$ through $s+n-1$, and optionally the first $w$ eastern cells at both
ends, at $s$ and $s+n$. The pair of end strips will be called the anchors.

## 1. A lower bound using only actual seed windows

Take $M\ge1$ consecutive starting ages $T,\ldots,T+M-1$. Put $B=T+M$ and

$$d=\left\lfloor\log_2(1+n/B)\right\rfloor.$$

**If two ages have the same recorded centre word, their masks differ at least
$d$ times.** More precisely, for $u_j=B(2^j-1)$ they differ at least once in
each $[u_j,u_{j+1})$, $0\le j<d$, with offsets measured from their respective
starts. At the later age $b+u_j$ the western edge is black at depth $b+u_j$.
The earlier row is white at that depth. Agreement of the next $b+u_j$ masks
and one more centre reading would reconstruct that position identically by
the sideways rule. The test fits because $u_{j+1}-u_j=B+u_j>b+u_j$ and
$u_d\le n$. This is the disjoint doubling argument of
[`Rule30QuantitativeMaskedJen`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30QuantitativeMaskedJen.lean)
applied to finite matching words using
[`Rule30MaskedJen.window_jen`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30MaskedJen.lean).

Let $C$ count the distinct recorded centre words. Group ages by centre word
and anchors. There are at most $C4^w$ groups. When $d\ge1$,

* some group has at least $M/(C4^w)$ **distinct genuine masks**, pairwise
  separated by at least $d$ in Hamming distance;
* for $0<\varepsilon<1$, at least a fraction $1-\varepsilon$ of ages have
  at least $\varepsilon M/(C4^w)$ masks in their own group, including their
  own mask. Smaller groups together contain at most $\varepsilon M$ ages.

Suppose the centre has period $p$ from $T$. Then $C\le p$ and the same finite centre
word is seen throughout each group. When $n+1\ge p$, this also fixes the future driver. With fixed $0<\eta<1$,
$M=\lfloor n^{1-\eta}\rfloor$ and $w=\lfloor\kappa\log_2 n\rfloor$,
where $0<2\kappa<1-\eta$, the group guaranteed for most ages has
$\Omega(n^{1-\eta-2\kappa})$ actual masks separated by
$\eta\log_2 n-O(1)$ bits. A cover by balls of radius less than $d/2$
requires at least one ball per such mask. This holds at every sufficiently
large length. The constant in the count can depend on $p$ and $\varepsilon$.

**Use and limitation.** A uniform independent upper bound $K$ on the number
of those balls needed for every realised centre word and anchor pair gives
$C\ge M/(4^w K)$. If the right side is unbounded this excludes eventual
periodicity. Counting groups on the very same sample just repackages the
original question. A useful upper bound would have to come from dynamics.
Different ages in a group can have different western rows.

**Two more distant observers.** The same group sizes and separation
apply to the readings at site $+2$ alone and site $+3$ alone. For all three reports and
the adaptive bound below use $B=T+M+6$ and $d=\lfloor\log_2(1+n/B)\rfloor$. For a pair of ages in one group, each interval
$[u_j,u_{j+1})$ has more than $b+u_j+6$ dates. If site $+3$ agreed
throughout, the two endpoint histories at 0 and $+3$ would coincide for
that interval. The [gap-three decoder](StripThree.lean) (`impossible`,
at $i=0$ with initial left edge 0) excludes this.

For the [gap of two](StripTwo.lean), let $X,A,Y,Z$ be the four consecutive columns
starting at the centre. Compare two recordings of $l$ ticks at ages
$a<b$ with identical $X,Y$. If $Y_j=1$ for some $j<l-1$, the first
such $j$ fixes $A_j=\neg Y_{j+1}$. Recover $A$ back to the beginning via
$A_{i+1}=X_i\mathbin{\mathrm{XOR}} A_i$ while $Y_i=0$, and forwards by
Rule 30 everywhere. The same $A$ in the two recordings is impossible
for $l>b$ by masked Jen. Otherwise $Y$ starts with $l-1$ zeros.
If $A$ differs, the two $A$ words are complementary throughout.
For $0\le i\le l-3$, $A_i=Z_i$ since $Y_i=Y_{i+1}=0$.
But $Z$ is nondecreasing while $Y=0$. Two complementary nondecreasing
words are constant, so each $A$ is constant through $l-3$ and $X$ is
white through $l-4$. But the recordings are of **one orbit**. When
$l\ge b-a+3$, the first constant segment already contains physical
date $b$, contradicting the different value there in the second.
This proves recovery of the hidden column on overlapping windows
without a moving edge. A checkerboard and an all-white row defeat
that recovery across different orbits.

The Lean proof uses only four dates locally. In `readA_exact`, a black
$Y$ among the first three dates suffices for inversion. If instead
$Y$ starts with 000 and $X$ starts black, $A_0$ must be white.
Otherwise $A$ would fall from 1 to 0 while agreeing with the
nondecreasing $Z$. The lemma `ambiguous` iterates this test and
`overlap` resolves it on a single orbit. For the singleton, `age`
separates ages below $N$ at sites $i,i+2$ using just $N+i$
dates, for any $i\ge0$. Indeed $l>b+i$ covers the lag condition
unless $a+i\le1$. In those three starting cases $X$ is black at
offset 0 or 1. The few windows too short for the local test there
are checked directly from the seed.

Consequently **three disjoint eastern reports separately** distinguish
the same set of ages with that Hamming margin, even when the initial
and terminal strips include the reporting sites. Use site $+1$ only
on the common white-centre ticks, site $+2$ and site $+3$.
For such a group of size $K$, the table of these three recordings
is a common $K$-valued label after local relabelling. At three
vertices of a unit equilateral triangle its exact spectral price is
$\tfrac32\log_2 K$ by [Euclidean geometry in the asymptotic spectrum of
tensors, Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf).
The same conclusion holds if each observer is given an arbitrary distorted
word differing from its true record in strictly fewer than $d/2$ positions,
since no two assigned words can then coincide. This is ordinary Hamming
separation before forming the tensor, distinct from an error in the entries
of the tensor. No claim about computing one cell follows.

**Even adaptive extra readings.** Choose the starting age uniformly from
the $M$ ages and hide it. Give an observer the centre word, then allow $h$
binary questions, each chosen using all previous replies, even arbitrary
yes/no questions about the relative spacetime. The probability of predicting
one specified report (mask, $+2$ or $+3$) within strictly fewer than $d/2$
wrong bits is at most

$$\min(1,C2^h/M).$$

Indeed, for each centre word there are at most $2^h$ answer leaves, and a
prediction at a leaf can serve only one age by separation. Randomised
strategies obey the same bound by fixing then averaging the random coins.
The $2w$ endpoint measurements in the original grouping are one special
case. The observer is not handed the age as input.

For example, put $T=0$, $M=2^k$ and $n=M^2$. Then $d\ge k-1$ for
$M\ge 6$. With eventual period $p$ after $t_0$ we have $C\le t_0+p$.
Even $h\le (1-\varepsilon)k$ gives vanishing success. With an aperiodic
centre, perfect prediction using zero extra questions is possible on
infinitely many such scales **if the lookup table is free**. Indeed,
[Bugeaud and Kim, Theorem 2.3](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=4)
gives arbitrarily large $m$ where the first $m$ length-$(m-1)$ centre
words are distinct. Round $m$ down to a power $M$ of two and lengthen the
words to $M^2+1$. This gives an equivalent test and explains why it is
still hard to use.

## 2. Exponential ambiguity in a finite strip

Here allow the bit beyond site $w$ to be chosen afresh at every update,
and keep the actual anchors. This is the graph of
[`Rule30MaskedAnchors`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30MaskedAnchors.lean)
by bair82 with Codex and Gemini. Its uniqueness test is sufficient for
Problem 1. We give a quantitative version with separated words.

Under eventual period $p$, fix $w\ge1$ and lift the strip path to states
consisting of the period phase and the $w$ bits. There are at most
$V=p2^w$ states. The output of an edge is the OR of the centre and the
first strip bit **at its source**. By masked Jen the actual output is
aperiodic. After a finite transient the path stays in one strongly connected
component with $v\le V$ vertices.

**Two short alternatives.** Some vertex $z$ of this component has two
simple cycles with noncommuting output words $U,V'$. Otherwise at each
vertex all simple cycles would give the same infinite output on repetition.
Indeed, commuting nonempty words are powers of a common word, by cancelling
the shorter prefix and inducting on total length. Every internal edge lies
on a simple cycle. Following it then shifts that periodic output by one
letter, forcing periodicity along the entire late path. This contradicts
masked Jen. The two closed walks $UV'$ and $V'U$ now differ in output,
have the same length $D\le2v$, and $p$ divides $D$.

**Fit the exact endpoints.** On any late interval of length $n$, choose a
path of length $a\le v-1$ from its initial vertex to $z$. From $z$ choose
a shortest path to the required endpoint of length $b\equiv n-a\pmod D$.
Such a path exists. If the original vertex differs from $z$, take a path
back to it, repeat the round trip enough times that the initial detour
plus the return is a multiple of $D$, then follow the actual interval.
If the initial vertex is $z$ just use the actual interval. A shortest path
has $b<D2^w$ since a repeated strip at a repeated residue modulo $D$
also repeats the phase and permits removal of the intervening loop.

For $n\ge L=(2\cdot2^w+3)V$ this leaves
$k=(n-a-b)/D\ge1$ consecutive slots for either short walk, with

$$k\ge\left\lfloor n/(2V)\right\rfloor-2^w-1.$$

This gives a copy of the binary $k$-cube of choices in the anchored masks.
Output Hamming distance is at least the distance between choice strings.
For $0<\delta<1/2$, greedy deletion of Hamming balls of radius
$\lfloor\delta k\rfloor$ leaves at least $2^{(1-h_2(\delta))k}$
outputs at pairwise distance greater than that radius, where $h_2$ is
binary Shannon entropy. The ball bound follows by weighting each word
of weight at most $\delta k$ by its probability under independent bits
of bias $\delta$. Each such word has probability at least
$2^{-k h_2(\delta)}$.

For a proposed $p$, this rules out cofinally long, late strip windows
admitting subexponential covers even at a sufficiently small fixed positive
relative radius. The threshold depends on $p,w$. The transient is not
bounded here. Conversely, in a component where all simple cycles through
each vertex agree on repetition, all paths between the same two vertices
have the same output at the given length. A path between vertices of a
component cannot leave it and return. Thus the strip dichotomy concerns the
whole component. Even a periodic path in a branching component can face
exponentially many alternatives.

## 3. The mask choices reappear in the west

Compare two masks with the same centre recording and first difference at
offset $d<n$. The initial western rows they prescribe first differ at
**depth $d+1$**, with depth 1 immediately west of the centre. In the
sideways recurrence each next depth at time zero is the newest bit at
depth 1 XOR a function of earlier bits and the common drive. Hence the
first differing position in each of the $k$ slots above selects one
western bit. These positions form an arithmetic progression of step $D$.
Each selected bit equals its choice XOR a function of earlier choices.
Every assignment of the selected western bits occurs exactly once.

There is also a version **through the actual path**. Fix a sufficiently late
starting age $s\ge1$. Keep the first $s$ updates of the recording unchanged.
In each subsequent complete interval of length $L$ choose the actual strip
path or one alternative with different masked output, possible by section 2.
Splice at the actual endpoints and follow the actual path thereafter. This
gives $\lfloor(n-s)/L\rfloor$ independent choices for $n\ge s$. Their
first differing offsets need not be equally spaced.

Every nonempty perturbation in this second cube forces an **infinite**
western start when its entire unchanged future is required. To see this,
compute the western half using the prescribed infinite centre and mask.
There is a unique such formal western history by sideways inversion, even
if the proposed strip cannot be extended eastwards. At time $n$ its entire
western row agrees with the actual one since all future observations agree.
The initial row first differs at depth $d+1>s$, which must be black there.
A finite row with such a black would have its outermost black at depth
strictly greater than $s+n$ at time $n$. This is impossible.

Let $q+1\le n$ be the first relative tick at which the reconstructed
western row is finite. At that time it is white beyond depth $s+q+1$,
since otherwise its outermost black would still be too far west at $n$.
Writing $b_i$ for the row one tick earlier, the inverse equation gives

$$b_{i+2}=b_i\lor b_{i+1}\qquad(i\ge s+q+1).$$

At least one of the first two bits in this recurrence is black, since
otherwise the whole preceding row was finite. Thus **every depth at least
$s+q+3$ is black at tick $q$**. The two histories still agree wherever
depth plus relative time is at most $d$, so
$s+2q+2\ge d+1$. The cut can move to arbitrarily late ticks by delaying
the first switch. This conclusion uses the identical future. With just a
finite centre recording, the first $n$ western bits always admit a finite
completion by padding white.

This is the mechanism of [M36](../../../archive/ledgers/CHAT-LEDGER.2.md#L417),
Lowry's [`late_edit_infinite` and `finite_transition`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30ResetSwap.lean)
for a white wall, and [R249](../../wheel/forced-choice.md). Here the
common drive can vary with time. No eventual support claim for a different
continuation is being made.

## 4. Most local alternatives can fail on the east too

**An unconditional control.** Feed $01$ repeatedly to a strip of width
one. Read the first eastern bit $z_i$ at the white ticks $2i$ and fix
arbitrary endpoints $z_0,z_k$. From 1 the next sample must be 0. From 0
either next sample is possible by choosing the exterior. Indeed the
intermediate bit is $z_i\lor f$ and the next sample is the negation of
that intermediate bit OR another exterior bit, with negation applied to the
whole OR. Thus the only condition is no two consecutive ones.

For $k\ge3$, anchor the inner neighbours $z_1,z_{k-1}$ to 0 as well.
The remaining $k-3$ samples give $F_{k-1}$ words by the Fibonacci
recurrence, with $F_1=F_2=1$. This is at least $\varphi^{k-3}$ for the
golden ratio $\varphi$, hence at least $2^{2(k-3)/3}$.

In contrast, [`Rule30SevenCellChannel.genuine_channel_bound`](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30SevenCellChannel.lean)
by bair82 with Gemini and Codex bounds the number of genuine masks for
this fixed centre word by $24(63/53)^{2k}<24\cdot2^{k/2}$. It applies even
with unrestricted initial eastern tape. A finite driven eastern record
extends to a full finite observation by filling the requisite western
bits from the mask as in section 3. The black-tick masks are all one, so
we may count only the $k$ white samples.

Since $h_2(1/64)<1/8$, a Hamming ball of radius $\lfloor k/64\rfloor$
has at most $2^{k/8}$ words. Consequently the fraction of locally allowed,
endpoint-fixed masks within that distance of **any** genuine eastern mask
is at most

$$\min\{1,96\cdot 2^{-k/24}\}.$$

This says nothing about the fraction at larger fixed widths. It does
exhibit the failure of treating free exterior choices as physical histories,
even allowing a linear number of wrong observations. The polynomial
packing of section 1 avoids both artificial completions. A mechanism
limiting those genuine observations remains open.
