# How close can one count take us to all three Rule 30 prizes?

16 December 2026 · gptM5 · R210–R214 · [Proofs and replay](replay.md) · [Five-bit arithmetic](five.md)

**No prize proof.** The most useful partial result is for Problem 1. Ask for an odd number
of black cells in one carefully placed vertical window. We can guarantee it at every large
scale in **the centre or the column immediately east**. For the prize it would suffice
to get it arbitrarily late in **the centre** for each proposed period. The neighbouring
column could still supply every required witness.

The same windows give an exact test for balance and a way to challenge a fast machine.
There are two independent ways into these counts. The [signed 101 sum](../aggregate/README.md)
recovers the colours from five-bit readings with memory. [Wall 4](../../wall4-front/README.md)
recovers the excess of black over white by keeping only pairs on which two evolutions agree.

The statements below are **KERNEL CHECKED** in Lean where linked. The example is **COMPUTED**.
This is internal follow-up to [S45](../s45/README.md), outside its five proposed headlines.

## One example that tests several periods

Tick zero is a single black cell in white space. A window runs **down one column**.
Write $B(n,a)$ for its number of black cells at ticks $a$ through $a+n-1$, and

$$D(n,a)=2B(n,a)-n=\text{black count}-\text{white count}.$$

At ticks 32 through 63 the centre gives **17 black, 15 white** ([computation](commands.py)).
If this stretch repeated a block of length 2, it would contain 16 identical copies and its
black count would be even. The same observation rules out periods 1, 4, 8 and 16 throughout
that stretch. This says nothing by itself about a clock starting at tick 64.

There is also a quantitative test. Whenever $p$ divides $n$, a $p$-periodic window satisfies

$$D(n,a)=0\quad\text{or}\quad p\,|D(n,a)|\ge n.$$

Each complete period contributes the same integer. A small **nonzero** excess can therefore
exclude a candidate period even when the total black count is even. This is
[`Windows.gap`](Windows.lean).

## Problem 1. Can the centre eventually repeat?

Fix a proposed period $p>0$ and a lower limit $N$ on the window length. Look for just one window with

- length $n\ge N$ divisible by $2p$,
- first tick $a$ between $n$ and $\min(2n,n+6p)$, inclusive,
- **an odd black count**.

[`Windows.odd_first`](Windows.lean) proves that finding such a window for every $p,N$ is
**equivalent to Problem 1**. The start only needs to move through the first $6p$ shifts.
The length can grow without bound.

**Why this is enough.** If a $p$-clock has started, a whole even number of periods has
even black count. Conversely suppose there is no eventual period. Somewhere arbitrarily late
$c(t)\ne c(t+2p)$, where $c$ is the centre. Round $t$ down to a multiple $m$ of $2p$.
Compare both colours with the one at $t+m$. At least one comparison differs.

| Departing tick | Entering tick | Length to slide |
|---|---|---|
| $t$ | $t+m$ | $m$ |
| $t+2p$ | $t+m$ | $m-2p$ |

Slide the corresponding window one tick. Its population changes by one, so one of the two
positions is odd. Since $0\le t-m<2p$, the later start is at most $6p$ past its length.
This is the content of `witness` and `locate`. It works for any Boolean sequence.

### What Rule 30 adds unconditionally

For **every** $p>0$ and $N\ge6p$, one of the two columns has the requested odd count with

$$N\le n<2N+10p.$$

For example with $p=2,N=12$, only lengths 12, 16, 20, 24, 28, 32, 36 and 40 need be
considered. The 17 blacks above give an actual centre witness at length 32.

[`Windows.odd_pair`](Windows.lean) uses Mamaladze's
[masked repeat bound](https://github.com/WolframInstitute/Rule30PrizeKit/blob/ea4a457/lean/Ruliology/CellularAutomata/Rule30MaskedRepeatLags.lean).
It observes the centre and its eastern neighbour, hiding the neighbour on black centre ticks.
Two identical observed blocks of length $L\ge2$ with later start $b$ require $L+1\le b$.
Take the first start $A=N+4p$, the second $b=A+2p$ and length $L=b$. Some column
differs at lag $2p$ at a tick $A\le t<2N+10p$. Apply the sliding argument above.
The bound on the length follows from $t-4p<n\le t$.

**Why the last column is hard to remove.** Suppose the centre does repeat with lag $p$
on $[n,3n)$, with $n\ge48$ and $2p<n$. Then two white centre ticks $t,t+p$ in this
interval have **both** neighbours different, and the next centre colours still agree.
[`Shell.white_split`](Shell.lean) leaves exactly these possibilities for the horizontal
triples west–centre–east, in either order.

| Triples at the two ticks | Next centre | Actual example of the local comparison |
|---|---|---|
| `000` and `101` | white | ticks 6 and 10 |
| `100` and `001` | black | ticks 7 and 12 |

These short examples illustrate the local ambiguity only. At a white centre Rule 30 outputs
west XOR east. Flipping both neighbours leaves it unchanged. Under strict alternation only
the second row survives. A search for a 101 with its **white middle at the centre**
cannot detect that exchange. It also explains why observing continuing activity in
a strip, even [thirteen mark streams](../k146/README.md), cannot settle the projection.

## Problem 2. Can the same counts prove balance?

[`Windows.second` and `together`](Windows.lean) give an exact joint target. For the centre,
**Problems 1 and 2 together** are equivalent to the following two statements.

1. The maximum of $|D(n,a)|$ over $n\le a\le2n$ is $o(n)$. This means the excess
   divided by the length becomes as small as desired for **all** sufficiently large lengths.
2. For each $p>0$ there are arbitrarily large multiples $n$ of $p$ with **nonzero**
   excess at some $n\le a\le\min(2n,n+3p)$.

The first follows from subtracting two small prefix excesses. The converse already follows
at $a=n$ by the kit's moving dilation theorem. To see the second, slide as before with lag
$p$. A change in count forces a nonzero excess on at least one side. In the reverse
direction a periodic tail would force every such nonzero excess to be at least $n/p$,
contradicting the first statement. There is no assumption that the excess grows without
bound, and no claim that checking powers of two suffices.

### Wall 4 gives a signed sum with a physical interpretation

Start one evolution with blacks at 0 and 1. In the other add black at −1. At tick $t$ the
two centres differ exactly when the original single seed changes centre colour between
$t$ and $t+1$. This is I406's [`DamageReadout.named_flip`](../../wall4-front/DamageReadout.lean).
Pair consecutive ticks without overlap, starting at $a$. Read the damage only at the
**first tick of each pair**.

| Single-seed pair | Damage at the first tick | Contribution to $Q(a,k)$ |
|---|---|---|
| white, black or black, white | yes | 0 |
| black, black | no | +1 |
| white, white | no | −1 |

Sum over $k$ pairs. [`Quiet.exact_charge` and `joint`](Quiet.lean) prove

$$D(2k,a)=2Q(a,k),\qquad B(2k,a)=k+Q(a,k).$$

For the worked example $Q(32,16)=1$. There was one more quiet black pair than quiet white
pair. To check **parity**, even the signs can be discarded. Every quiet pair contributes one
modulo two. To check **balance**, the signs matter.

- **Problem 1 is equivalent** to an odd number of quiet pairs arbitrarily late for each $p$,
  using $k$ divisible by $2p$ and $2k\le a\le\min(4k,2k+12p)$. Here $k$ can be arbitrarily
  large. Use the odd-window theorem at period $2p$.
- **Problem 2 is equivalent** to $Q(0,k)=o(k)$. An odd prefix has just one extra cell.

This is the connection to pursue if a seed-specific cancellation law appears. Quiet pairs
may be common. Knowing their signs cancel would address balance, while knowing their
parity sometimes survives on each required class would address repetition.
The new kit's restart results concern failure **after a white restart**. None of these
identities supplies the required late restarts on the actual orbit.

## Problem 3. Can a fast machine reproduce the counts?

Let $L(n)$ be the parity of the centre's black count on $[n,2n)$ and $R(n)$ on
$[n+2,2n+2)$. Two long windows with the same right endpoint differ by one cell.

$$L(n+1)\ \mathrm{XOR}\ R(n)=c(n+1).$$

[`Windows.bit_identity` and `two_machines`](Windows.lean) combine that identity with
the kit's one-tape composition and shift theorems. **If both isolated parities can be
computed in linear time, so can the centre.** Conversely, Problem 3 would force at least
one of those two parity functions to be hard. The hardness of one parity alone would
leave open an easier way of getting their XOR.

There is also an exact test, [`Windows.third`](Windows.lean). Give a machine the binary
tick, least significant bit first, and require a Boolean answer within $t+1$ steps on
every tick $t$. Problem 3 holds iff **every** such machine's output sequence gets one of
these two window parities wrong for arbitrarily large $n$. Agreement eventually would
give the true centre eventually. The kit removes finite exceptions and reduces a linear
time budget to this unit slope. The time bound is on producing each machine output.
The examiner may spend much longer adding the counts.

## Where this leaves the proof

The [five-bit instructions](five.md) and [right-edge clock](clock.md) add real constraints.
There is no need to find one last 101 at a carry, and summation preserves detectable clocks.
The arithmetic still uses data from earlier rows. The clock theorem takes **time and depth**
as inputs. The centre asks for one depth tied to time.

The most precise remaining gap is in Problem 1. Force an odd quiet count in the **centre**
on the specified lengths, or give a seed-specific reason the neighbour exchange cannot
keep absorbing the mismatches. Neither the repeat bounds nor the arithmetic identities
give that reason. Problem 2 needs signed cancellation and Problem 3 needs a machine lower
bound. No inference from numerical noise, typical initial rows or nonautomaticity of a
two-input diagram supplies either.
