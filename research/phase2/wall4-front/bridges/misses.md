# What two consecutive misses would force

R170–R175 · 14 December 2026 · [How often phases miss](frequency.md)

Count wheels inward from the black left edge. A permanently white wheel is
a divider. A **miss** on an interval means the chosen tick contains no
black run of length $1,4,7,\ldots$ with both bounding whites inside it.

**Bounded result.** Let $L<A<B$ be dividers in a recurrent black-edged
strip. Suppose the old clock first fails at $A+1$, and $B$ is the next
divider after $A$. If $A-L>2400$ and $B-A\le513$, two consecutive ticks
cannot both miss on $[L,B]$. Other dividers may lie between $L$ and $A$.

The bound uses **COMPUTED** exclusions and a **PROOF-SKETCH** for their
application. It needs a long missed segment **before** the clock loss.
Wall 3 asks about a single chosen tick and the two intervals **after**
the loss. The two tests have different hypotheses.

## Read the closing source

**KERNEL CHECKED** in [Opposition.lean](Opposition.lean), especially
`boundary`, `bounded`, `wrong`, `adjacent`, `two_intervals` and `white_gap`.

Take any two dividers $U<V$. Write $P_j(t)=d(V-j,t)$ for the colour
$j$ steps back from the closing divider. The source is $S=P_1$. The
wheel recurrence gives

$$P_0=0,\qquad P_2=S,\qquad
P_{j+2}(t)=P_j(t+1)\oplus(P_j(t)\lor P_{j+1}(t)).$$

Starting at tick $u$, let $r$ be the length of the first constant run of
$S$ before the colour changes. Wheel $U+2$ is black forever. This forces
the change to exist with $2r+3\le V-U$. At tick $u$ the first two cells
back from $V$ both read $S(u)$. Positions $3$ through $2r$ are white,
position $2r+1$ is black, and position $2r+2$ is black precisely when

$$S(u)=r\bmod 2.$$

Wrong parity gives `010` centred at $V-2r-1$. For two consecutive
misses, $r>1$ would require the same bit to match both $r$ and $r-1$
modulo two. So the source must start with one black followed by a
positive **even** number of whites. Three successive misses are impossible.

With misses at $u,u+1$ across $[L,B]$, apply this at both $A$ and $B$.
The first child $A+1$ rises from white to black, and the segment $[A,B]$
starts `0011` at $u$. Every internal gap between black runs has exactly
two whites. One white, or at least three, would produce `010` at the
next tick. This rule needs black runs on **both** sides of the gap.
The initial R170 check incorrectly included truncated gaps. For example
`011000000` read backwards has no second black run.

## From 1,093 candidate segments to gap eight

All counts below are **COMPUTED** by gptM5. Width $g=B-A$ is a distance,
so the stored segment has $g+1$ cells.

1. [backwards.py](backwards.py) recovers the $2n$ cells before a divider
   from $n$ future source bits starting at $u$. Each pair of backward
   steps consumes one bit. [cones.py](cones.py) grows these words to
   $n=256$ at $B$, checking both missed ticks wherever determined. For
   $g=2n$ the last recovered cell is $A$. For $g=2n+1$ append the known
   white $A$. Require the `0011` entrance and the two-white rule above.
   This gives **1,093** candidates for $5\le g\le513$.
2. For each candidate, seek an earlier copy of the same segment. Guess
   the penultimate parent bit beside the white $B$ and solve westward
   by the recurrence. Require $A$ white and $A+2$ black. The incoming
   source at $A-1$ remains free. Recurrence requires a positive-length
   path back to the target. The search exhausted the possibilities for
   **1,007** segments. **64** returned, and **22** were unresolved at
   the search limits of 2,000 states or 256 levels. Keep all 86.
3. In [limits.py](limits.py), `left_words` and `admits` test the
   source at $A$. Its first $n$ bits must describe a missed pair on
   the $2n$ wheels just before $A$. Require $A-L>2n$, so this partial
   row lies in the missed window. Any terminal gap in the reversed
   reading is a prefix of a permitted gap, since $L+2$ is black and
   the full window is white-bounded. Use each source to advance the
   candidate segment for $n$ ticks, keeping $B$ white throughout. At
   $n=320$ all 22 unresolved shapes disappear. The other 64 are copies
   of the [five-tick ring](../../../m29/white-return-block.md), with
   initial segment `00111111` repeated $g/8$ times and a final white.
4. [crossing.py](crossing.py) uses the opposite phase. If $P$ is the
   old clock, the source repeats after $P$ and the first child is
   complemented. From source bits $s_j$ we know the opposite child
   $z_0=1$, $z_{j+1}=z_j\oplus s_j$. Test whether the wheel $g$ places
   beyond $A$ can still stay white. No reset condition is imposed on
   this opposite phase.

The last test retains **suffixes** of temporal columns. Given two
successive columns $a,b$, the next one satisfies
$c_{t+1}=a_t\oplus(b_t\lor c_t)$. After the first black of $b$, the new
$c$ is independent of its starting colour. Keep the common suffix of
$b,c$ from that update on. If $b$ is all white, branch on both starting
colours. A permanently white $c$ requires $a=b$ at every step with a
known following tick. Discarded prefixes can only weaken this test.
Insufficient suffix length or more than 4,096 states leave later gaps
unresolved.

| Source length $n$ | Earlier source words | Segment/source pairs before opposite test | Pairs left | Gaps left |
|---:|---:|---:|---:|---|
| 320 | 10 | 323 | 216 | 8 and multiples of 8 from 176 to 512 |
| 600 | 11 | 68 | 28 | 8 and multiples of 8 from 320 to 512 |
| 1,200 | 10 | 196 | 3 | 8 |
| 1,800 | 13 | 67 | 2 | 8 |

The rows count histories of different lengths. One shorter word can have
several extensions. The 1,200-bit row suffices for the stated result.
The 1,800-bit row assumes $A-L>3600$. At positive clock exponents the
kit's [first-loss gap theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30FirstLossBounds.lean)
requires $g\ge21$. At exponent zero the
[small-clock theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/4eb0a06/lean/Ruliology/CellularAutomata/Rule30DoublingLanes.lean)
already catches every phase. This disposes of gap eight.

As a separate control, if the complementary child repeats `10001`
**forever**, the periodic propagation in [crossing.py](crossing.py)
first returns a white column at 75. A finite trace does not justify
imposing this period.

## Why a whole family of ring lengths cannot survive

**PROOF-SKETCH.** Suppose a complete ring segment occurs at a tick and
$g\equiv40\pmod{80}$. Its five rows in wheel order repeat the blocks

```text
00111111   01110000   01100100   01101111   00100100
```

The actual segment must eventually depart, since its prefix clock is a
power of two and the ring has least period five. At the first different
tick only wheel 1 relative to $A$ can differ. All later source bits may
be arbitrary. Number this tick zero and let $D_j(t)$ denote the ring.
The leading difference travels to $1+2t$. The difference $e_t$ at $2t$,
one place behind it, obeys

$$e_0=0,\qquad e_{t+1}=e_t\oplus[\,D_{2t+2}(t)=0\,].$$

Indeed the leading difference flips the first input of an OR whose
other input is the common colour at $2t+2$. It passes exactly on white.
In 20 steps the sampled positions run through all four even residues
modulo eight at all five phases, once each. The rows contain respectively
$1,3,3,1,3$ whites on those residues, **11** in total. Thus each 20-step
block toggles $e$. At $t=g/2$ an odd number of blocks has elapsed. The
actual wheel $B$ must differ from the white ring value, a contradiction.
This argument has no width cap. The separate [departure search](depart.py)
blocked every departure phase at 48 of the 64 tested multiples of eight.

**Remaining possibility.** If two fixed consecutive ticks both lack
arbitrarily deep resets, choose $L$ beyond their last resets. Every
first loss more than 2,400 wheels farther in must then have next-white
gap at least 514. No bound on those gaps has been shown. The
[frequency argument](frequency.md) controls how many ticks can escape.
It cannot pick the prescribed tick.
