# What the random rows missed at period four

**PROVED (Lean, conditional).** If the centre of the single-seed orbit eventually
reads $0001$ in a loop, one bit that never settles into a period must appear at
**all fourteen sites from $-11$ to $+3$ other than the centre**. The readings use
eleven dates, counting both endpoints. This is a necessary consequence of that
particular clock. It gives no proof that the clock can occur.

## Where to look

Call the first white tick of a block phase 0. Choose a sufficiently late second
white tick $s$ (phase 1). Let $a$ be the colour immediately west of the centre
at $s$. Read the table again four ticks later, and again indefinitely. A minus
sign in the last column means to swap black and white. The same offsets and
signs work at every repetition.

| Column | Date | Colour |
|---:|---:|:---:|
| −11 | $s-10$ | $1-a$ |
| −10 | $s-9$ | $a$ |
| −9 | $s-7$ | $1-a$ |
| −8 | $s-7$ | $a$ |
| −7 | $s-6$ | $1-a$ |
| −6 | $s-5$ | $a$ |
| −5 | $s-4$ | $1-a$ |
| −4 | $s-3$ | $a$ |
| −3 | $s-2$ | $1-a$ |
| −2 | $s-1$ | $a$ |
| −1 | $s$ | $a$ |
| +1 | $s$ | $a$ |
| +2 | $s-1$ | $a$ |
| +3 | $s$ | $1-a$ |

The bend at $-9$ matters. The formula is not uniform translation of a wave.
In the proof, $s=U+4k+13$ for a fixed late block start $U$.
See [FourClock.lean, Fourteen and fourteen_high](FourClock.lean).

## Why the clock matters

The key input is the kit's
[Rule30PeriodFourSkeleton.skeleton_0001_explicit](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30PeriodFourSkeleton.lean#L275-L287).
Far enough along, site $-1$ has the form $(0,a_k,0,1)$ in each block, and $+3$ is
black at block starts. If $a_k$ were eventually periodic then $-1$ would be too.
Jen's theorem forbids this when the centre is periodic.

Invert Rule 30 one site at a time. From consecutive sites $X,Y$ recover their
western neighbour at tick $t$ as $X(t+1)\oplus(X(t)\lor Y(t))$. Across the
needed four blocks, the western readings in the table depend on only four free
bits. The proof checks the resulting Boolean formulas on every choice. No
statistics of the free stream are assumed. On the right, site $+2$ at phase 0
reads the next value at $+1$ because the centre and $+1$ are both white.
The black at $+3$ then makes its child the complement of $+2$, regardless of $+4$.

After any common deletion, a nonempty chain of positive-lag XOR differences
cancels the signs. At arbitrarily large lengths $n$ this common stream needs a
binary linear recurrence of order strictly above $n/2$. The conclusion concerns
one signal, even though fourteen observers can read it.

## Three tests with different hypotheses

1. **Random eastern rows.** Drive the centre externally with $0001$. Propagate
   the right half and reconstruct a compatible west. Across 128 simultaneous rows
   the best white phase had five columns copying its $-1$ bit in the large box.
   One apparent extra reading was $+1$ eleven ticks later. A different initial row
   broke it.
2. **All finite cones in a specified box.** Fix the centre for dates 0 through 48.
   For each phase at 20 through 23 test every noncentral column from $-12$ to $+12$
   and every shift from $-12$ to $+12$, with either polarity. The maximum counts
   are 5, 3, 5 and a constant. For the second test impose $+1=0$ at block starts
   0 through 44, the late condition from
   [PeriodFourCoupledEntry](https://github.com/WolframInstitute/Rule30PrizeKit/blob/e03ad56/lean/Ruliology/CellularAutomata/Rule30PeriodFourCoupledEntry.lean#L420-L430).
   The counts become a constant, 7, 9 and a constant. These are finite SAT results
   with replayable witnesses, independent of an infinite tail.
3. **One actual orbit.** The stronger skeleton freezes the nine-copy phase. It
   also forces extra copies on the surviving seven-copy phase. That is how a
   test that looked exhausted at five led to the fourteen above.

One cannot substitute a collection of driven histories for the actual late
singleton orbit. Even a condition that correctly fixes one entry cell can leave
spurious freedom elsewhere. The fourteen sites are a certified set. Maximality
has not been established.
