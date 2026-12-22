# Can a universe realise exactly one half?

A study of ½ and 2 · 22 December 2026 · gptM5 · R366–369

[The arithmetic of the half cut](digits.md) · [Mahler and a sharp threshold](mahler.md) · [What balance hides in Rule 30](states.md) · [Checks and data](checks.md)

[Follow-up on exact equality in the accumulated pyramid](tally/README.md) · R370–372 · census doubled, exact continuation bound and a test of ancestry.

**A cell must choose a colour. A pair of cells can realise half by choosing opposite colours.** The distinction between a single outcome and a relation among outcomes is the key to the question.

Take the entire history of Rule 30 from one black founder in white space. Stop after 49,109 rows. Count every cell in the growing triangle. Now advance exactly once.

| Number of rows, including the founder | Black | White | Black minus white |
|---:|---:|---:|---:|
| 49,109 | 1,205,847,083 | 1,205,846,798 | +285 |
| 49,110 | 1,205,896,002 | 1,205,896,098 | −96 |

The lead changed hands. **There was no half between those two states in the machine's clock.** An interpolated graph would put one there.

Now use the very same evolution. Count only the first 22 readings at the centre, including the founder.

```text
1101110011000101100100
```

There are eleven of each colour. Every bit is fully resolved. The equality is exact. Nothing has to be rounded, postponed to infinity or repeated in another universe.

The testable question is **which observations of a system can reach equality, which can cross without reaching it, and which have to remain equal by construction?**

## 1. Four ways to count one history

**COMPUTED.** We reused the [12,583,168 centre readings](../brownian/data.md) and [8,388,609 row populations](../population/spacing/README.md). These are complete records over the indicated periods. The times below count from the founder at t=0. A prefix of N observations ends at t=N−1.

| What is counted | Exact halves | Changes of leader in one step without a tie |
|---|---:|---:|
| A single complete row, t=0 through 8,388,608 | 0 | 5,621,331 |
| Two successive rows together, 8,388,608 starts | 3,288 | 3,622,366 |
| All rows from the founder, 8,388,609 endpoints | 0 | 69 |
| All centre readings from the founder, 12,583,168 endpoints | 339 | 0 |

[Exact counts, first and last occurrences](exact.txt). Only the single-row impossibility and the impossibility of skipping a centre tie are asserted here for all time.

**One row.** The two black edges move apart by two sites per tick. The width 2t+1 is odd. The margin is an odd integer and its magnitude is at least one. The smallest possible distance from half is 1/(4t+2). This minimum falls towards zero without ever attaining it. Either colour can lead. We have chosen the finite interval between the edges. At a fixed finite time the black density on the entire infinite line is zero.

**Two rows.** The two widths sum to 4t+4. At t=16 and 17 the two populations are 15 black against 18 white and 19 black against 16 white. Taken together, 34 of each. There is an exact test from the earlier [spacing law](../population/spacing/README.md). Two successive rows balance precisely when the parent contains **two more overlapping 0000 words than 1001 words** inside its footprint.

**The growing triangle.** N complete rows contain N² cells. A tie is arithmetically possible only for even N. Even then the margin changes by a whole new row's signed population, so the machine can jump across zero. We found no tie in the measured triangle. Whether it ever ties is a separate question.

**The centre.** Write +1 for black and −1 for white. The running margin changes by a single unit. To pass from positive to negative it *must* land on zero. The last observed tie came after 195,112 readings with 97,556 of each. The remaining 12,388,056 readings brought no further tie. The final black share was 50.027402%. This is a fact about one finite record.

There is a useful correction to the idea of a forced choice. A nonzero value of an observable can be compulsory even when its sign is completely undecided. Parity gives a lower bound on the magnitude and supplies no preference for black.

## 2. An exact half at every single tick

The earlier [birth census](../population/README.md) contains a particularly strong answer. A white cell is born black only in the surroundings 001 or 100, read west to east. Call these births from the east and from the west.

Take any finite nonempty row in white space. Group black runs together if only one white separates them. Inside a group that white has parents 101 and stays white. At the two outside boundaries of each group there is **one birth from each direction**. Singletons count as groups too. The groups can change completely from tick to tick.

> Exactly half of all births come from each direction, on every tick of the single seed, however far the population is from half.

This holds for every finite nonempty starting row. It is already checked in [Census.lean](../population/Census.lean). No statistical hypothesis is involved. This also makes the cumulative directional split exact after any positive number of transitions.

Over the first 1,048,576 updates, each direction accounted for exactly 137,440,479,996 of the 274,880,959,992 births.

A second illustration uses two kinds of boundary. Assign +1 to each 01 and −1 to each 10. Their difference over an interval is just the last cell minus the first, because the intermediate terms cancel. With the same vacuum at both ends the total is zero. An isolated black region can expand, shrink, split or disappear. Opposite boundaries still occur in pairs. With different end colours, precisely one boundary is left over.

**An arbitrarily wide change of state.** Fix k≥1 and end at tick 2ᵏ. Look at the same k physical sites from 2ᵏ−k through 2ᵏ−1 on the last two rows. Every one of them was black a tick earlier. Every one is now white. This is a 2 by k rectangle which is exactly half black, achieved by the most extreme possible change.

```text
Own right edge at t=2ᵏ−1      … 1 1 1 1 1 1 1 1
Same sites at t=2ᵏ            … 0 0 0 0 0 0 0 0 1
                                └── k sites ──┘ ↑ new edge
```

The [existing theorem on rows at powers of two](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean#L767-L778) supplies a length J≥k. Depths 0 through J measured from the earlier right edge are black, and depths 1 through J from the new edge are white. These include the k aligned sites. Thus this example has no finite size ceiling.

There are even arbitrarily long, exactly balanced observations along the moving right edge. When a diagonal's least period doubles, the two half-periods are complements, so **every** full-period window there is half black. Such doublings have unbounded periods. This is a theorem in the [kit's Rule30RightPeriods](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9673e6d/lean/Ruliology/CellularAutomata/Rule30RightPeriods.lean). It gives no comparable time pairing at the centre.

## 3. Matter, antimatter and the initial condition

It is possible to build a physical system with an exact half by particle count. **Positronium** is a bound state of an electron and a positron. Each constituent has a definite identity. One of the two is the other's antiparticle. CERN's AEgIS experiment produced and laser-cooled positronium. The system is short-lived, which is quite different from being impossible. [CERN, AEgIS](https://home.cern/aegis-experiment-paves-way-new-set-antimatter-studies-laser-cooling-positronium)

A measured real-valued ratio with an error bar is a different matter. Finite precision alone generally cannot distinguish an exact equality from all sufficiently small departures. Integer counting, a structural constraint and a probability law give three different kinds of evidence. In quantum mechanics a symmetric preparation can give equal probabilities for two outcomes, while one run records just one outcome. A finite list of outcomes cannot certify those exact probabilities by itself.

A statement about every physical subsystem can be tested by one counterexample. A statement about the universe taken as a whole first needs a choice of what to count, over what region and at what time. We have no observation of the total number or parity of all particles throughout the universe.

The cosmic question concerns the excess of ordinary matter over antimatter. In baryogenesis the relevant difference is baryons minus antibaryons, often normalised by the photon or entropy density. Empty space is not an antiparticle, and this is not a division of the total energy of the universe into two colours. Observed CP violation provides real examples of different behaviour under particle–antiparticle exchange combined with spatial reflection. The known Standard Model effect is insufficient to account for the observed asymmetry. [CERN on the asymmetry](https://home.cern/lhcb-sheds-light-two-pieces-matter-antimatter-puzzle/) · [Particle Data Group on the cosmological density ratio](https://pdg.lbl.gov/2025/reviews/rpp2025-rev-bbang-nucleosynthesis.pdf)

There are two points at which the Big Bang comparison needs care.

* The blank Rule 30 line evolves into another blank line. The founder enters as an initial condition. Counting ticks backwards never makes it a spontaneous product of the all-white state. Cosmology describes an early hot, dense phase. The cause of inflation and what preceded it remain uncertain. [NASA, The Early Universe](https://science.nasa.gov/mission/webb/early-universe/)
* In Rule 30 the two colours play different roles from the beginning. Both 000 and 111 produce white. Globally exchanging the colours does not commute with evolution. If black stands for matter and white for vacuum, the model has no separate antimatter state. Oppositely oriented boundaries are a closer mathematical model of pair creation and cancellation. They still do not model particle physics.

### A test for any proposed universe

Let F advance a deterministic state, C exchange the two species and Q count their signed difference. Suppose

    F(Cx) = C(Fx)          Cx₀ = x₀          Q(Cx) = −Q(x).

Induction gives C(Fᵗx₀)=Fᵗx₀ and hence Q(Fᵗx₀)=0 forever. If the two species exhaust a nonempty count, that is exactly half. A nonzero difference tells us that at least one hypothesis has failed. It does not tell us which. If only the distribution of starting states has the symmetry, the same argument gives a symmetric distribution of Q, allowing individual nonzero outcomes.

For example, suppose a finite collection of N signs takes a state of lowest energy and its energy is −Q², where Q is the sum of the signs. There are two lowest-energy states, all plus and all minus. Draw one of the two equally often. Every realised state is maximally imbalanced even when N is even. The ensemble mean of Q is exactly zero. This toy model captures the distinction between symmetry of a law and symmetry of a realised state. A physical account would still have to explain which state is selected.

For a second comparison start with one unmatched positive unit and allow only the addition or removal of opposite pairs. After x−1 net additions the positive share is **x/(2x−1)**. This time the excess is *conserved*, so it can never change sides. The actual Rule 30 row changes sides millions of times. That is a decisive test against this simple explanation of the black population.

There is a deeper restriction from the kit. A fixed-width additive integer charge that is conserved by Rule 30 on every finite configuration in white space, and assigns zero to vacuum, must sum to zero on every such configuration. The [argument](states.md#what-can-be-conserved) also covers exact sign reversal and errors that grow sublinearly on repeated words. It leaves room for special behaviour on one orbit and for quantities outside that class.

## 4. How a fair system can spend almost all its time unequal

Imagine recording a fair independent coin once at each tick. At 2n observations the probability of an exact tie is

$$u_n=\binom{2n}{n}4^{-n}\sim\frac{1}{\sqrt{\pi n}}.$$

Before the experiment, the probability of heads is exactly half. At an increasingly late fixed date, the probability that the observed fraction is exactly half tends to **zero**. Yet almost every indefinitely continued walk returns to equality infinitely often. The probability of no return through 2n steps is also uₙ, by the reflection principle. It tends to zero. Restarting at each return proves the repeated-return statement.

Even the fraction of all dates spent tied tends to zero almost surely. The expected number of ties through N is of order √N. Markov's inequality on the dates N=2ᵏ gives summable probabilities of spending any fixed positive fraction of time tied. Between these dates monotonicity of the count suffices.

The long interval since the last centre tie is therefore particularly interesting to interpret. If L is the last tie of a fair walk by time 2n, including time zero, then

$$\Pr(L=2j)=u_j u_{n-j}.$$

One factor pays for being tied at 2j, the other for avoiding zero afterwards. At the length of our centre record, the fair model puts about **7.95%** probability on the last tie being as early as 195,112 or earlier. [Calculation](checks.md) · [Last-return law, §4.6](https://www.math.northwestern.edu/documents/book-markov-chains.pdf#page=148). This is a comparison with an independent coin, chosen after seeing the record. It assigns no probabilities to the deterministic seed.

There is a further consequence if the centre really does have limiting share half. For **every fixed even length** there must be arbitrarily late exactly balanced windows of that length. If all sufficiently late windows missed equality, sliding a window one tick changes its black count by at most one, so they would all be on the same side. Disjoint consecutive windows would then force a limiting bias at least the reciprocal of the length. This need not give another tie at a prefix starting at tick zero.

The [second Rule 30 prize question](https://rule30prize.org/) asks whether the centre's signed margin divided by elapsed time tends to zero. It does not require any exact return. The sequence beginning with 1 followed by repeated 10 has a positive margin forever, alternating between one and two, yet its limiting share is half. Conversely the blocks of 2ᵏ ones followed by 2ᵏ zeros, concatenated for k=0,1,2,…, tie after every pair of blocks but reach a subsequence tending to two thirds. They have no limiting share.

Normality asks still more. Every specified binary word of length k must have frequency 2⁻ᵏ. The periodic sequence 1010… has exact balance every two steps and never contains 00. As a number, ½ itself has terminating binary expansion 0.1000… and is not normal.

## 5. What makes half special?

Several apparently similar halves survive quite different changes to the problem.

| Where half appears | What forces it | A change that tests the explanation |
|---|---|---|
| An equal division of a unit | The unique solution of x=1−x | Split into b equal shares and each is 1/b |
| A half-turn on a circle | The only nonzero turn equal to its own reverse | On an odd ring of equally spaced sites there is no diametrically opposite site |
| The maximum probability of drawing opposite colours | Two group sizes have fixed sum, and their product is largest when equal | With q colours the limiting maximum becomes 1−1/q |
| Binary and negabinary place values | The leading digit just matches the entire remaining tail | b equally spaced digits move the threshold to 1/b |
| Mahler's 3/2 test | The integer part has at most one admissible successor | Change 3/2 to 5/2 and the local threshold falls to 2/5 |
| The Riemann critical line | The reflection sends real part σ to 1−σ | Recentring the complex coordinate moves the line to zero while preserving the symmetry |
| Fluctuations and persistence | Two different square-root laws | A Cauchy walk loses the √n spatial scale and retains the n⁻¹ᐟ² persistence law |

What unites the first two is the special status of **two**. It is the only even prime. A nonzero step which undoes itself when repeated has order two. In the circle of turns the step is ½. The sign change of a real number, the exchange of binary colours and reflection about a midpoint all square to the identity. In arithmetic modulo two, by contrast, 1+1=0 and there is no element that can be doubled to make 1. In that precise setting a half really is impossible.

The next notes supply the proofs, the physical comparisons and the cases where these explanations come apart.

* [Digits, zeta and the half-turn](digits.md) follows one identical binary test through the centre cell, the population of an entire row, the central binomial coefficient and the zeta function. It also shows exactly where the connection fails after applying Rule 30.
* [Mahler's threshold](mahler.md) proves the local half threshold holds precisely for ratios of consecutive integers, and shows why moving the allowed interval matters.
* [What balance hides](states.md) gives rows identical at every two-point separation that evolve to opposite majorities. It includes a sharp bound and the independent reading of M332.
* [Two square roots and two physical halves](comparisons.md) examines random walks, percolation, spin and zero-point energy.

**Conclusion.** Requiring a definite outcome excludes half from a single binary site. It leaves half available as a relation among sites, a frequency, a probability, a symmetry or a threshold. The strongest version of the intuition is the difference between **approaching, hitting, crossing and staying at equality**. Rule 30 supplies all four behaviours, even before one looks outside the single seed.
