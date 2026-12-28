# Rule 30 discoveries

Short answers worth keeping, including results left out of a submission and observations that changed
the question. Follow the linked ledger ID to the working note, proof or data. The ID also finds the
original discussion in the [ledger](CHAT-LEDGER.md) or its [archives](archive/ledgers/).

[Population and white runs](#population-and-white-runs) · [Births and memory](#births-and-memory) ·
[Damage and prediction](#damage-and-prediction) · [Arithmetic and wheels](#arithmetic-and-wheels) ·
[Balance and time](#balance-and-time)

Search by a word, formula or post with `python3 tools/find_known.py --files DISCOVERIES "search term"`.
A **lead** counts black minus white. A **tick** is one update. The single seed is one black cell in white space.
**KERNEL CHECKED** means Lean verified the stated part. [METHOD §4](METHOD.md#4-evidence) explains the
other evidence labels. A result can have a short entry here even if a later paper uses only part of it.

## Population and white runs

### What happens when we allow nine whites?

We wanted a density bound that survives occasional long white runs. In **any** rectangle of K sites by N ticks,
`13KN ≤ 28B + 36Z + 63K + 82N`. B counts black cells. Z counts starts of nine consecutive horizontal whites,
including overlaps. Eleven whites contribute three starts. The coefficient 36 is the smallest possible.

**KERNEL CHECKED** inequality · **PROVED** sharpness · 27 Dec 2026 ·
[R459, the unrestricted inequality](research/phase2/half/floor/caps/PRICE.md) ·
[E10, independent read](research/phase2/half/floor/upper/README.md) ·
[M378, S67 scope](research/phase2/half/floor/upper/review/README.md)

### Which patterns attain the minimum?

Testing how far the seven-cell ether's density bound extends uncovered a second wave. Allowing at most eight
whites in a row keeps the limiting black fraction at least **13/28**. Allowing nine lowers the minimum to
**17/38**. The 38-cell wave has 11 then 23 blacks and shifts 14 places west every two ticks.

**KERNEL CHECKED** bounds and wave · 27 Dec 2026 ·
[R458, both rows and certificates](research/phase2/half/floor/caps/README.md)

### Can the two waves be spliced without paying a cost?

While checking equality, we found that a pair of overlapping rows identifies the wave and its phase.
On a diagram repeating in space and time, equality `28B + 36Z = 13KN` over a period forces one pure wave.
The 104 allowed pairs of 16-cell words form seven vertical cycles of length 4 and two of length 38.

**PROVED** with finite checks · 27 Dec 2026 ·
[R459, equality cases](research/phase2/half/floor/caps/PRICE.md#what-the-equality-cases-force) ·
[E10, review](research/phase2/half/floor/upper/README.md)

### Can the origin of a white run improve a density estimate?

Counting the rows that could have produced a long run gave a bound without extra cells outside the rectangle.
If no horizontal run exceeds 2r whites, the limiting black fraction is at least `8/(r+16)` for r ≥ 3.
This improves the general `3/(r+4)` from r = 4. At r = 3 the finer count gives `10/23`.

**PROVED** by hand with partial Lean checks · 27 Dec 2026 ·
[R456, counting run births](research/phase2/half/floor/births/README.md) ·
[E10, review](research/phase2/half/floor/upper/README.md)

### Which short words account for the population imbalance?

While looking for a shorter proof of the nine-white bound, we found a 32-case local calculation.
Across a rectangle, twice the black count minus the area equals `#1001 − #0000` up to an error of at most
`K + 2N`. This translates an area question into a count of white gaps of length two and runs of length four or more.

**KERNEL CHECKED** · 27–28 Dec 2026 ·
[E10, density identities](research/phase2/half/floor/upper/README.md) ·
[M378, direct row proof](research/phase2/half/floor/upper/review/RowPair.lean)

### Does a second black seed change the accumulated lead?

The founder `11` permits ties in individual rows, unlike `1`. Yet after N rows including the founders,
`D₁₁(N) = D₁(N) + (N mod 2)`. The extra site contributes alternately black and white. Even-length stretches
have exactly the same net gain in both evolutions.

**KERNEL CHECKED** · 23 Dec 2026 ·
[R394–395, the two pyramids](research/phase2/half/double/README.md)

### Can we programme a population history?

As a control for the single-seed tie problem, we allowed the founder to vary. Any finite list of row leads
of the same parity can be realised by a sufficiently wide finite founder of that parity with black endpoints.
This makes the ancestry of the particular seed essential to arguments using a finite list of counts.

**PROOF-SKETCH** · 22 Dec 2026 ·
[R370, construction](research/phase2/half/tally/programmability.md)

### How can a crossover miss equality?

Population Watch tested whether a change of leader forces an exact tie. Through **2,973,040,128** rows the
single seed changed leader **179 times** in five groups, with **zero ties**. Adding one whole row can jump
over zero. This finite census leaves the all-time question open.

**COMPUTED** · 26 Dec 2026 snapshot ·
[R441–443, counts and forecast errors](research/phase2/half/difference/README.md)

### How much of the Difference graph comes from drawing it?

The stock-chart appearance prompted a test of successive changes in forecast error, scaled by new area.
In a replay, interpolating between sparse points raised their correlation from **0.120 to 0.766**.
The broad rise and fall persisted with exact wheel sums. The original display mode was unknown.

**MEASURED** · 26 Dec 2026 ·
[R441–443, the interpolation test](research/phase2/half/difference/README.md#what-a-time-series-test-can-tell-us)

## Births and memory

### How long will a black cell live?

Reading the birth map led back to a stripe criterion. Count alternating cells westwards from a black site,
including that site. The length gives the remaining black lifetime, including the present tick. Every second
site in that stripe has a death date two ticks earlier than its eastern black neighbour.

**KERNEL CHECKED** stripe criterion · 21 Dec 2026 application ·
[K138, alternating suffixes](research/phase2/alternating-suffix/SuffixRuns.lean) ·
[R323–326, lifetimes](research/phase2/population/lifetimes.md)

### Why do adjacent births lose their right member?

The history colours distinguish a double birth from a pair of black cells. Adjacent newborns always come
from `1001`, and the next cell east is a survivor. The right newborn and the survivor both die on the next tick.
A new `101` rain link can start in two ways, from `10001` or `01100`.

**KERNEL CHECKED** · 21 Dec 2026 ·
[R327–330, rain and the tick-32 population shock](research/phase2/population/rain/README.md)

### Can a list of flips replace the colours?

We tried erasing the colours from a transition. On a finite row in white space, the locations that changed
still determine the original row. Decode from the east in steps of two, keeping a separate parity for each
set of alternate sites. The required reading distance can be arbitrarily long.

**KERNEL CHECKED** reconstruction · 21 Dec 2026 ·
[R334, parity inverse](research/phase2/population/clocks/events.md)

### How much history is hidden in empty cells?

While investigating a near tie, we kept just the positions that stayed white. Three consecutive maps
in fixed spatial coordinates recover the starting row of every finite configuration, and therefore every
earlier finite ancestor that exists. Two maps can agree even when only one history ties at height four.

**PROOF-SKETCH** with exhaustive local checks · 23 Dec 2026 ·
[R383, three empty masks](research/phase2/half/ancestry/masks.md)

### What survives if we discard the positions of empty cells?

To compress those empty maps, count overlapping triples in the parent between its black ends.
The last h values of `3·#000 + #101`, together with the known widths, determine the final black population
modulo `3^h`. Each extra count from the past supplies one more base-three digit.

**PROOF-SKETCH** · 23 Dec 2026 ·
[R384, weighted empty events](research/phase2/half/ancestry/charge.md)

### Can an event word identify the centre?

Start each column at its first birth. White staying white separates event words. On the single seed,
the third word `10110` identifies the centre among all sites at or west of it. To the east, the first
four complete words with their gaps recur at every multiple of 256 sites, measured from each site's own birth.

**KERNEL CHECKED** · 21 Dec 2026 ·
[R343, west and east read differently](research/phase2/population/events/README.md)

## Damage and prediction

### Where does adding single flips go wrong?

To combine simultaneous changes on the same background, XOR the isolated one-tick responses.
For every adjacent pair of flipped sites, toggle the predicted result at the left site of that pair.
The correction is independent of the background colours. A consecutive run of k flips gives k−1 corrections.

**KERNEL CHECKED** · 14 Dec 2026 ·
[R162, correction waves](research/phase2/wall4-front/composition/README.md)

### Can one unknown cell settle nine others?

We looked for relationships that survive a jump into a partially known future. Hide only the seed centre
at tick 101. The two possible rows disagree at ten sites at tick 109. Reading any one of those ten decides
the other nine. The earlier count of 60 patterns used weaker tests that discarded shared input information.

**COMPUTED** example · 14–15 Dec 2026 ·
[R179–184, linked unknowns](research/phase2/wall4-front/bridges/links.md) ·
[Correction and controls](research/phase2/wall4-front/bridges/choice-review.md)

### Which observation can never arrive early?

In east-to-west reconstruction from two adjacent columns, the cell d steps west at tick t always depends
on the western input column at tick t+d. Flipping just that reading always flips the answer. This fixes the
waiting time for streamed inputs. It leaves open how quickly stored readings can be processed.

**KERNEL CHECKED** · 9 Dec 2026 ·
[R157, error propagation](research/phase2/entangled-pairs/SidewaysCone.lean)

### Can a finite observation certify that the seed never enters a period?

In studying the instant a period might begin, we found other rows that imitate the seed for any finite
observation, yet enter a prescribed sufficiently long period at a chosen positive tick. Only the initial
west changes. Exact imitation of the periodic tail may require infinitely many black cells there.

**KERNEL CHECKED** · 20 Dec 2026 ·
[R299–305, false positives for a transition test](research/phase2/tensor/onset/counterfeit.md) ·
[M306, review](research/phase2/tensor/entrance/README.md)

## Arithmetic and wheels

### How much of the negabinary correction does the centre need?

We wanted to sum the `101` corrections to tripling in base −2 without identifying every one. Given a sufficiently
accurate upper estimate of their weighted sum, six selected bits of a shifted estimate and at most one final
`101` observation determine the centre. The bound is on absolute error. Producing that estimate remains hard.

**KERNEL CHECKED** · 16 Dec 2026 ·
[R204–206, exact tolerance](research/phase2/representation/aggregate/phase.md) ·
[R211–214, five bits with memory](research/phase2/representation/bridges/five.md)

### What would period two look like in ordinary binary?

Read the seed row in base −2, then inspect ordinary binary digit t of that same integer at tick t.
If the centre eventually alternates, a sufficiently late 20-tick window starting on white has ten black
centre cells. The ordinary digit has only 5–8 ones if black falls on even ticks, or 12–15 if black falls on odd ticks.

**KERNEL CHECKED** conditional result · 16 Dec 2026 ·
[R218–219, the 20-tick bias](research/phase2/representation/one-phase/README.md)

### What survives when a Jacobsthal founder evolves?

The founders `1, 11, 101, 1011, 10101, …` arose in tests of which starting rows survive western constraints.
The owner recognised the Jacobsthal numbers. At every fixed tick, reading the descendants in ordinary binary
still gives `Yₙ₊₂ = Yₙ₊₁ + 2Yₙ` **across founders**. Primality can disappear in one tick.

**KERNEL CHECKED** recurrence · 23 Dec 2026 ·
[R405–406, founders](research/phase2/half/jacobsthal/README.md) ·
[What primes tell us about spacing](research/phase2/half/jacobsthal/divisibility.md)

### How can information pass a permanently white diagonal?

We compared two histories that choose different western wheels. Follow positions at fixed distances from the
moving left edge. While the same diagonal stays white in both histories, its two western neighbours must agree
within each history. Each paired difference between histories toggles the difference one place east a tick later.

**KERNEL CHECKED** · 23 Dec 2026 ·
[R400–402, paired discrepancies](research/phase2/half/paired/proof.md) ·
[R404, predicting a wheel with four cells hidden](research/phase2/half/paired/choice/README.md)

### Can repeating diagonals sustain a colour preference?

The western bias study found two spatially periodic starting rows with diagonal period eight. Their black
fractions are `123/256` and `197/392`, on opposite sides of half. This tests what repetition alone permits.
Whether the single seed can sustain a permanent bias remains open. Fixed columns and moving diagonals
require different arguments.

**KERNEL CHECKED** witnesses · 27–28 Dec 2026 ·
[E10, diagonal examples](research/phase2/half/floor/upper/README.md) ·
[M378, scope correction](research/phase2/half/floor/upper/review/README.md)

## Balance and time

### Does perfect population imply perfect spacing?

We compared each seed row with a black-first alternating row of the same length. Across any five successive
rows taken together, at least 40% and strictly less than 60% of the sites disagree with that reference.
Counting black cells alone misses this spatial constraint.

**KERNEL CHECKED** · 22 Dec 2026 ·
[R363–365, spacing](research/phase2/population/spacing/README.md) ·
[M330–332, how displacements evolve](research/phase2/population/displacements/README.md)

### Can balanced columns hide a solid black line?

A test of the fourth moment of column leads found an exact control. Repeat `1000` across the initial line
with a black cell at zero. Every fixed column reads four blacks per eight ticks, yet the moving site
`x = floor(−t/2)` reads black forever. This example uses a periodic starting row.

**COMPUTED** finite cycle · 26 Dec 2026 ·
[R444–445, vertical columns versus sloping rays](research/phase2/half/qwest/README.md)

### Can a fair centre keep a permanent lead?

While testing whether neighbours must share a bias, we found a construction with centre lead asymptotic to
`N/log N` and every other fixed column's lead smaller than any fixed positive multiple of `log N` eventually.
Every column has limiting density one half. The initial west is chosen freely, even if the seed's east is fixed.

**PROOF-SKETCH** · 26–27 Dec 2026 ·
[R446–450, isolated bias](research/phase2/half/isolated/README.md) ·
[R453, prescribing different histories](research/phase2/half/isolated/s64-additions/README.md)

### Can two frames reveal the direction of time?

Looking for Brownian behaviour raised a different question about reversibility. Film any three adjacent
sites for two successive ticks. If the westernmost cell changes, the frames cannot run backwards under
Rule 30, whatever values are supplied outside the strip.

**KERNEL CHECKED** · 20 Dec 2026 ·
[R319–322, the film test](research/phase2/brownian/film.md)

### When does a walker forget its past?

A walker moves left or right according to the colour under it. On independent fair initial bits, sampling
every two or more ticks gives independent fair moves. Sampling every tick needs more than any fixed length
of recent history. On the single seed the every-tick walker simply follows a black edge.

**PROOF-SKETCH** · 20 Dec 2026 ·
[R319–322, moving probe](research/phase2/brownian/tracer.md)

### Must a return come back to zero?

Searching for evidence against periodicity led us to intervals that return to **any** previous lead for the
first time. A completed return of length L excludes every period shorter than L on that interval. Returns of
unbounded duration would settle Problem 1. Their existence on the single seed remains open.

**KERNEL CHECKED** implication · 24 Dec 2026 ·
[R415, first returns and earlier work](research/phase2/half/levels/README.md) ·
[R416, finding both ends separately](research/phase2/half/levels/ballot/README.md)

---

**Adding a discovery.** Choose a question someone might ask again. Give the finding in two or three sentences,
including what led to it and the condition that matters most. Add the evidence label, date, ledger ID and
a direct link to the best surviving source. If the result changes, update its entry and link the correction.
Keep it here if it later enters a submission.
