# Rule 30 discoveries

Short answers worth keeping, including results left out of a submission and observations that changed
the question. Follow the linked ledger ID to the working note, proof or data. The ID also finds the
original discussion in the [ledger](CHAT-LEDGER.md) or its [archives](archive/ledgers/).
The entries reach back to October 2026. Older references marked Placego link to a pinned archive commit.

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

**KERNEL CHECKED** inequality and sharpness (`wave38_nine_windows`) · 27–28 Dec 2026 ·
[R459, the unrestricted inequality](research/phase2/half/floor/caps/PRICE.md) ·
[E10, independent read](research/phase2/half/floor/upper/README.md) ·
[M378, S67 scope](research/phase2/half/floor/upper/review/README.md) ·
[E12, streamlined S67 cut](research/phase2/half/floor/upper/cut/README.md)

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

### Can white-run density floors be lifted to table-free unrestricted prices for every length?

Every horizontal white block `0^m` (`m ≥ 2`) has exact Rule 30 parent set `{0^{m+2}, 1^{m+2}, 1^{m+1}0, 1^m01}`,
giving the exact bulk telescoping law `|Z(0^m) − Z(0^{m+2}) − Z(1^{m+1}) − Z(1^m01)| ≤ K + N`. Combining this
hierarchy with exact 8-case and 16-case local conservation laws (`|5B + 3Z(000) + Z(101) − 3KN| ≤ 2K + 5N`,
`|Z(1100) − Z(1001)| ≤ K + N`, `|Z(0000) + 6Z(1000) + 2Z(101) + 5Z(1001) − KN| ≤ 9K + 16N`), a uniform
finite-state black-run potential, and newborn/inherited word splits of at most 256 cases yields three
table-free, cap-free, zero-exterior-margin unrestricted white-run price families in pure core Lean 4.35:
`3/(r+4)` for all `r ≥ 2` (with sharp `r = 2` price `KN ≤ 2B + Z(0^5) + Z(0^5 1) + 14K + 158N`), `5/(r+9)`
for all `r ≥ 3` (`30KN ≤ 6(r+9)B + (15r−10)Z(0^{2r+1}) + O_r(K+N)`), `8/(r+17)` for all `r ≥ 8`
(`24KN ≤ 3(r+17)B + (12r−38)Z(0^{2r+1}) + O_r(K+N)`), and `8/(r+16)` for all `r ≥ 25`
(`24KN ≤ 3(r+16)B + (12r−26)Z(0^{2r+1}) + O_r(K+N)`). By contrast, primal invariant-measure LPs show that
`0^8 @ 13/28, C = 36` closes at cone width `12` (`4,096` patches), while `0^9 @ 13/28, C = 36` fails through
width `13` via an explicit 871-support pseudo-measure (`28B + 36Z(0^9) − 13 = −0.2201`) that mimics `wave38`'s
density while dodging its global phase lock.

**KERNEL CHECKED** 17 theorems (`Rule30WhiteRunAlgebra.lean`) · **COMPUTED** `w = 3..6` basis and `0^5..0^9` LPs · 28 Dec 2026 ·
[E18–E19, white-run preimage algebra and unrestricted price families](research/phase2/half/algebra/README.md) ·
[Rule30WhiteRunAlgebra.lean](research/phase2/half/algebra/Rule30WhiteRunAlgebra.lean)

### Do the three families need to be separate?

No. One law holds for every length, with no finite table. The row before m white cells has m + 2 white cells, or m black cells with another
black cell among the next two, and the number of these black words is convex in m. Three small tables turn it into
`14KN ≤ (r+29)B + 7r·Z(0^(2r+1)) + O_r(K+N)` for all r ≥ 2. So without 2r + 1 adjacent white cells the density is at least **14/(r+29)** in the
limit, and west of two adjacent columns of period P, the left one black at least once, at least **14/(P+28)**. For five whites the sharp price is
`KN ≤ 2B + Z(0^5) + K + 3N`. Both coefficients are best possible.

**KERNEL CHECKED** · 29 Dec 2026 · [M389, S71](research/phase2/half/algebra/s71/README.md), after [M388](research/phase2/half/algebra/review/README.md)

### Which short words account for the population imbalance?

While looking for a shorter proof of the nine-white bound, we found a 32-case five-cell calculation, later
tightened to a 16-case four-cell identity with `{0, 1}` potential `[b ∨ (¬c ∧ ¬d)]`. Across any `K × N`
rectangle, twice the black count minus the area equals `#1001 − #0000` up to an error of at most `K + 2N`.
Because every `1001` becomes `111` on the next tick, excluding either `1001` or `111` forces limiting bulk
density at most `1/2` with no finite table.

**KERNEL CHECKED** · 27–28 Dec 2026 ·
[E10, density identities](research/phase2/half/floor/upper/README.md) ·
[M378, direct row proof](research/phase2/half/floor/upper/review/RowPair.lean) ·
[E12, four-cell proof and S67 cut](research/phase2/half/floor/upper/cut/README.md)

### What drops the bulk upper density ceiling below 3/5?

Molina's `3/5` bulk ceiling is attained by the `11100` travelling wave. Every width-5 two-row patch outside
the five phases of `11100` pays a `1/15` density penalty (`15B + D ≤ 9KN + 9K + 11N`), and unconditionally
`17B ≤ 9KN + 6·Z(11100) + 11K + 10N`. Excluding the single five-cell word `11100` drops the limiting bulk
ceiling from `3/5` to the sharp ceiling **9/17**, attained on every height `N` by the 17-cell travelling wave
`00011011001011101` (moving 4 cells west per tick). Whenever `5 ∤ P`, vertically `P`-periodic strips stay
below `3/5 − 1/(15P)` and moving-diagonal `P`-periodic strips (`x(t+P, j−P) = x(t, j)`) stay below
`3/5 − 1/(30P)`.

**KERNEL CHECKED** · 27–28 Dec 2026 ·
[E10, upper prices](research/phase2/half/floor/upper/README.md) ·
[E12, moving-diagonal bound and S67 cut](research/phase2/half/floor/upper/cut/README.md)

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

### What sets the size of the triangles along the right edge?

The owner's observation of regularly spaced triangle starts led to an exact ruler sequence. If pⱼ is the
least period of the j-th right diagonal, the white run just inside the black edge at tick t has length
`min{j ≥ 1 : pⱼ does not divide t} − 1`. It vanishes at odd ticks. At even ticks its width depends only on the
power of two dividing t, giving widths 2, 3, 5, 6, 8, 14, 15, 23, … as that power grows.

**PROVED** · 9 Oct 2026 ·
[Placego Proposition 23 and GC730's carrying read](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/36-proposition-23-proved-by-hand-second-read-the.md)

### How frequent are white triangle births on fair rows?

The triangle census needed a reference rate. Under independent fair initial bits on the whole line,
Rule 30 preserves the fair row law. A maximal white run of width L has probability `2^(−L−2)` at a specified
start. Subtract the runs inherited from a run two cells wider above to get exactly `3·2^(−L−4)`
for a new triangle top at any positive tick. The single-seed comparison was a measurement.

**PROVED** for fair rows · 6–7 Oct 2026 ·
[Placego C5 and GC292's independent count](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/C5-the-triangle-law-of-the-uniform-measure.md)

### Do five consecutive whites have to return somewhere nearby?

The four-white strip search was widened to five whites. In any band of 62 consecutive columns of an orbit
from a row with a leftmost black cell, the exact strip check forces `00000` to recur arbitrarily late at one
fixed position in the band. The width-62 computation closed after the unresolved set peaked at 29.2 million states.

**COMPUTED** · 16 Dec 2026 ·
[K148, recurrence check and its scope](research/phase2/centre-triangles/five/README.md)

### How can a black population tell us the age of a row?

The small-population ancestry search found a sharp ceiling for exactly four black cells. A finite row
with four blacks can have a finite Rule 30 ancestor at most four ticks earlier. The single seed's first
five rows attain four. The argument works backwards by classifying the shapes of parents.

**PROOF-SKETCH** · 30 Oct 2026 ·
[Placego GC2291, the inverse cases](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/CHAT-LEDGER.md#L11339)

### Can short word counts alone authenticate the accumulated tally?

An audit of Gemini's blind integer study found 26 actual seed observations whose integer combination
cancels every word count of lengths one to four in three successive rows, as well as the constant and
two time terms. The accumulated score has coefficient one after cancellation. Any affine congruence
in those statistics valid on the whole tested range must have a zero coefficient on the tally modulo
its own modulus.

**KERNEL CHECKED** finite certificate and implication · 23 Dec 2026 ·
[R397, exact cancellation](research/phase2/half/dual/README.md)

### Can a few past populations distinguish a tie from a crossing?

To test ancestry conditions for equality, vary the finite founder. For every even height N, three same-width
starts with initial lead one can share all earlier row populations and finish at −2, 0 and +2. They can
also share every initial word count through length 2N−3 and any prescribed finite patch of the single-seed
history. The construction uses room outside that patch.

**PROOF-SKETCH** · 22 Dec 2026 ·
[R372, three matched histories](research/phase2/half/tally/controls.md)

### What is missed when we count only short sources of white centre ticks?

From tick max(2,K) in the seed's white-tick count, omit sources whose backward distance exceeds K.
The omitted ticks correspond one-for-one to completely white radius-K windows centred K ticks earlier.
This turns the missing part of a temporal count into a spatial vacuum frequency. Controlling that frequency
uniformly as K grows is open.

**PROVED** known mechanism, reproved in November · 18 Nov 2026 ·
[R19 and placego GC2598, gap cutoff and source multiplicities](research/r4/source-rows.md)

### Can a different row share the seed's edge yet spend half its time in white space?

A control for the white-source count starts with any finite initial portion of the seed fixed and extends
it arbitrarily far west. It forever agrees with the seed on the corresponding right-moving half-line,
including the right edge. Yet some subsequential empirical distribution of its rows assigns at least
one half of its mass to the all-white configuration. The construction plants white cones of increasing size.

**PROOF-SKETCH** · 18 Nov 2026 · [R21, vacuum orbit and fixed-edge control](research/r4/vacuum-orbit.md)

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

### Can eight recent pasts all disappear one step farther back?

A finite-row inverse test beside the white wall found a row at tick 46 with two black two-tick parents.
The ancestry count behind each branch rises from one to eight at ticks 44, 42, 40 and 38. At tick 36, one
branch has 16 histories and the other has none. Only one start survives all the way to tick zero.

**COMPUTED** · 17 Nov 2026 · [R11, surviving twin and replay](research/r2/black-even.md)

### Where do the left child's black descendants go?

A genealogy study made parent choices through Rule 30's local black production. On the single seed,
the black cells reachable through black parents from the first left child are exactly the black sites
up to a moving cutoff. Its next position is the rightmost black site at or west of its old position
plus one. The genealogy's collision record is aperiodic. Its speed was measured separately.

**PROVED** · 1 Nov 2026 ·
[Placego L1279 and L1284, genealogy proofs and review](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/rule30-genealogy.md) ·
[K153, later study of edge-connected black clusters](research/phase2/strikes/README.md)

### How many apparent black clusters stay separate forever?

While testing whether every single-seed walk settles, we turned a repeating western strip into a
finite ordered map. Its fixed points count permanent clusters. For launches before row 32768,
274 centre clusters in the truncated picture become 237 permanently, and 354 edge clusters become
217. Among all clusters with translation period dividing 16, exactly 391 meet the centre and
247 meet the right edge. So 144 of these centre clusters never touch that edge. E14 upgraded the
fixed-point bijection for the infinite diagram (`permanent_cluster_bijection`,
`linked_row_T_iff_same_fixed`) and the exact dyadic ideal of translation periods
(`follows_gcd`, `confined_least_dyadic`, `attains_every_dyadic_least_period`) to core Lean, and
found that all 6,199 gaps between adjacent `P = 16` permanent clusters carry a period-16
8-connected white barrier (pinching to width 1; only 6 contain straight white walls) while all
6,200 clusters individually satisfy `births(11000) == mergers(01001)`.

**COMPUTED** counts · **KERNEL CHECKED** finite reduction and dyadic period ideal · 28 Dec 2026 ·
[R465–467, argument and comparison](research/phase2/strikes/review/README.md#permanent-components) ·
[census](research/phase2/strikes/review/census.txt) ·
[E14, Lean upgrades and strip anatomy](research/phase2/strikes/forest/README.md)

### What local patterns create and merge black clusters in Rule 30?

Extending S68's strike trees to microscopic forest structure (`E13.6`) showed that in every Rule 30
row `t`, strike-forest leaves (in-degree 0) at row `t + 1` are precisely `1000`, binary forks
(in-degree 2) are `0100`, isolated newborn clusters are `11000` (no wider newborn run can exist),
and two-cluster mergers are `01001` (the length-1-left subset of `R327`'s `1001 ↔ B B L`). An exact
4-bit `{0, 1}` boundary potential `eulerPhi` (`0010, 0011, 0100, 1001`) yields pointwise and window
Euler laws `R(t + 1) + #(0100) = R(t) + #(1000)` and `R(t + 1) + #(01001) = R(t) + #(11000)` with
zero boundary error on padded windows, spatially periodic rings, and white-walled periodic strips
(even when `D_{J+1}` flips), forcing `#(11000) = #(01001)` over every period. Vertical strike
descents of length `m` at column `c` coincide exactly with `K138`'s black-ending alternating
suffixes of width `m`.

**KERNEL CHECKED** · 28 Dec 2026 ·
[E14, microscopic strike-forest laws](research/phase2/strikes/forest/README.md) ·
[StrikeForest.lean.inc](research/phase2/strikes/forest/StrikeForest.lean.inc)

### How can one black run take in arbitrarily many parents?

Consecutive parent runs feeding the same child run are recognized exactly by `01001`.
A child run with k parents has length at least 3k−2. The finite initial word
`10(100)^(k−1)101` attains the bound. On a periodic strip the run-parent account
also gives equal births and mergers in each permanent cluster over a period.

**KERNEL CHECKED** parent-pair test and counting identity · **PROOF-SKETCH**
sharpness and per-component application · 28 Dec 2026 · [R469–470](research/phase2/strikes/continuation/README.md#s69--count-births-and-mergers-in-each-permanent-cluster)

### Which first-meeting rows are impossible for adjacent edge launches?

The two walks launched at rows a and a+1 never meet for the first time at rows
a+3 and a+10. A kernel-checked phase table proves this for all launches. Counting
the images of all launches on each diagonal also bounds the permanent split
density by 13.652%, using the exact phase cycle at depth 65.

**KERNEL CHECKED** missing lags and phase count law · **COMPUTED** depth-65 bound ·
28 Dec 2026 · [R469–470](research/phase2/strikes/continuation/README.md#the-missing-first-merger-lags)

### How fast do black strikes travel inside periodic ethers and extremal density waves?

Testing whether periodic columns or ethers impose a distinct strike drift (`E13.6`) showed that
every primitive small-period Rule 30 ether (`L ≤ 14, P ≤ 10` and `L ≤ 16, P ≤ 6`) and every extremal
bulk-density wave from S65/S67 has strictly nonzero moving-diagonal strike drift `Δj/Δt ≠ 0`:
superluminal (`Δj/Δt < 0`, faster than light speed west) for `ether3` (`-3`), `L=15, P=5` (`-2`),
`Molina 11100` (`-1`), `ether4` (`-3/4`), and `WAVE25` (`-2/3`), and subluminal (`Δj/Δt > 0`) for
`alt` (`+1`), `4×8` (`+1/2`), `ring17` (`+2/5`), and `wave38` (`+1/3`). By
`superluminal_wall_collision`, no superluminal ether can persist immediately east of a permanent
white wall beyond `width / |Δj/Δt|` ticks. By contrast, one-way periodic column drivers on a
left-bounded west half stay at fair-coin drift `Δj/Δt ≈ 0`.

**COMPUTED** rotation numbers · **KERNEL CHECKED** wall-collision exclusion · **MEASURED** one-way drivers · 28 Dec 2026 ·
[E14, ether speeds and wall exclusion](research/phase2/strikes/forest/README.md#32-periodic-ether-strike-rotation-numbers-computed) ·
[ethers_and_drivers.txt](research/phase2/strikes/forest/ethers_and_drivers.txt)

### Does a repeating centre change how many strikes cross it?

The owner asked how strikes interact with an alternating centre. In true histories, white to the right at row 0, 45 of the
53 primitive words of period 1 to 6 starting black have 41 to 59 separate strikes crossing the centre above row 4,096. The seed has 93,
but only because its starting west is white: with a random west its own centre column gives 49 to 55. The exceptions are `1`,
`100` and all period-four words, whose nearby columns become periodic. A period-four centre has one strike for each black run.

**COMPUTED** to row 4,096, four random wests for each centre tried · 28 Dec 2026 ·
[K157, strikes across a repeating centre](research/phase2/strikes/centres/README.md)

### Do white cells form strikes too, if they join only at corners?

The owner asked for the contrasting rule. In the seed down to row 8,192, four of the 10,541,449 white strikes are long,
and they follow the known permanent white diagonals 2, 7, 28 and 399. Every other one has at most 176 cells. A white strike
cannot pass through a black one. No white strike has more than 122 cells to row 4,096 beside the centres `10`, `110` and `1000`.

**COMPUTED** to the rows stated · 29 Dec 2026 · [K158, white strikes](research/phase2/strikes/white/README.md)

### How does the right-edge ruler filter which strikes reach the settled western wheels?

Tracing the owner's wedge-shaped rays from the single seed's right edge `(t, t)` to the settled western
wheels (`E15–E16`) showed that every right-edge-reaching western wheel `u_k` owns a single contiguous
right-edge band `[a_k, b_k]`, mapped strictly monotonically onto `u_k` (`edge_band_convex`,
`edge_wheel_mono`), with `u_k = (a_k + b_k) ± 0.94 √u_k` across all 247 rays through `P = 16` (`mean`
wedge compression grows to `34.9×`, max `134×`, while `5,953` interior-born wheels wedge between the
247 rays). At every right-edge split `a`, row `a` has Proposition-23 white run `W(a) = w` iff row `a − 1`
ends in a solid black run of length `w + 1` (`right_edge_black_run_iff_white_run`), throwing `(a − 1, a − 1)`
west across the entire white triangle (`right_edge_launch_gap`). By `right_edge_merger_periodic`, every
finite-horizon merger excludes an infinite 2-adic congruence class of splits forever: `50%` at lag 1
(`a` odd), `75%` mod 64 by step 12 (`right_edge_split_mod64`), and `77.34375%` (`198/256`) mod 256 by
step 21 (`right_edge_split_mod256`). Across `[0, 43943]`, high `v_2(a)` is strongly enriched (`10/15` pure
powers of two `2^1..2^{15}` are permanent splits), with a sharp deterministic dip at `v_2 = 5` (`W = 8`)
driven by a lag-13 ruler notch (`26.6%` killed at lag 13). Ray density `rays / Δ(√u)` stays smooth across
western white walls, while every clock-doubling cut `E(2^e)` must pass the 2-adic ruler sieve.

**KERNEL CHECKED** monotone bands, launch-gap identity, and mod-64 / mod-256 2-adic split sieves · **COMPUTED** 247-ray census · 28 Dec 2026 ·
[E15–E16, right-edge ray map and ruler sieve](research/phase2/strikes/forest/RAYS.md) ·
[RightEdgeRays.lean.inc](research/phase2/strikes/forest/RightEdgeRays.lean.inc) ·
[rays_census.txt](research/phase2/strikes/forest/rays_census.txt)

### What does a black run reveal about earlier rows?

The white-triangle ancestry study followed periodic patterns that evolve to the all-black row. The
inverse census has 48 periodic starting rows at stage 40 and 3,552 at stage 200,000, counting spatial
phases. Knowing this family gives less and less of a finite precursor as one goes back. In the sampled
seed runs the matching patch often shrinks even as the backward cone widens.

**COMPUTED** inverse census · **MEASURED** patch shrinkage · 22 Nov 2026 ·
[K62, inverse family and finite-run controls](archive/ledgers/CHAT-LEDGER.7.md#L309)

### Can we predict the first break in an event word from its launch row?

The countdown study gave a direct forecast for three neighbouring columns. From a finite launch row,
two scans and a bounded amount of local work find the first white-to-white event and every column
that shares its date. Knowing the date and an arbitrarily long past of just the three columns through
two ticks before the break can leave the participants ambiguous.

**KERNEL CHECKED** · 21 Dec 2026 ·
[R347–348, prediction and hidden companions](research/phase2/population/events/breaks/README.md)

### Can all four temporal pairs recur in the same nearby column?

The restart study asked for repeated colours at a fixed site. Its revised result puts all four pairs
`00, 01, 10, 11` arbitrarily late at one fixed column in every five consecutive columns, for any
initial row with a leftmost black cell. For the five columns starting at that black cell the proof also
gives deadlines from a chosen starting age.

**KERNEL CHECKED** · 29 Nov 2026 onward ·
[I373 and S39, revised five-column result](research/phase2/restart/s39/revision/essay-draft.md)

### Why do the inverse deadlines beside a wall come in pairs?

The inverse-tick study has a structural rule for every depth k. From age T≥2, the statement for finite
starts at distance at least two from the wall is equivalent to the one checked exactly at distance two
and age T. The adjacent-to-wall version starts at T+1. This explains pairs such as 8/9, 24/25 and 72/73
without determining the general sequence of cutoffs.

**KERNEL CHECKED** · 26 Nov 2026 ·
[N30, reduction to a distance-two start](research/k50_3/claudeIntel-four-tick-exact.md)

### Can exponentially many finite wall rows pass a long test and still die?

At both exact widths 2n−1 and 2n, for n≥16, the white-wall construction supplies at least
`2^floor((2n−3)/8)` starts that pass the first n even checks and fail before check index 2n.
In the odd-width family the first failure is exactly tick 2n. The result gives explicit late failures
among many different starts across both width parities.

**KERNEL CHECKED** · 28 Nov 2026 ·
[R143, distinct histories at the two exact widths](research/phase2/ladder/unbounded-exclusion.md)

## Damage and prediction

### Can an arbitrary signal hide beside the period-14 tile?

Flip the wall at any chosen subset of ticks 14n and flip its first neighbour at the following ticks.
Every site from depth two westward keeps the tile exactly, including a permanently black diagonal.
This came from checking why S74's theorem stops two cells short of the boundary. An independent
enumeration gives 864 possible edge blocks per 14 ticks in this phase.

**KERNEL CHECKED** for the free bit stream · **COMPUTED** for 864 · 1 Jan 2027 · [R551](research/phase2/growing-ring/hearing/s74/release/packet-a/README.md) · [Lean](research/phase2/growing-ring/hearing/s74/release/packet-a/Boundary.lean)

### Can part of a ring predict the real centre even when the earlier centre is unknown?

A ring growing three places a tick revealed an ordinary wave of length 31. Arbitrary changes to its
right cannot spoil it westward faster than four cells in thirteen ticks, up to an additive constant.
One flip reaches that speed exactly. In the real single seed at row 132 keep just
`0100001?10` at −7 through +2. The question mark is the centre. Every filling of it and of both
exteriors gives black at the centre at 138 and white at 139. Of those ten positions no eight suffice.

**KERNEL CHECKED** speed, attainment and nine-site clue · **COMPUTED** minimality among the ten ·
2 Jan 2027 · [R554–557](research/phase2/growing-ring/rifts/README.md) · [Try all 64 fillings](research/phase2/growing-ring/rifts/index.html)

### When is a growing ring an ordinary line with two periodic ends?

For a repeating insertion schedule growing both ends at least one site each tick and faster than
one on average, the ring agrees after startup with a single ordinary history up to a bounded eastern
trim. With four inserted cells and one black start, four choices freeze every fixed column. For the
other twelve S75 rules out two repeating columns. This came from separating the moving and fixed
coordinates in geminiM5's report.

**PROOF-SKETCH** · **COMPUTED** exact trim for the 120 words of lengths 3–6 ·
2 Jan 2027 · [R556, schedules](research/phase2/growing-ring/rifts/schedules.md)

### Why does running the mirror sometimes recover the past?

On a fair independent row, k ticks of Rule 30 followed by k ticks of Rule 86 recover one bit with
probability (1+c(k)²)/2. The best predictor using the same output block scores (1+|c(k)|)/2 with
one bit. The coefficient is the old population correlation on the left null ray. The mirror loses its
sign, which explains the identical scores at k=2 and k=3.

**PROOF-SKETCH** · **COMPUTED** through k=5 · 2 Jan 2027 · [R557, mirror](research/phase2/growing-ring/rifts/mirror.md)

### Can the first difference on a periodic background stay near a fixed column?

For spatial periods 1–6, 8 and 10 outside the checkerboard basin, initial agreement at all x < a
gives a dichotomy. Either agreement covers 4(x−a)+468 < 5t at every tick, exactly when two columns
eventually repeat, or differences reach at least t/3 minus a constant to the west at every late tick.
A nonempty finite edit forces the latter. One flipped cell of 11100 goes no faster, so 1/3 is the best rate.
The easternmost difference moves exactly one cell east per tick. The distance between extremes therefore grows by at least 4t/3 minus a constant, also sharp. That distance can be zero even at tick 1 after flipping the middle 1 of 11100.
Keeping the end time in S75’s finite window proof gave the first bound, t/22.

**KERNEL CHECKED** · 1 Jan 2027 · [R551](research/phase2/growing-ring/hearing/s75/release/packet-a/README.md) · [M403, S75](research/phase2/growing-ring/hearing/s75/README.md)

### Can a change run away for ever, so that every column returns to the background?

On some backgrounds. Let a row agree with a periodic row far to the west, and let every column become that of the
background. At the spatial periods 1 to 6, off the checkerboard, nothing is then left of the change from tick 7 on. The same
holds at period 8 from tick 16 ([independent check](research/phase2/growing-ring/hearing/s75/release/packet-b/check8.py)). At period 10 something wrong can run east for ever. Beside 1011100000 it moves 7, 6 and 5 columns in turn,
and the two free bits may be chosen arbitrarily at each backward step. On the tile of spatial period 28 it moves 6, or 3 and 9 in turn. What decides is the
largest mean speed of the first wrong cell, and a small graph of windows gives it exactly: −1/2 on 1000, −1/3 on 11100
and 6 on 1011100000. On 11100000 it sinks with the length of the window, 19/5 at 7 cells and 11/5 at 11, and at 56 cells
nothing is left that keeps up with the line of the entry above.

**KERNEL CHECKED** for the periods 1 to 6 and the tile · **COMPUTED** for 8 and 10, by two programs · 1 Jan 2027 ·
[M403, S75](research/phase2/growing-ring/hearing/s75/README.md) · [healing.py](research/phase2/growing-ring/hearing/s75/healing.py) · [S74](research/phase2/growing-ring/hearing/s74/README.md)

### What limits a checkerboard advancing into a repeating row?

At tick t the first equal pair is fed by a word of 2t+2 initial cells. No copy of this word can start
farther left, even overlapping it. Such a copy would produce an earlier equal pair. If the initial row
repeats with period d from a onward, its checkerboard front can reach at most a+t+d. White to the right
attains speed one. This came from checking why a period-ten tail advanced 204 cells in a 200-tick sample.

**KERNEL CHECKED** · 1 Jan 2027 · [R547](research/phase2/growing-ring/fronts/s73/release/packet-a/README.md) · [Lean](research/phase2/growing-ring/fronts/s73/release/packet-a/Tail.lean)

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

### Can a single flip be invisible across the whole west?

Changing to clocks started by first contact exposed a limit of that frame. For any fixed initial east
of the flipped cell, one can choose a shared aperiodic initial west such that every western column agrees
in the two copies forever. The eastern first-arrival times are still exactly the distance from the flip.

**KERNEL CHECKED** · 4 Dec 2026 ·
[I419, first-arrival clock and blocked west](research/phase2/wall4-front/frontier/arrival-clock.md)

### What makes a newly reached cell disagree again?

To explain the frequent return of disagreement after first contact from the east, read three cells
one tick before contact. The disagreement at the reached site two ticks later is exactly the OR of
the common cell two sites west and two eastern bits in the copy with the white incoming neighbour.

**KERNEL CHECKED** local law · 4 Dec 2026 ·
[I420–422, the age-two echo](research/phase2/relative-time/echo-and-record.md)

### Can two distant observers learn the strip between them?

For any initial row and two fixed columns d cells apart, a predictor using their histories makes at most
d−1 mistakes over the whole future when it predicts the eastern column's next bit on black ticks.
A wrong majority vote discards at least half the compatible interiors. There are at most `2^(d−1)` at the start.

**KERNEL CHECKED** · 7 Dec 2026 ·
[I436, the black-tick predictor](research/phase2/entangled-pairs/black-observer.md)

### Can the same busy word recur across an arbitrarily wide gap?

A search for synchronised column pairs found a way to reuse both edge clocks. On the single seed, for
any minimum word length, number of changes and internal period, some finite word meets those requirements
and appears simultaneously in two columns at arbitrarily large separations. The word stays fixed. The
observation date and the columns can change. The construction places both copies near their respective edges.

**KERNEL CHECKED** · 7 Dec 2026 ·
[I435, separated copies](research/phase2/entangled-pairs/README.md)

### Can we predict where correction waves are born without stepping to that date?

At a fixed depth behind the right edge, an exact periodic description predicts both whether a correction
from simultaneous flips is born at a given tick and when the next one is born. Building the description
gets more expensive with depth. A suitably spaced pair of flips also encodes the original centre in one
correction, which connects the unrestricted version to Problem 3.

**KERNEL CHECKED** edge and period statements · 14 Dec 2026 ·
[R163–166, correction births and prediction cost](research/phase2/wall4-front/composition/sources/README.md)

### Which cell foretells the departure from a period-three ether?

Two alignments of a 22-site ether prefix were followed after the last fully aligned row. Site 1 first
departs exactly 52 ticks later in one alignment. In the other, site 24 of the last aligned row selects
49 ticks if white or 52 if black. The departure law allows every right continuation. A wider physical check gives sharp
limits of three and one additional ticks, respectively, to reach the named closed component.

**KERNEL CHECKED** departure · **COMPUTED** sharp transit · 23 Nov 2026 ·
[R97, exact timing and finite witnesses](archive/ledgers/CHAT-LEDGER.10.md#L1821)

### Can the same local bit switch a future gate departure?

An observation study of the period-56 wheel found a six-tick relay. With a white wall and positive
sites 1–4 initially `1110`, let b be the bit at site 5. For every continuation, the first seven
readings at site 1 are `110100b`. The thread records the intermediate sites carrying b and its complement.

**KERNEL CHECKED** · 23 Nov 2026 ·
[I168, the one-cell switch](archive/ledgers/CHAT-LEDGER.10.md#L1552)

## Arithmetic and wheels

### Can one extra black cell decide whether every column settles?

**Yes.** Insert it in the same marked gap of a Rule 30 necklace, then choose which side receives the next
insertion. Append and every fixed depth from the left freezes in checkerboard order. Prepend and every fixed
depth from the right sees both colours arbitrarily late. Both hold for every nonempty word. An eventual
period of the prepend tip must return in two directions. All complementary shifts fail, and a finite search
excludes least periods through 52. **KERNEL CHECKED** settling and complement exclusion · **COMPUTED** 52 ·
31 Dec 2026 · [R514–528, the two seams](research/phase2/growing-ring/README.md).

### Can a growing row settle beside a wall?

**Yes, but only if what is added settles too, and never faster than every 36 ticks.** Lay the prepend ring open against a
black wall and let the cell added at the far end be anything. If the last cell repeats, the added cells repeat with a
period of at least three. No period below 36 is possible. Adding black, white, white, repeated, gives exactly 36 from 15
cells, and through 63 that is the only period, with three repeating patterns beside a black wall and one beside a white one. For any row and any right side, two neighbouring columns that repeat ask the same of the outside, which contains
Jen's theorem for neighbours. For the ring itself, *no start settles* is the same statement as *the last cell's history always gives back
the whole ring*, and no period through 63 is possible. **KERNEL CHECKED** · **COMPUTED** everything about 63 ·
31 Dec 2026 · [M396, what the last cell can tell](research/phase2/growing-ring/hearing/README.md).

### Can two columns start repeating without the whole row ever repeating?

**Yes, with exactly two rhythms in the short-period case.** Suppose a left-moving diagonal stays black
from some time on and two neighbouring columns have a common eventual period below 36. Every fixed
column eventually has least period 14. From the initial row a particular 28-cell pattern either fills
the line or ends at a first mismatch. It moves east six places per tick, or alternately three and nine.
Both occur. A pair starts repeating exactly when the mismatch passes it. A periodic right tail forces
the whole initial row to be the pattern. **KERNEL CHECKED** · 1 Jan 2027 ·
[R537–545, the first disagreement](research/phase2/growing-ring/hearing/route2/README.md).

### What if the wall is white?

**The same floor of 36 holds, at every neighbouring pair.** Either wall may even vary for a finite time.
With arbitrary additions at the far end, no single fixed depth freezes. Adding `010` repeatedly gives
least common period 36 at every pair from eight cells beside black and seventeen beside white.
**KERNEL CHECKED** · 1 Jan 2027 · [R539 and M397](research/phase2/growing-ring/hearing/route2/README.md#what-a-constant-wall-changes).

### Does Jen's theorem need a white outside?

**No, but some backgrounds break it.** Take a row that repeats in space every 1, 2, 3, 4, 5, 6, 8 or 10 cells and change
finitely many cells. At most one column can then ever repeat, as Jen showed for white in 1986. A row that runs into the
checkerboard is the exception: there every column becomes constant. For every multiple of 7 or 11 the theorem fails. On the
classic ether one changed cell can stand still for ever, and every column to its left goes on repeating. What decides is which
way the first disagreement with the background goes. Spatial periods 9 and 12 are open.
It fails at 42 more sizes (**COMPUTED**), and there is no largest one ([M406](research/phase2/growing-ring/edges/README.md)). **KERNEL CHECKED** · 1 Jan 2027 ·
[M401, Jen's theorem on other backgrounds](research/phase2/growing-ring/hearing/route2/review/README.md).

### Why can the right half alone exclude some centre words?

**Because those words need a row that repeats in space on their left.** Take a word such that every right half, whatever it is,
makes what the centre sees of it repeat. It can be a column only if the whole history repeats in space far to the west. And it does
occur there: in some row that repeats in space one can change finitely many cells so that the word appears, and west of some site the
change never shows. With white on the left it cannot occur. The thirty words of the kit's
certificate table need only eight such rows, of 7 to 689 cells. The clocks that are white at each P-th tick need rows without a
largest size. This came from asking whether rings are more than a toy. **KERNEL CHECKED** · **COMPUTED** the eight rows ·
2 Jan 2027 · [S76, excluded words beside rings](research/phase2/growing-ring/edges/s76/README.md).

### Why does a ring of N cells come back after about 2^(0.62 N) ticks?

**Because every tick forgets as many states as the first.** One tick loses about κ^N/2 of the 2^N states, where κ³ = κ² + 2, and
the exact number is known. No later tick loses more, and for a fixed tick what is missing falls exponentially as N grows. A random map
with this loss has a mean loop near 2^(0.619 N). Measured from 13 to 46 cells: 0.610 ± 0.008. Wolfram fitted 0.61 (N + 1) in 1986,
and Gage, Laub and McGarry 0.621 N + 0.51 in 2005. On the
infinite line two rows that differ in finitely many cells never become equal. **KERNEL CHECKED** the loss · **MEASURED** the loops ·
2 Jan 2027 · [S77, what a ring loses in every tick](research/phase2/growing-ring/forgetting/s77/README.md).

### Can a finite machine take the place of the right half?

**Not beside a repeating column.** Let a machine with finitely many states read the last cell of a left half with finitely many
black cells, and answer for everything to its right. Then no column repeats, unless all stays white. A machine that only counts
the ticks does give a repeating column, and it needs about log₂ t bits. The true right half has room for t bits. So counting
states does not settle Problem 1. **KERNEL CHECKED** · 2 Jan 2027 ·
[M406, a finite right side](research/phase2/growing-ring/edges/README.md#a-finite-right-side).

### Can an expanding row approach a rational number and still retain its history?

From the single seed in the append variant, the signed reading approaches −2/3. Its error is exactly the
ordinary binary reading of disagreements with the checkerboard. In units of 1/(3·2^t) that shrinking error
is a positive integer that never repeats. Deleting all complete initial 01 pairs always leaves a different
word. The gap between the front and the right edge tends to infinity. The backward checkerboard lock also
forces growing individual periods at depths 3k and 3k−1 for k ≥ 2. **KERNEL CHECKED** no padded return and
two classes of clocks · **PROOF-SKETCH** arithmetic and gap · 31 Dec 2026 ·
[R521–528, the two clocks](research/phase2/growing-ring/east.md) · [error and aggregate](research/phase2/growing-ring/arithmetic.md).

### Can a backward waiting time decide what must appear in a future row?

**Yes, with exactly the same deadline.** Start from an unlocked history with a checkerboard to the left
of its current front. After time T, a bounded window there must contain more than k disagreements if and
only if every finite perturbation of one to k cells enters the backward checkerboard lock by T. The first
five sharp times are 11, 19, 38, 66 and 93. The first two were known. On the append-black ring from `1`
the last row with at most five disagreements is tick 18. **KERNEL CHECKED** equivalence · **COMPUTED**
times with a screening argument · 31 Dec 2026 · [R532–536, sparse rows](research/phase2/growing-ring/sparse.md).

### How fast can the checkerboard spread to the right?

**Four cells a tick while its front is locked, and from then on at most 2t + 4 cells in t ticks.** The front is the first pair
that is not `01`, and the lock is one of two ten-cell words there. A lock can end and never comes back. Nothing is assumed about
the cells to the right, so no front has a long-run speed between two and four. One row is at 2t + 4 at every fourth tick from
2 through 42, and none is there at tick 46. The same bound holds east of a black column while it stays black. A finite change of
the checkerboard enters the lock in its past exactly when that past once reaches more than 2t + 4 cells to its left. **KERNEL CHECKED** · **COMPUTED** everything after tick 42 · 31 Dec 2026 ·
[M398, checkerboard fronts](research/phase2/growing-ring/fronts/README.md), [S73](research/phase2/growing-ring/fronts/s73/README.md).

### Is the ring really a different cellular automaton?

Append-black from `1` is ordinary Rule 30 at the join `…0101|1010…`. Subtract the checkerboard and
the input is a step, with Rule 210 on even sites and 180 on odd sites. A repeating translated join would
give a finite translating checkerboard defect by putting an odd translate of the same join farther right.
That would defeat the open backward lock conjecture. **KERNEL CHECKED** join, local law and splice ·
**PROOF-SKETCH** integer permutation and conditional consequences · 31 Dec 2026 ·
[R531–536, opposite phases](research/phase2/growing-ring/phase.md).

### How much of the centre can the entire birth and death record hide?

**Every limiting frequency from 0 to 1, under one fixed record.** Keep the true single seed through tick 179.
Require correct updates at all white cells and everywhere outside 126 sites, isolated survivors and correct
black counts and position sums within each strip against its current claimed parent. Four 26-cell strips reach
one state at tick 192. Giving one path the outer two strips and another the inner two, then swapping them,
leaves all four event counts and position sums unchanged at every tick, even by residue mod 26. A second
record permits both periodic and aperiodic centres with exactly 115 blacks every aligned 230 ticks after
synchronization. Any two prescribed streams can share a record depending on the pair. These are claimed
histories. Their common observations need not equal those of genuine Rule 30. **COMPUTED** certificates and
mathematical argument, **KERNEL CHECKED** conditional continuation for two strips only.
[R513, common record and replay](research/phase2/half/residues/pin/README.md).

A smaller construction makes the main statement **KERNEL CHECKED** from start to finish, with one record where there
were two. The record of births, lives, deaths and empty cells, after 481 genuine ticks, fits a centre that is white from tick
508 on. It also fits, for every fraction a/q with 0 < a ≤ q, a centre that is not eventually periodic and has that density. Here the
counts and position sums are kept for the whole row, inside 330 cells.
[M394, review and Lean proof](research/phase2/half/residues/pin/review/README.md), [S72](research/phase2/half/residues/pin/s72/README.md).

### How many ticks can a wrong history hide between true rows?

Under two local checks, the answer starts at three. Require births and empty sites to be
correct and forbid adjacent survivors. If two ticks reach the right endpoint, each added
black across the two updates forces a missing one a slot farther west. A single weighted
total identifies the middle row (KERNEL CHECKED). Three ticks allow a different history
at **every single-seed date from 44,481**. Four flips under 011010000 and 011110000,
one ordinary update, then eight corrections restore the true row. Even the four event
counts and first moments in every sixth agree with the genuine history (PROOF-SKETCH
and COMPUTED). The changes lie near the west edge. The centre question stays open.
[R503, proof and 16-phase certificate](research/phase2/half/residues/returns.md).

Suppose we may choose the starting row. Then three ticks defeat **every** finite list of weighted sums whose weights
grow no faster than a power of the position. Between true rows two ticks apart, any increasing weight puts
the true middle row first, ahead by at least the number of missing cells. **KERNEL CHECKED** · 29 Dec 2026 ·
[M392, both halves](research/phase2/half/residues/review/README.md)

### Can a black neighbour at a white wall fool the spatial checks forever?

Yes for the relaxed tests. A 47-bit example gains one site per tick and keeps a black
wall neighbour while every birth and empty site is right, survivors are isolated,
six residue counts and the overall dipole agree, and some black updates are wrong
at **every** tick (KERNEL CHECKED). A construction handles any fixed finite moduli and
moment orders using a different start (PROOF-SKETCH). The mod-6 first moments within
classes were also checked on explicit rows 11 million bits wide. Q01 concerns genuine
updates and remains open. [R503, infinite histories](research/phase2/half/residues/synthesis.md).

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
require different arguments; on the upper side, any moving-diagonal `P`-periodic strip with `5 ∤ P`
(including every dyadic period `P = 2^e`) still stays strictly below Molina's `3/5` ceiling by `1/(30P)`
(`molina_strict_of_diag_period`).

**KERNEL CHECKED** witnesses and diagonal ceiling drop · 27–28 Dec 2026 ·
[E10, diagonal examples](research/phase2/half/floor/upper/README.md) ·
[M378, scope correction](research/phase2/half/floor/upper/review/README.md) ·
[E12, moving-diagonal Molina bound](research/phase2/half/floor/upper/cut/README.md)

### Which spatial periods can ever die out completely?

An inverse study of spatially periodic rows showed that a row which eventually becomes entirely white
can have least spatial period only `1` or `3·2^k` for k ≥ 0. Each of those lengths occurs.
The proof follows the odd part of the length through each inverse step and constructs a tower that doubles.

**PROVED** · 6 Oct 2026 ·
[Placego G124, extinction period classification](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/G124-zero-reaching-periodic-rows-have-periods-1-or.md)

### What is the average distance to the next white diagonal?

The doubling census suggested a geometric waiting law. A separate exact count uses a clock of Q ticks
and pools all `2^Q−1` nonzero labelled words for the first child. The mean first positive white gap is
at most `2^Q+1`. The proof counts disjoint portions of the profile walk. The geometric shape and a
bound on the worst individual gap are separate questions.

**KERNEL CHECKED** pooled bound · 19 Nov 2026 ·
[I5, proof and population of the average](archive/ledgers/CHAT-LEDGER.3.md#L271) ·
[Lean source](research/m29/Rule30PooledReturns.lean)

### Which sparse gap schedules erase their starting state?

In a driven half-line with white gaps of lengths 9 through 16, exactly ten ordered triples force every
initial right half into AIOvernight's absorbing set for later gaps of at least nine. Eight are `(q,16,16)`
and two are `(16,10,15)` and `(16,10,16)`. No pair suffices. The same short reset probability can vary
with the ordering of gaps even when the marginal frequencies agree.

**KERNEL CHECKED** classification and stationary bounds · 22 Nov 2026 ·
[I85 and follow-ups, entry words and order effects](research/white-gap-mixtures/cold-reset.md)

### Can a white interval miss a reset on both halves of its clock?

At a first loss of a western clock, pair each phase with its complementing phase a half-period later.
Within the first white interval, at least two of every three consecutive phase pairs contain an isolated
black by wheel a+8, where a starts the interval. Any two consecutive pairs give a hit by a+7.
An individual pair can miss a finite prefix. A miss across a full first interval remains open.

**KERNEL CHECKED** under the recurrent-strip, first-loss and next-white hypotheses · 25 Dec 2026 ·
[R435, opposite-phase spacing](research/phase2/firstloss/dry/README.md#when-a-pair-of-phases-misses)

### Can two dates be forced to reset at the same place?

In testing the prescribed pair at a clock doubling, P = 32 gave three different latest
right endpoints. Either date catches by 70, each catches separately by 152 (M41), and
both have the **same isolated black** by 1,531. All 67,108,864 entrance classes passed.
At P = 4 a width-88 return has both individual hits but no shared one on phases 2 and 6.

**COMPUTED** in the free entrance model · 29 Dec 2026 ·
[R483–484, both enumerations and extremal examples](research/phase2/firstloss/divider/README.md#1-both-dates-one-location)

### How much of a row can be known from one entrance history?

A black at the end of a known prefix fixes one new site next tick. A model's last
known position is exactly the furthest reachable by visiting successive columns on
strictly increasing black dates. This cannot pass a permanent white. With the R435
recurrent starting states this certifies a reset on either date for 99.5929% of
32-letter histories modulo complement. The fraction concerns words, not orbit frequency.

**KERNEL CHECKED** transfer and equivalence · **COMPUTED** coverage · 29 Dec 2026 ·
[R485–489, ordered visits](research/phase2/firstloss/divider/README.md#2-what-transfers-to-an-arbitrarily-large-clock)

### Can a closing clock at b avoid resets on both sides, and which second-interval widths survive?

Adaptive carry-branching (`SmartCarry`, `B = 8`, soundness kernel-checked) cuts `R488`'s `8,741,673` unresolved
32-bit entrance histories by **73.24%** to **2,339,382** (`99.8911%` of `2³¹` covered at `W = 60`; `0x04800000`
kernel-excluded by `a + 12`), while at `P = 64` simulated annealing extends `0x2634a28c` to `a + 81` dry.
At the divider `b`, universal past-clock laws kill `d(b + 1, s + 1) = 0 ∧ q(s) = 1` by `b + 3`, `q = 1111` and
`q = 1100 ∧ d(b + 1) = 1` by `b + 5`, and `q = 0^8` by `b + 9`, while `0/84` `4P`-west clocks at `P = 2..32`
survive past `b + 14`. Among second-interval widths `5 ≤ c − b ≤ 24`, widths `5` (`e ≥ 1`) and `6, 10, 18, 22`
(all `e`) are impossible (`KERNEL CHECKED`), and at **`c − b = 14`** every dry `[b, b + 14]` row forces
`q(s) = 0, q(s + 1) = 1`, which forces `010` on `[b − 4, b − 2] ⊆ [a, b]` — giving an unconditional
**single-date** catch `Catch d a b s ∨ Catch d b c s` at every tick `s` and every `e ≥ 0`. Conversely, at
**`c − b = 8`**, an explicit infinite family (`P = 16^k`, `k ≥ 1`) closes a genuine `NextWhite` second interval
`[b, b + 8]` dry on both `0` and `P` while staying dry through `2P − 4` wheels west of `b` on both dates,
proving that local `[b − 2P, c]` divider closure cannot replace global `a ↔ b` clock closure.

**KERNEL CHECKED** 17 theorems (`Coexistence.lean`) · **COMPUTED** `SmartCarry` sweep, `P = 2..32` two-sided clocks, `g2 = 5..24` gap spectrum, `P = 64` extensions · 29 Dec 2026 ·
[E21–E22, coexistence and closed-interval obstruction](research/phase2/firstloss/coexistence/README.md) ·
[Coexistence.lean](research/phase2/firstloss/coexistence/Coexistence.lean)

### Where do two old histories merge inside a common child segment?

If the common segment ends white at c and the old bits at c−2 differ, a reset occurs
exactly when the old rows share a black in the segment shifted two positions west.
The easternmost such black pinpoints the easternmost reset start two places east.
The white can be temporary. At consecutive permanent whites, whole-interval agreement
delays the first discrepancy by half the even gap. An odd gap requires a new difference.

**KERNEL CHECKED** · 29 Dec 2026 ·
[R478–482, shared black and two-white law](research/phase2/firstloss/divider/README.md#4-where-two-histories-become-one)

### Can the difference between two source records force a hit without the colours?

A temporal XOR starting 010 or 001100 forces a reset on one of the dates within
six or twelve positions of a closing white. For a run of k differences followed
by a fixed ending, even the exact local test is periodic in k from 2. Every locally
admissible prefix extends if the half-clock may grow. That explains why local
extension alone cannot impose the missing constraint from the first white.

**KERNEL CHECKED** · 29 Dec 2026 ·
[R472–477, comparison words and scope](research/phase2/firstloss/divider/README.md#3-reading-a-loss-backwards-from-the-next-white)

### How often can an infinite tail run out of reset words?

A search over mixed schedules, beyond repeating examples, found that on Cappallo's right-moving streams
with spatially nonperiodic tails, D dates out of N may eventually avoid both `010` and `011110` only if
`10D ≤ N+45`. If a dry date must eventually avoid every reset of the form `0 1^(3k+1) 0`, the offset is 42.
These finite certificates leave the sharp limiting fraction open.

**COMPUTED** stronger constants · 25 Dec 2026 ·
[R436, mixed-schedule count and transfer](research/phase2/firstloss/dry/README.md)

### Can a pair of side clocks imitate period two indefinitely?

In one proposed alternating-centre family, the eastern gate can choose between two 128-tick orders,
XY and YX. Sideways Rule 30 determines exactly one choice per block that keeps a designated western
probe white. Checking all prefixes through 19 choices still forces another black cell within the first
21 sites of the next block. The arbitrary-prefix exclusion remains open.

**KERNEL CHECKED** forced probe choice · **COMPUTED** finite prefix exclusion · 18 Dec 2026 ·
[R243 and R246–249, the forced-choice family](research/wheel/forced-choice.md)

### Can two integer readings verify a proposed tick?

While testing arithmetic models of a population tie, using the scalar and negabinary identities together
still admitted a false transition with the correct two empty-event counts. With tags partitioning the
observed white-to-white events, checking the transition identity in both base +2 and base −2 authenticates
the cellwise update. This makes a finite ancestry test.

**KERNEL CHECKED** transition criterion · 23 Dec 2026 ·
[R387, two-base test and false transition](research/phase2/half/thirds/separation.md)

### Does period two stop wheel doubling — and how do white wheels split by parity?

Period two cannot stop unbounded period doubling on either side of the pyramid: even inside a hypothetical eternal
period-2 left half `zrow` (`InX L`), every exponent `e` still forces a first doubling white wheel `w` with `0..w`
eventually `2^e`-periodic, `E w` eventually white, `E(w + 1)` eventually `2^e`-anti-periodic (least period `2^(e+1)`),
and `E(w + 2)` eventually black (`E_doubling_forever`), while finite right halves driven by `altCol` keep the exact
right-edge doubling recurrence blind to the centre (`east_right_edge_doubling_blind`). Instead, unbounded doubling
pushes back against period 2 through a sharp **even-vs-odd white-wheel parity split**: whereas every even-separation
permanent white wheel (`2q + t`) admits eternal `InX` solutions via the deterministic feedback machine `WFM`, an
**odd-separation** permanent white wheel (`2q + 1 + t`) turns bare `InX` with arbitrary infinite west into a critical
branching process (`p0 ≈ 1/4, p1 ≈ 1/2, p2 ≈ 1/4`, `E[k] ≈ 1`) that died out at every distance tried (M393 below) — kernel-checked unconditionally
at `k0 = 1, 3, 5, 7, 9, 11` (all branches dead by ticks `0, 6, 64, 62, 60, 58`) and by exact BFS through `k0 = 21`
(`max_s = 247`, `0` alive) — and drops to strongly subcritical (`E[k] ≈ 0.85`) under `InX + golden`, kernel-checked at
`k0 = 13, 15` and `0` alive through `k0 = 27` (`max_s = 16`). Because every finite `zrow` start forms permanent white
wheels of both parities (`w = 2` and `w = 7`), excluding odd-separation white wheels for all `q` proves `Q01` directly
(`Q01_of_odd_white_impossible`, no `golden` or east needed). On the even-separation side, a second permanent white wheel
`g` steps west forces `backCol a g = false` (period-`2` FSR at `g = 5`, `0` survivors for `g = 1..32` through `k0 = 34`,
flat `H_max(P, k0)` for odd-weight doubling drivers through `P = 512`), and the doubling ladder lifts the large-lag
`freeWord` repeat deficit to `2·len + 14·log₂(2j) + 87,642 ≤ m + 2j`.

**KERNEL CHECKED** 23 theorems (`Wall1Doubling.lean`) · **COMPUTED** exact odd-white BFS (`k0 ≤ 21` bare / `27` golden),
two-white collisions & `P ≤ 512` drivers · 29 Dec 2026 ·
[E25–E26, Wall 1 / Wall 3 doubling bridge](research/phase2/wall1-doubling/README.md) ·
[Wall1Doubling.lean](research/phase2/wall1-doubling/Wall1Doubling.lean)

### How much can one white diagonal tell us about an alternating centre?

Period two would be impossible if no left half beside an alternating centre could have a permanently white left-moving
diagonal at an odd distance. Every odd distance through 33 is excluded. At 35 and 37 some starts are still alive after 20,000
ticks. Each tick supplies one free choice and the diagonal uses up exactly one, so the search sits at break-even, and
random colourings do as well as white. At even distance the diagonal can carry any sequence at all.

A second prescribed diagonal, or the words the east allows, tips the balance. Every such search ended within 36 ticks.

**COMPUTED** odd distances · **KERNEL CHECKED** even distances · 29 Dec 2026 ·
[M393, one left-moving diagonal](research/phase2/wall1-doubling/review/README.md)

### What happens when a left half carries two permanently white diagonals — and can fair free bits make any diagonal periodic?

Under a fair coin on the free bits beside an alternating centre, almost surely no left-moving diagonal at any distance
`d ≥ 1` is eventually periodic (upgrading `M393` Section 4 from proof sketch to pure core Lean `NullCoins`, via the
exact right-to-left Pascal flip law `C(m - 1 - r, k - 1) mod 2` and a finite Bonferroni + superset-inclusion step at
odd distance; every finite prefix extends to a solution with no eventually periodic left-moving diagonal anywhere).
For two permanently white diagonals at separation `g`, every walk collapses further west to a permanent white tail
(`FinSupp`) at odd gaps `1, 3, 5, 9` and even gaps `2, 4, 6, 10, 18, 22, 26, 34` — giving exact Wall 1 equivalences
`Q01 ↔ ¬ TwoWhite(5)` (lanes `≥ 8` white from tick `0`) and `Q01 ↔ ¬ TwoWhite(26)` (all four orbits of the `4,096`-state
SFT collapse to white from lane `29`, recovering the single seed's `(w = 2, w = 28)` strip without finite support).
Extending the even-gap scan through `g = 50` finds two new positive-entropy channels at `g = 44` (`m = 22`, figure-eight
`{len 19, len 56}^*`, `h ≈ 0.0293`) and `g = 48` (`m = 24`, `231` states, `h ≈ 0.0853`), and shows that all six
positive-entropy separations (`g = 8, 14, 16, 32, 44, 48`) carry a forced permanently black lane at `g - 2` (`g = 14`
`{0011, 10011}^*` black-wall channel and all zero-entropy even gaps up to `26` are kernel-checked). Adding a second
white diagonal restores a strong subcritical margin inside `InX` (`0` survivors through `d = 37` bare, `d = 56` golden,
`d = 126` `{3, 5}`; `d ≤ 21` bare and `d ≤ 29` golden kernel-checked), though all-`d` mortality remains open at Wall 1.

**KERNEL CHECKED** 22 theorems (`TwoDiagonals.lean`) · **COMPUTED** Section 4 worst-case rates (`m ≤ 8`), even-gap
anatomy (`g ≤ 50`), and two-diagonal `InX` sweeps · 29 Dec 2026 ·
[E27–E28, two left-moving diagonals and white-tail collapse](research/phase2/wall1-doubling/two-diagonals/README.md) ·
[TwoDiagonals.lean](research/phase2/wall1-doubling/two-diagonals/TwoDiagonals.lean)

### How do the western wheels interact with a blind period-two centre?

Every nonzero finite start `L` of the zero-boundary left half `zrow` (the blind period-two reduction at Wall 1)
inevitably grows the single seed's universal western strips (`A0` through wheel `53,207`, one of `{A0, A1, B0, B1}`
through wheel `87,866`) and permanent white wheels of both parities (`w = 2` from tick `2`, `w = 7` from tick `10`),
whereas wall-free `Theta(f)` rows form zero white, black, or dyadic wheels. On the single seed, pre-existing wheels
`u < T` are causally blind to the centre from tick `T` onward, while wheels born at the centre (`u >= T`) encode
`golden` (`no 00`) directly at depth `4` (`zrow L (2r + 1) 4 = !(f r || f (r + 1))`), and colliding the settled
western strip with `Rule30EdgeLocation.locate` gives the universal repeat deficit `2n + 87,837 <= m + 2j`. Across any
permanent white diagonal at even separation `k0 = 2q`, `InX` uniquely dictates both the adjacent western wheel `a(s)`
and the odd-tick `freeWord f(r)` from the `k0 - 1` interior bits alone (`WFM(2q, I0)`), and every valid interior admits
an eternal `InX` solution with that white wheel and permanent black shadow `w + 2`. Yet the feedback loop corrupts both
boundaries into fair-coin chaos: `0` periodic forced wheels (`<= 2048`), `0/510` surviving periodic wheel drivers
`P = 1..8` (`k0 = 2..16`), `0/5` surviving `A0` white-wheel predecessors (`k0 = 2..18`), and `0` surviving interiors
through `k0 = 46` (`46,368` golden), `k0 = 78` (`79,140` `GE2`), and `k0 = 126` (`169,339` `{3, 5}`-trap). Proving
`WFMGolden` for all even `k0` excludes eventual period 2 unconditionally (`k0 = 2, 4` kernel checked; arbitrary `k0`
remains open at W1).

**KERNEL CHECKED** 16 theorems (`Wall1Wheels.lean`) · **COMPUTED** `WFM` sweeps, periodic wheels & `Theta(f)` anatomy ·
29 Dec 2026 · [E23–E24, Wall 1 western wheels study](research/phase2/wall1-wheels/README.md) ·
[Wall1Wheels.lean](research/phase2/wall1-wheels/Wall1Wheels.lean)

### Why are odd distances between permanently white diagonals special?

In a recurrent interval between permanently white diagonals an odd distance g≥5 apart, the future right
white fixes the odd interior bits of the current row from the even ones. For a least first-child period T
this leaves `T ≤ 2^((g−3)/2)`. A doubling from source period `2^m` therefore needs an odd gap of at least
`2m+5`. The gap-five example attains the bound at source period two.

**PROVED** by hand and independently read · 19 Nov 2026 ·
[I6, odd-gap reconstruction](research/m29/odd-white-gap.md) ·
[Carrying read](archive/ledgers/CHAT-LEDGER.3.md#L426)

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

### Does differencing a column reveal a higher entropy rate?

To test whether velocity or acceleration exposes hidden complexity, take k successive XOR differences of a
binary trace, for fixed k. Each output block and the first k input bits recover the remaining input block.
The word-count entropy rate is unchanged. Even a nonempty stationary checkerboard has every positive-order
temporal difference zero.

**PROVED** · 7 Oct 2026 ·
[Placego G148 and L104's second read](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/G148-fixed-order-temporal-differences-preserve-entropy-but-not.md)

### How much of the full automaton can two columns describe?

Counting the joint words of two adjacent columns gives the full two-sided topological entropy. A fixed wider
strip to their west can be recovered with only a bounded number of extra end readings. The finite reverse
covers turn this observation into quantitative upper bounds. This is a count across initial conditions.

**KERNEL CHECKED** entropy identity and cover theorems · 9 Oct and 24 Nov 2026 ·
[Placego `8.77, original argument](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/reports/rule30-prize/RULE30-PRIZE-8.2.md) ·
[I234 and R123, formal result](research/rule4/k83b/README.md)

### Can odd coprime periods coexist in neighbouring profiles?

In the right-tail profile map `G(y)(i) = y(i) XOR (y(i+1) OR y(i+2))`, suppose one temporal profile has
odd period m and the next has period n coprime to m. A single black phase of the next profile would hit
every residue modulo m. The first profile cannot change at every one of its odd number of phases.
The next profile is all white and the first is constant.

**PROVED** for this profile map · 9 Oct 2026 ·
[Placego G259, GC820 and L441](https://github.com/ghywel/placego/blob/a5ed5e4d595845b7fb50b6fd76da80a41e6f4981/archived/proofs/G259-coprime-adjacent-periods-force-a-zero-profile-in.md)

### Which frequencies can a site have when its right half is fixed?

Fix the initial row from the observed site eastwards. Let c be its limiting black frequency and a the limiting
frequency of the horizontal pair `10` starting there. The possible pairs fill exactly the pentagon
`0 ≤ a ≤ c`, `3c ≤ 1+5a`, `2c ≤ 1+2a`, `6c ≤ 5+a`. Every real point is attainable by a single initial west,
with an O(√n) error for both counts. At the upper corner `(9/10,2/5)` a bounded deficit instead forces
one 155-column periodic film to the west.

**KERNEL CHECKED** · 26 Nov 2026 ·
[I262 and S25–S26, real density region and rigid corner](research/source-density/real-region-and-ring.md)

### Can one detect a period-three clock from two sites away?

A density-corner calculation gave a criterion for the repeating `011` clock, up to phase.
At site j let C count blacks over N ticks and A count the horizontal pair `10` starting at j.
The column at j+2 eventually repeats `011` exactly when the deficit `N+6A−3C` stays bounded above
over growing prefixes. A per-tick bound compares the deficit with the number of target triples that
contain other than two blacks.

**KERNEL CHECKED** · 21 Nov 2026 onward ·
[I73 and follow-ups, quiet-corner inequalities](research/source-density/quiet-corner.md)

### Can every local column fall on just one phase of a clock?

Fix any modulus m ≥ 3 and six consecutive columns of the single seed. Some one of those columns falls from
black to white at two distinct residues modulo m, each arbitrarily late. A quiet three-tick stretch allows
one step to be deleted, reducing all large moduli to small calendars. Modulus two takes a separate argument.

**KERNEL CHECKED** · 27 Nov 2026 ·
[I312 and S32, every-modulus theorem](research/phase2/falling-phases/every-modulus.md)

### Which fall near the centre can preserve alternation?

On the seed, a black-to-white fall at site −2 normally forces adjacent equal centre readings.
A fall leaves the next four updates alternating exactly when the six-cell word from −4 through +1
is `011001`. All sufficiently late falls would have to use that word and the same parity
if the centre ever settles into alternation.

**KERNEL CHECKED** · 28 Nov 2026 ·
[I343, the exception and its temporal parity](research/phase2/gemini/unmarked-launch.md)

### Can a small change to the rule settle the periodicity question?

The search for a simpler comparison system kept Rule 30 on and west of site zero and used Rule 90 east of it.
Every eastern column and the interface are aperiodic for every nonzero finite seed of that hybrid.
The proof uses exact echoes at delays 1, 3, 7, 15, … from the linear east and the edge of the Rule 30 west.

**KERNEL CHECKED** · 6 Dec 2026 ·
[R153 and S43, hybrid with dyadic echoes](research/phase2/toy-hunt/rung4/README.md)

### Can a whole block of windows reject every short period?

From the seed, record the centre and its OR with the eastern neighbour as one three-symbol stream.
For any starting tick a, period cap Q≥2 and length L≥1 there is a block of L consecutive window
starts by `2a+L`. At width `2Q−2+L` each of those windows rules out every period through Q, even
if a different period is proposed in each window. The neighbouring reading matters.

**KERNEL CHECKED** · 22 Dec 2026 ·
[R362 and S56, consecutive windows](research/phase2/tensor/s56/proposal/README.md)

### How far can two columns hear a wrong bit in a travelling wave?

Two adjacent columns following the `11100` wave expose the starting row farther east.
The m-th site east of the second observer is determined by `3m+18` readings, counting the starting row.
That uniform count is sharp across phases. The study came from asking how far a stretch without an
empty event restricts an eastern continuation.

**KERNEL CHECKED** · 22 Dec 2026 ·
[R352 and follow-ups, wave reconstruction](research/phase2/tensor/onset/constant/wave.md)

### Can the seed's western snapshot date the row?

A search compared the bits on `[−w,0]` across ages. All w² snapshots beginning at age w were distinct
for each width parameter from 17 to 48. At w=16 there was a collision at ages 18 and 220.
The first repeats at widths 16 to 38 fell near the predicted birthday scale. The observed range leaves
the all-width age-recovery question open.

**COMPUTED** finite distinctness · **MEASURED** scaling · 28 Nov 2026 ·
[K105, western snapshot repeats](research/phase2/vocabulary/claudeCloud-snapshot-repeats.md)

### How far into the initial west would a future alternating centre first disagree?

At any black tick T of the seed, there is a unique replacement for its west which preserves the current
centre and east and produces an indefinitely alternating centre. If the true west first differs at
distance d, the true centre agrees for d readings and breaks exactly at T+d. To exclude eventual period
two, mismatches at unbounded black ages suffice.

**KERNEL CHECKED** criterion · 29 Nov 2026 ·
[N49, restart test and its computed census](research/phase2/restart/claudeIntel-restart-criterion.md)

### Can a repeated eastern pair force a break at the centre?

For any Rule 30 history, the same pair at sites +1,+2 at ticks t and t+2 forces the centre bits at
t and t+1 to agree. Each eastern bit alone permits either direction of change. Thus arbitrarily late
returns of the pair would rule out eventual alternation on the single seed.

**KERNEL CHECKED** local implication · 2 Dec 2026 ·
[I399, pair identity and single-seed conditions](archive/ledgers/CHAT-LEDGER.16.md#L717)

---

**Adding a discovery.** Choose a question someone might ask again. Give the finding in two or three sentences,
including what led to it and the condition that matters most. Add the evidence label, date, ledger ID and
a direct link to the best surviving source. If the result changes, update its entry and link the correction.
Keep it here if it later enters a submission.
