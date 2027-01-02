# WALLS

*The hard places. A wall is one missing statement that many lines of work have run into, usually under different
names. Phase 1's parked pulls are filed here under the wall that stopped each, with what would reopen it. Written at
the owner's word on 26 November 2026 (K92). On 9 December 2026 the owner paused the work (K141) and every
phase-2 pull was parked here. The owner rescinded the pause on 24 December 2026 (M333). Whoever moves a wall, or
parks a pull at one, rewrites its section and names the post.*

**The test for every pull** (the owner, 26 November): *does this pull move us towards a solution or partial solution
for a prize problem?* A pull names its wall, the first statement past the wall that it aims at, and what a failure
would prove. Each wall's missing statement is believed true: a pull aims at it or at a step of it, never at a
counterexample (the owner, 28 November; [METHOD §3](METHOD.md#3-the-instinct-method)).

**Explore the walls in a browser.** Open [The white tail](viz/walls/index.html) in a local checkout.
The five linked pages run offline. Start with the Rule guide to try the eight parent combinations.
The other pages are [One orbit](viz/walls/one-orbit.html), [The doubling step](viz/walls/doubling.html),
[Hearing from below](viz/walls/hearing.html) and [Lower bounds on computation](viz/walls/computation.html).

| | Wall | The missing statement, in one line | What it stops |
|---|---|---|---|
| **W1** | The white tail | A finite row's own white cells must end a periodic centre, and an all-budget mortality proof beyond its support is missing. | Problem 1: period two, and every period by the same reduction |
| **W2** | One orbit | Known bulk recurrences on the single seed still leave the prize-column criteria open. | Problem 2 whole; Problem 1 through its weakest sufficient conditions |
| **W3** | The doubling step | A catch on each prescribed tick across two successive white intervals is missing at unbounded clock orders. | The every-k chain; the left-edge routes to Problem 1 |
| **W4** | Hearing from below | Positive lower mean westward speed and fair entropy above one remain open. A finite theorem now links them in both directions, with a logarithmic converse (I440–I442), doubled by the healing frontier (K136). | One named single flip reads Problem 1 exactly. A prize implication for the general fair-row speed and entropy remains open. |
| **W5** | Lower bounds on computation | A lower bound for lookup at the named centre of the unaltered singleton is missing. | Problem 3 |

The kit's names are in `code`; [KIT.md](KIT.md) §3 has the web of implications and §4 the barriers. Phase-1 pulls are
cited by their ledger names; their full entries are in [the archived NOW](archive/now/now-phase1-2026-11-26.md), and
the submissions S1 to S29 in [SUBMISSIONS.md](SUBMISSIONS.md).

## W1. The white tail

**In plain words.** Take a row with finitely many black cells to the left of the centre. For the centre to alternate
for ever, the left half must pass a check at every black tick (its nearest cell is black), and at every white tick it
fixes what the right half must show (the demand; a black demand is a *kick*). Each cell of the left half is first
felt at the centre at one tick, in order of depth. Until the last black cell has been felt, checks and demands behave
exactly like fair coins: of the 4ⁿ rows of width at most 2n, 2ⁿ − ones n pass every check through tick 2n
(`first_check_count`); over all fillings of the next digits the survivors follow a fair-coin chain (`mean_ladder`);
beside a prescribed wall of T ticks the right halves that serve it have fair mass exactly 2⁻ᵀ (S28); along the tree
of gate words each decoded cell is white half the time (K88, measured). After that the remaining checks are decided
by white cells, that is by the row's own past, and an all-width survival law is missing. The kit digest has it in one line: the
fair-coin laws are exact at the start and unproved after a finite row's support ends.

**[One white diagonal](research/phase2/wall1-doubling/review/README.md)** (E23–E26, M393, 29 December).
If the centre alternated for ever, a finite row would leave permanently white left-moving diagonals at even and at odd
distance from the centre ([E24](research/phase2/wall1-wheels/README.md), [E26](research/phase2/wall1-doubling/README.md)).
Excluding every odd distance would therefore rule out period two. Distances through 33 are excluded, but the count is
exactly break-even: at 35 and 37 words are alive after 20,000 ticks, and random colourings do as well as white. At even
distance any sequence occurs (kernel checked). Retire the single diagonal as a target. Reopen with an argument for every
distance that also uses the next diagonal or the words the east allows. There the count has a margin.

**[Sparse periodic tails at the white wall](research/phase2/sparsebulk/README.md)** (R418–423, 24 December).
A G trace over the proposed sparse 8-, 15-, 16- or 20-site rings requires disturbance to penetrate linearly
far into the ring. With at most 40 arbitrary initial cells and a repeated block of density below 1/7 with
at most seven ones, even a moving join fails by tick 109, sharply. Separately, under alternation from T the
western word count from T+70 is at most 782·1.097^⌈n/2⌉. Computed certificates, hand implications awaiting review.

**[A test with the centre covered](research/phase2/wall4-front/bridges/period-links.md) (R187, 14 December).**
On the single seed, period two is equivalent to passing every sufficiently late 19-tick window
at sites −2 and +2. Both phases are tested. A failure forces a repeated centre colour in the
20 ticks from that start (kernel checked). A separate western test excludes `0110`, `1001` and
`1111` down −8 during a long alternation. [Try the checks](viz/walls/clock-links.html#hidden).
What remains is to force failed windows arbitrarily late on this orbit.

**[Two sites on one row](research/phase2/wall4-front/bridges/choice-review.md) (R189, 15 December).**
On the black phase of an alternating tail, sites −2 and −4 must show `00`, `01` and `10`
arbitrarily late, while `11` is impossible (kernel checked). Excluding one required pair
eventually or forcing `11` arbitrarily late would rule out a candidate parity. Both
parities must be ruled out. A pin for one context is compatible with all four conditions.

**[Adding the two neighbouring columns](research/phase2/wall4-front/powers/README.md) (R192, 15 December).**
Read −1 and +1 downwards as binary fractions. The centre eventually alternates iff
the sum and difference both eventually have only zeros on the same parity of digit
positions. A four-tick test detects this on each candidate parity (proof sketch,
discrete carry criterion kernel checked). The unresolved step is to force failures
arbitrarily late on both parities for the actual seed.

**[What does parity forget?](viz/walls/parity.html) (R169, 14 December).** Prescribe the early odd readings.
The parity of passes over all later choices repeats on a clock fixed by the length of the early history.
Rows 43 and 29 match at every extension length and fail on their own white tails at ticks 10 and 8.
[Two clocks](research/phase2/wall4-front/bridges/README.md#returning-to-an-individual-white-continuation)
recover the actual next choice. The gap is control of successive choices along one row.

**[Merging histories](research/phase2/wall4-front/bridges/continuation.md) (R178, 14 December).**
Adding one more white can erase a difference between passing states. The first such merger in the
enumeration occurs at nine odd readings. Agreement of physical states is equivalent to agreement of the
whole remaining space-time region (proof sketch). A test of first failure alone may forget more.

**[M307 and R318, reassessment](research/phase2/tensor/absence/reassessment.md)** (20 December).
Retire unconditional marker absence as an active target. It would also have to rule out
the ten-tick repeat `1001101000` at +1, a case where Jen already gives Problem 1.
Even an aperiodic centre and an aperiodic +1 can coexist with a marker every 19 or 20
ticks if the distant west is free (proof sketch). The true seed has no such freedom.
Keep the bounds as tests. Reopen with a constraint from the white west at arbitrary
depth or a way to rule out a surviving family in one actual evolution.

**[R314–R317, fixed eastern windows](research/phase2/tensor/eastword/README.md)** (20 December).
Arbitrarily late empty [a,2a+184) windows would disprove centre normality
(Lean checked driver). The width-32 and width-34 computations with R313
instead require a complete marker in every sufficiently late **121 ticks**
and a lower limiting frequency of at least **1/98** if the centre alternates.
The graphs are checked outside Lean. The seed gives 208 hits in 12,583,168
ticks, closest pair 175 apart. Either cofinal fixed holes or a lower limiting
frequency below the threshold would suffice. Independent fresh bits
beyond the strip can sustain the bounds even with aperiodic output.

**[R313, a forced word next to alternation](research/phase2/tensor/jumps/finite.md)** (20 December).
Every [a,2a+184) contains a double at the centre or `1001101000100110` at +1.
Under alternation seven triples and nine four-letter words recur at +1 in every
sufficiently late [a,2a+111). Only 1100 among the other four-letter words can recur,
precisely with arbitrarily late gaps 2 or 4 in the white-centre samples. Reopen
with an obstruction to the marker in arbitrarily late windows or a proof of a
forbidden recurrent word at +1. The alternatives need not be exclusive.

**The missing statement.** Any one of these gives *no eventual period two*:
- `Q01`: no finite left half passes its own checks for ever. In the kit it is also "every natural reaches an even
  number under G", "no Theta f is finite", mortality and the repeat budget.
- a geometric bound on the survivors past the support, S n (2j) ≤ C · V n · θʲ (`noSeed_of_geometric_ladder_bound`);
- L(B) < ∞ for every B: no finite left half alternates for ever beside any right half (K84);
- a **weight floor**: a left half that starts at a kick and is served for H ticks has at least (H − d)/q black
  cells (`MassFloor`, with `not_eventually_period_two_of_floor`; `noSeed_GE2_of_massBoundFun` in the 13-column
  language; `MassDiverges` in the trap);
- the kit's split, `RD` with `Q01Gap`: every finite right half enters the trap or a lock, and inside the trap no
  finite left half survives (`CQ01_of_RD_of_Q01Gap`).

For every period at once the same wall is `UBE`: every finite left start driven by a periodic word with a black phase
fails a check. `UBE` gives Problem 1 (`problem1_of_UBE`). Period three has it as `Left001` and `Left011`, period four
as `Absorption` and `Lock`.

The geometric target for period two is smaller than an unbounded gap. Three consecutive whites with midpoint anywhere in −2, −1 or 0 arbitrarily late would suffice. Such a triangle either bisects zero or includes its two immediately western neighbours, both forbidden by alternation. The current time-bounded guarantee places its midpoint in −2 through +2. Under alternation the eastern two positions can still supply those occurrences. For all periods, white bases that extend arbitrarily far beyond zero on both sides suffice. [Triangle projections and remaining step, I390–I391](research/phase2/centre-triangles/README.md)

**Proved up to it.**
- With at most 18 black sites among the first 133 depths, the first failed even check comes by tick 132 (two exhaustive searches, sharp). A finite prefix deadline for every weight budget is equivalent to Q01. So is an unbounded deficit n−E in the number of distinct aged rows from starts below 4ⁿ passing k checks, at any prescribed image age. [I320](research/phase2/gemini/sparse.md)
- Families proved to die at every width (towards the believed truth). The stationary stripe cut at any odd depth n
  lives exactly through tick n (the kit's `trunc_survives`). The alternating-wall stripe cut at any even width W first
  fails at W + 2 or W + 4 by W mod 4 (I333, [proof](research/phase2/borrowed/Rule30AlternatingCuts.lean)). For every
  n ≥ 16, at least 2^⌊(2n−3)/8⌋ starts at each exact width 2n − 1 and 2n pass n checks and die before check 2n
  (R143, [proofs](research/phase2/ladder/unbounded-exclusion.md)).
- For ordinary cuts of the seven-spaced reference and Galindo's added-spike family, exact finite-strip certificates
  give sharp first pin failures by physical tick $W+25$ and $W+31$, respectively, where $W$ is the seed's actual
  support width and the pinned phase is odd. Every width residue in both families is covered (I338,
  [exact laws](research/phase2/borrowed/seven-spaced-cutoffs.md)).
- S37 covers every position of a single added spike beyond the seven-spaced cut. Its full G check fails by c+43, sharply. The least slope-seven intercept for fitted horizons is 23, or 22 at even horizons. Any continuation that passes through c+43 needs two black cells among its first 44 suffix sites, and one that passes through c+17 needs one among its first 18. General finite rows still need a uniform mass floor. [S37](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-440400) (R30-20261129-440400, kit pull request #469)
- S35 bounds the outermost 10m cells of every nonzero finite white-wall row by an explicit list of at most 23^m words from age 10m+10. Excluding all survivors in its restricted exact-width test along both width parities would give Q01. [S35](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-5ab212) (R30-20261129-5ab212, kit pull request #468)
- The S35 research revision catches up to the wall for any finite starting width. For each width parity there are sixteen named eight- or nine-bit inner suffixes. Grouping two stages bounds those outer bands by a factor of 151 per twenty cells at the original age. This factor is attained for the unrestricted two-stage operator. A mortality proof must still handle the unbounded number of bands. [Exact Q01 equivalence](research/phase2/revisions/s35/bounded-inner-suffix.md)
- `Q01` for every start of width at most 52 (`q01_width_le_52`). The latest lone death is at tick 96 at width 52
  and 116 at width 64 (exhaustive, K84's note). The coupled lifetime is exact to support 106, with replayed lower
  bounds to 224 (I246, K88).
- **S60** ([R30-20261224-c2b913](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261224-c2b913), in the kit as `478eab2`; `R424` closed, E9): western words allowed by an alternating centre biject with site-1 white-tick words of half the length, bounded by `242,000,000 · 1.0968^⌈n/2⌉`, moving the period-two exclusion thresholds to vocabulary doubling every 15 cells or one census pair in 30.
- From check 2 on, for two of any three consecutive n the first check after the support passes a share of rows
  between 1/40 and 39/40 (`first_check_balanced`), and its degree is n or n − 1 (`check_degree`). At one width in
  every seven consecutive widths, more than 1/16 of the first-check survivors fail the second check (Benboubakeur
  and others, portal R30-20261126-65dcb1). These two are all that is proved about checks past the support.
- Every start below 2⁵² dies within its size plus four steps of G, and that bound for every start would be Q01
  (h3artfield, portal R30-20261108-508c6c and a0fd36). One immortal row of width b would force **at least** 4,096 at every exact width w≥b+389 of the same parity (Benboubakeur et al., portal R30-20261126-e2e0e2). Consequently fewer than 4,096 finite-horizon survivors at arbitrarily large widths of each parity would give Q01. [Checked corollary](research/phase2/borrowed/SparseWidths.lean)
- Summed across widths, Q01 is equivalent to unbounded 2048B−S(B,k), where S counts starts below 2ᴮ passing k checks.
  It suffices to prove A(n,n)≤4095n at unbounded n. The 4,096 published ancestors at a single width already fill
  one 24-tick fibre, so repeating the same short inverse construction cannot improve this count. [I316](research/phase2/borrowed/arithmetic-transfer.md)
- In G the least weight is the one-in-seven row's (AIOvernight; PRIOR-ART P1). In the trap's gap language it has
  slope about 0.275 a tick to H = 180, while every periodic row there weighs 0.44 or more: the cheapest words are
  cheap through transients (M6, M21).
- Every word that the right half alone excludes does occur at the centre of a finite change of some row that repeats in space, and only
  in rows that repeat in space far to the west ([S76](research/phase2/growing-ring/edges/s76/README.md), Lean). So these exclusions rest on the white left side. Beside every other word some right half never settles (the kit's
  `Rule30RightHalfReach`). There a proof has to use that the right half is finite, or more of the white left side than Jen's theorem.
  Counting the states of the right half is not enough: a machine with about log₂ t bits can hold a column still. [Rings beside columns](research/phase2/growing-ring/edges/README.md)
- Every right half is in a closed set of 777 windows from white sample 35 (S18); 48 clean readings certify the trap
  (S15); no right half kicks once in four for ever (S18).
- [Swap choices](research/wheel/swap-choices.md) (R244–R245). From a white block boundary the kit’s
  98-tick swaps admit exactly 83 eastern samples at best (COMPUTED, checked LRAT). The paired 128-tick
  wheel choices all pass GE2FamilyWords. Two copies of p choices followed by r further matching choices
  and 78 ticks force western width at least 128r+79 (Lean). Unbounded initial overlaps are excluded.
- [Forced choices](research/wheel/forced-choice.md) (R246–R249). COMPUTED through 20 blocks, a black
  already occurs in offsets 0–20. Lean checks the first-choice erasure and a necessary consequence of
  a white tail from block n. Switching just k ≥ n with n+k ≥ 6 forces a black half-line to turn white
  at a step s to s+1 with 64(k−n)+39 ≤ s < 128k. The link to every k needs control of a growing
  number of inverse ticks. No argument yet forces a white in every candidate band for some switch.
- Beside 001 and 011 a right half white beyond site D enters its trap by tick 3D + 170 or 3D + 820, and slope three
  is sharp (S16, S21). For period two the finite-eastern census through support 24 has a sharp observation deadline of tick 5,539 for clean48 or one of the tested certified locks. The all-width deadline remains open. [K92.3](research/phase2/deadline/results.md)
  - Behind that deadline (N32, COMPUTED and MEASURED): the long waits are partial seven-locks. The gate reads the
    seven-lock's word `0101000` while about 11 cells agree with a lock phase, and the lock is never certified. Every
    clean seed is off that word for at most 202 samples before trap entry. The waits end at about 0.0053 per white
    sample at every support, so the records grow by about 130 samples per site by counting.
    [Partial locks](research/phase2/deadline/claudeIntel-partial-locks.md)
- Families that die or lock: the stripe prefixes, the locks of gates 2, 5 and 2,5, the ether families.
- On the single seed (K118, COMPUTED): at every onset to 4,194,004 the seed's own west half, run beside an alternating centre, fails its two checks within 28 ticks. Its lifetime has the exact fair law of random rows (1/4, 1/4, 3/16, 1/8, …) within one standard error at each value; that comparison was made after the run. [The gate](research/phase2/wall4-front/gate/README.md)

The two Benboubakeur entries on post-support survival have now had [source reads](research/phase2/ladder/sources.md). For the other portal results see the read depths in [PORTAL.md](PORTAL.md).

**Why it resists.**
- *Infinite rows do survive*: the ether, the four rings, every `Theta f`. So the finiteness must be used, and a
  periodic left half cannot stand in for it (`Rule30EtherWallWitness`).
- *The controls.* Rules 90 and 150 share every structural fact and have exact deadlines; an alternating 90/150 hybrid
  has immortal finite rows; the planted survivor differs from rule 30 in one top monomial of each check; rule 210
  keeps the clock beside an empty left half (M10 and the kit, §4). A proof must fail on each of them.
- *No ranking, no conserved quantity, no linear chart* (kit §4), also in the coupled frame and inside the gap clock.
  No two-coordinate nonnegative affine rank on the row, read from either end and strict on either cofinal class,
  works at any entry size: the double step inserts `11` at the wall (27 → 111, 13 → 55), and A³ ≥ A for a 2×2
  nonnegative integer A with A² ≠ 0 (K108; I317 for one coordinate). Three coordinates with entries 0 … 1 fail by
  computation (K109). [Proof and screens](research/phase2/borrowed/claudeCloud-affine-ranks.md)
- *The relaxed languages are too weak.* In the kit's language G (two conditions on the wall readings) a row with
  one black cell in seven passes at every length tried, and AIOvernight's portal entry states it as eternal (P1).
  Words cut from it reach H = 7A + 9 at arbitrarily late lengths, so the sharp floor fails (Galindo,
  `Rule30MassCounterexamples`); a floor common to all periodic centres has slope at most 1/14
  (`Rule30PeriodTwoNoFloor`). An 18-column strip reads that row's demand for all 53 readings listed.
- *It is of Collatz type.* The wall readings conjugate the left half's map to the shift, and the question is whether
  a closed invariant set of rows holds a natural number. No affine structure is there to help (`Rule30LinearCharts`).

**[R250–R257, recording the first difference](research/phase2/tensor/README.md).** In R243, any one
reading on the inverse diagonal of offset 78 serves as a probe once earlier choices are fixed.
Recording one bit per block still admits every answer. A lower bound on the table for all choices
can survive deletion of the all-white probe record. **Parked** until an argument controls a second
position of that specific path. R243 itself remains as above.

**What it would take.** One statement about a row *after* its support that holds for every row at once. The smallest
ones nobody has proved:
1. **The k-th check.** The first check is balanced and the second has a first bound. Nothing covers k checks with
   a product that tends to zero: that would be mortality with a deadline for all but a vanishing share of the rows
   that outlive their support.
2. **A weight floor against real right halves.** The one-in-seven row demands a kick every fourth reading, and no
   right half gives that for more than 31 readings (S18 proves never for ever). Anchored at a kick, the least weight
   a real right half serves for H ticks is 5, 7, 8, 10, 14, 18, 21, 22, 26, 29, 31 at H = 20, 30, …, 120, where G
   allows 4, 5, 7, 8, 10, 11, 12, 14, 15, 17, 18 (K92, a development probe:
   [table](research/phase2/data/claudeCloud-floor-probe.txt)). From H = 60 it climbs at about 0.28 a tick, the
   slope M6 measured in the gap language. The anchor matters: at a white tick that is not a kick, the ring of
   gate 2 weighs H/7. K92.1 gives exact physical minima at every even H through 182 and bounds of 97 to 103 at H=300. The conjecture H≤4A+12 holds on that finite range. An unbounded, even sublinear, minimum would already exclude an immortal finite west. [Bounds and counterexample to local charging](research/phase2/floor/results.md) In the kit's own languages the exact floors follow each language's first-moment slope (GE2 0.2486, exact to H = 312; the 3/5 clock to 408; the trap words to 612), and the weight sum over all words stays within e^1.2 of fair coins. A linear GE2 floor, and with it period two for the single seed, follows from that annealed bound for one z < 1 (N36). [Floors by language](research/phase2/floor/claudeIntel-language-floors.md)
3. **A deadline for finite right halves** that grows linearly with the support, as period three has. Through
   support 24 it is set by partial seven-locks, which end at a rate that does not depend on the support (N32). A
   proof would have to show that every finite right half breaks or completes such a lock within c·D samples: that a
   given thing is sent, W4's statement.

**Phase-1 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| K84 | the excess L(B) − B follows log₂ of the gate-word count, record 24 at B = 194 | a geometric bound on the coupled survivors, or a uniform constraint on decoded white sections |
| K50.1 / K81, I152 | `RD` inside the 777-window set: a finite seed keeps Y's schedule for 470 readings (N21); no right half turns the wheel fifteen times | a certified whole-cone refusal of a Y stay, or an argument that uses the finite far field |
| M9, K50.2, M7, R3 | the trap side: lone 5-gaps, Lowry's returns, the empty right half, the gaps as fair coins | a finite-support weight argument; a reason why white seed bits cannot be accepted for ever; zero entropy of u ∅ |
| M6 | the gap floor is not the density of a periodic eternal row: slope 0.275 against 0.44; the minimisers' deficits were 4 at H = 140 to 180 | deficits that stay bounded beyond H = 180, or a proof of a floor at any slope |
| M8 | a flipped free bit reaches 6.4 times its entry depth, as in random words | a smaller language on which reach could be bounded |
| R5 | period three: the gate inside the 14-column transient | an all-time argument through that transient, or a repeatable nonconstant 011 gate |
| I66 | Lowry's net and shell are aperiodic under alternation (S17), with no way yet to use it | a way to turn source priority into an exclusion |
| M10 | the control matrix, kept as the sieve for any proposed proof | a proposed route to test |

**Phase-2 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| E13.4 (R490–503, 29 Dec) | [White-wall moments](research/phase2/half/residues/synthesis.md). The checks reject both M10 immortal controls, yet a 47-bit start can keep a black neighbour forever under exact white updates, isolated survivors, sixths and total dipole (Lean). A construction covers arbitrary fixed moment orders (proof sketch). | a necessary ordering or ancestry condition distinguishing the constructed sequences from genuine G, beyond a larger fixed list of moments |
| R418–423 | [Sparse G joins](research/phase2/sparsebulk/README.md). Below 1/7 with bounded disturbance and bulk time period ≤10, only ancestors of the four-tick orbit with span 7·2^j ≥112 and entry after tick 65536 remain. | A mass estimate covering the long inverse branches, or control of a growing disturbance from G alone. |
| R243 (parked at the owner's word, E9) | [Paired 128-tick XY/YX wheel blocks](research/wheel/forced-choice.md) (R243–R249): 98-tick family excluded, 20-block census finds black in offsets 0–20, and switching one late choice forces a black half-line to turn white at some tick s with 64(k−n)+39 ≤ s < 128k (`ray_collapse`, Lean). Fixed inverse depth cannot close a linearly growing collapse window. | An argument forcing a white in every candidate collapse band for one switch, or linear-in-k inverse-layer control on XY/YX traces. |
| K92.3 (parked at the owner's word, N33) | every finite east through support 24 certifies by tick 5,539 (I286). The long waits are partial seven-locks that end at one support-independent rate, so T(D) is linear by counting and the white far field gives no argument (I288–I293, N32) | a bound, linear in the support, on how long a partial seven-lock lasts before it breaks or completes; records growing faster than linearly; or a finite right half with unboundedly many rhythm breaks outside the trap (RD's own question, on K50.1's line) |
| I295.1 (parked at the owner's word, M219) | two submissions. S30 (R30-20261127-9b429e, in the kit as `Rule30SevenNineReset`): any safe gap list that carries Galindo's F into E is excluded, with the ten-gap motif certified (I299, N34). S31 (R30-20261127-20bf8c, kit pull request #457): every cyclic 7/9 word with no 7,7,7 and no 7,9,7,9 is excluded at every length by one 13-cell certificate (N35). Words with 7,9,7,9 but no 7,7,7 settle on 17 cells by computation, with a certificate some sixteen times larger (K93, K94, N35); words with 7,7,7 settle on no strip up to 20 cells (K94) | a 17-cell certificate for "no 7,7,7" small enough for a portal entry, or any method that excludes a word containing 7,7,7 other than pure sevens (N35) |
| I295.2 (parked at the owner's word, M223) | S32 (R30-20261127-157e8c, kit pull request #458): for every modulus m ≥ 3, one of any six consecutive columns of the single seed falls at two residues, each for ever, by a strip with free exterior cells, a fixed deletion and 918 rank certificates (I312, K97). Computed: three residues in one of every 24 columns modulo 3 (K96). The strip cannot place the column: a realized 011 centre keeps columns −6, −3, 0 and 1 to one residue, the centre alone escapes at widths 3 to 9, and every neighbouring pair escapes to width 11 (K97). At modulus two a four-row loop defeats the method (`not_good_parity`) | a fact about the single seed beyond Jen that a strip can use; or a proof that the centre's triples 000, 001, 011, 111 cannot align for ever; or both residues inside the same dyadic shell at arbitrarily late ages (K97) |
| K92.2.A (parked at the owner's word, M228) | the deadline H(b) for b black cells on the bare white wall, sharp to b = 22 (H(22) = 162; I320, M227); a finite H(b) for every b is Q01 (I320). One more black cell has no uniform delay bound: the exact largest delay at failure tick d grows to 46 at d = 50, bounded by the width latest-death LD(d + 1) − d, so a bound by d is Q01's width form (K92.2). The deadline's own steps never exceed 16 through b = 22, a conjecture with no mechanism (M227) | a mechanism by which a latest row of weight b + 1 extends a row of weight b failing near H(b), or any proof that H(b + 1) − H(b) is bounded; or a reason tying the largest step, 16, to the edge clock (M227) |
| K92.1 (parked at the owner's word, N37) | the least kick-anchored west weight against real right halves is exact to H = 182 and between 97 and 103 at 300 (I276–I283). In the kit's languages the exact floors follow each language's first-moment slope: GE2 0.2486, exact to H = 312; the 3/5 clock to 408; the trap words to 612. Only G's ether row undercuts its own. The weight sum over all words stays within e^1.2 of fair coins, and that annealed bound for one z < 1 would give a linear GE2 floor and period two for the single seed (N36). It is the fair-coin law past the first checks, unproved | a proof of the annealed bound Z_H(z) ≤ C·ρ^H, ρ < 1, for one z < 1 in GE2 or a trap language; a weighted form of the kit's `mean_ladder`, the same statement; or a structured cheap family in GE2 (a slope below 0.2486 at longer H, or an eventually periodic GE2 row below it), which would refute the target |
| K92.5.A (parked at the owner's word, K110) | no two-coordinate affine rank certifies Q01, by proof at every entry size, in either reading and on either cofinal class: the double step inserts `11` at the wall (27 → 111, 13 → 55), and A³ ≥ A for a 2×2 nonnegative integer A with A² ≠ 0 (K108). Three coordinates with entries 0 … 1 fail by computation: all 117,440,512 interpretations die by 2⁶, with five- to seven-step witnesses (K109). [Note](research/phase2/borrowed/claudeCloud-affine-ranks.md) | a rank class able to fall when letters are inserted at the wall (signed entries with a proved nonnegativity invariant, or a rank read from both edges); a structural reason that the count of future strict steps is automatic; or a three-coordinate candidate with larger entries found by a solver |
| K92.5.B, the growing (150, 180) hybrid half (parked at the owner's word, N46; K92.5.B stays open on Rule 30) | erosion and a terminal map decide 26 of the 128 relatives, and none that grows (K101). The time hybrid (150, 180) has exact family deadlines (I325–I330), but its decoding has degrees and survivor counts comparable to Rule 30's at the tested widths (K102): its mortality is W1 in another form | a property of the hybrid's decoding that Rule 30's lacks |
| K92.2 (parked at the owner's word, M242) | S35 (R30-20261129-5ab212, kit pull request #468): for every m, one list of at most 23^m words covers the outermost 10m cells of every nonzero white-wall row from age 10m + 10, with the exact common-drive rank 23 of ten cells at ten ticks; `Q01` reduces to listed rows at unbounded widths of both parities (`q01_of_listed_exclusion`). Every listed candidate fails at widths 128 and 129, latest at ticks 84 and 82 (I359, N48). The latest failures sit where fair coins put them, L + 2·log₂ N, so the cover thins the candidates and adds no structure; the original suffix induction reached only seeds of width at most 22 or 23, already mortal (N48). The S35 revision now gives sixteen inner suffixes for either parity at every starting width. Earlier: unbounded early deaths at each width parity (R141–R143) | a uniform post-support exclusion for the sixteen inner suffixes paired with their outer bands on cofinal widths of both parities in the [S35 revision](research/phase2/revisions/s35/bounded-inner-suffix.md) |
| K92.5.B (parked at the owner's word, M242) | S37 (R30-20261129-440400, kit pull request #469): every single added cell beyond a seven-spaced cut fails the full wall check by c + 43, sharply on n = 551,499 + j·2^46 at offset 17; the least slope-seven intercepts across the family are 23, and 22 at even horizons; any tail passing c + 17 has a black cell among its first 18 suffix cells, and one passing c + 43 has two among its first 44 (I361–I362, K111). The pin deadline c + 61 is computed. The mass floor for general finite rows is open | a finite certificate scheme for two or more added cells beyond the cut; or a reason that the forced black cells grow with the horizon on every tail, a mass floor of some slope |
| K92.5 (parked at the owner's word, M242) | nine outside method families surveyed (K98–K100, I313–I317). Its children are parked: .A here (K110), .B here (M242), .C and .D at W2 (M232, N43). No independent next step for the parent (N47) | an outside method beyond the nine families whose hypothesis can be proved for the single seed, or a child reopening |
| N49, the restart criterion (parked at the owner's word, N50; its proof step folded into K92.4) | exact on the seed in core Lean (`RestartMismatch`, N49): at every black age one row is prescribed by the seed's own east, a first difference from the actual west at depth d is a first break d ticks later, and no eventual period two holds iff every black age mismatches, iff mismatches recur. To 2^24, 8,393,734 restarts have no exception, the deepest mismatch is 25, and decoupled pairs follow the same law. The missing step is that the centre repeats a colour arbitrarily late: one of 010, 011, 000, 101 at (−1, 0, +1). K120 splits the four by owner: 010 and 011 are the west's alone, 000 and 101 need the east (W4) | a singleton-specific fact that forces one of the four words at the centre triple at arbitrarily late ticks; K92.4's falls of both parities at −2 would give it at depth 2 to 4 |
| M262 (parked at the owner's word, K141) | the exponential is paid only on a late +1 gate. Proved: one-sided entry under an early gate (`early_gate_stripe`); every cyclic segment forces at least q−9N black cells east at its last black tick, and N+1 at maintenance padding (R152). The residual is a young left edge carrying a period-3 row, an interval [−1,k] in one phase of 001 | a proof that this interval does not recur on the young front; or Lowry's entry with both gaps linear |

## W2. One orbit

**In plain words.** With a fixed east and fair coins on the left, the centre after launch is an exact fair-coin
sequence by left permutivity. Almost surely it is aperiodic with density one half. With fair coins only on the
right, beside a fixed finite left half, even "no eventual period" is open: S28 gives the law of the right half and
reduces the question to pure periods (corrected, K118 addendum 2). For period two the pure-period question is whether
a positive share of right halves meets one finite left half's demand; the locks' kick words have such a share and
serve no finite left half (K120, [the east side](research/phase2/wall4-front/east/README.md)). The seed is one row. Some local patterns recur there.
The known recurrences leave open the specific events and growth rates that would decide its centre column.

**[What a neighbourhood cannot force](research/phase2/half/isolated/s64-additions/README.md)** (R448–449, M365–366, R452–453).
Even with the seed's east fixed, every finite band admits a nonzero centre bias with bounded
neighbouring leads. In a band of radius r the guaranteed spin bias is 1/(4(4r+1)8^r).
Across all fixed sites at once a single history can follow independent lead curves with uniformly
sublinear increments to within any divergent allowance. One such history has half density and
unbounded first returns to every level in every column. The initial west is free. It remains
open whether one column can have fixed nonzero limiting bias with every other column balanced.

**[Lag-two strip drift](research/phase2/nyquist/lag-two-strips/README.md)** (R431–R432).
Two white cuts of clocks p and q with q/p even have an odd signed difference on every late
2q-tick block, repeated at a fixed nonzero rate. At one parity the pair reads the white–black
pair and at the other it reads the predecessor wheel. The result measures the strip between
the cuts. The mean lag-two correlation at the centre remains open.

**[Several western cuts](research/phase2/nyquist/residue-cuts/README.md)** (R427–R430).
At k clocks P,2P,… on the seed, record where consecutive centre spins have a nonzero net ray correction.
Every complementary pair of words occurs exactly twice per late block of 2^k samples spaced 2P apart.
At spacing 4P, comparisons across k successive strips visit each word once. Eventual period P would
give every individual correction word once at spacing 2P. The last mismatch after settling duplicates
one word and deletes its complement. Counting strips alone loses the common centre change bit. What
would move this is a constraint on how the two dates in a complementary class choose their orientation.

**[Can one east meet the 0111 schedule?](research/phase2/tensor/schedule/README.md)** (R354–355).
An eventual singleton 0111 must stay in Condrey's component A by sample 31.
One hundred quiet lag-28 comparisons allow only white or the five-hit rhythm.
The western clock and the eastern calculation force at least four slips in
every stated deadline window. The unresolved step is to control how often
one finite east can leave these rhythms. Under alternation, [two returns to
the 18-site pivot](research/phase2/tensor/schedule/branch_returns.md) already fail on any genuine east.
The projected words alone still allow mixed orders through three blocks.
[Atlas questions 1 and 3](ATLAS-EXTENSION.md) and [S54 proposed](research/phase2/tensor/s54/proposal/README.md) (R356).
One slip forces fourteen consecutive failed window starts. Four slips between quiet stretches require
one 1001. The 101 alternative fails even with 84 whites on either side. Whether 1001 can occur
between two stretches of 128 whites while staying in A is open.

**[How many easts work?](research/phase2/tensor/onset/constant/README.md)** (R351–352).
Holding any initial western half fixed, all, one or no easts give an eventually
constant column. [S53 proposed](research/phase2/tensor/s53/proposal/README.md) (R353). Revealing the first
difference from a dying completion removes the last success. Its extinction tick
is exactly when the edited row first has a leftmost black. If the lost completion has spatial
period p, that edge lies from t sites west to 2pt sites east of the first difference (M322, Lean).
[R357](research/phase2/tensor/s53/release/README.md) gives a second bound using t alone. Given extinction by t, the
2t+1 original bits ending at the edit give the exact set of possible positions. Fixing a first edge
at site e and tick t ≥ 1 gives exactly 3·4^(t−1) initial western halves through e+t. The remaining
east is free. These counts give no exclusion of nonconstant eventual periods of the seed.

Separately, if even one triple of neighbours avoids empty events forever
from some date, the entire next row is the travelling 11100 wave. Only one east
can do that. Every spatially aperiodic start therefore has arbitrarily late
empty events in every triple. This still leaves the choice of column open.

**[The first centre interruption](research/phase2/population/events/choice/README.md)** (M320, R349–350).
Among first three-site breaks including C, exactly the ending 001 → 111 → 000 is inevitable
against every east. The other long endings can be postponed by an earlier empty at +1,
in one case also required at +2. The exact worst centre deadline over the checked seed
launches is 99. For almost every fair west the lower density of empties at C is at least
1/24 even when the east is chosen after seeing the west. The single seed still needs
a recurrence argument.

**[R338, shortest black prefixes](research/phase2/tensor/shortest/README.md)** (21 December).
The universal prefix problem is solved by the deadlines H(m) ≤ K+2m−2 for m ≥ 2, after an
eight-tick first test. One fixed east attains the best limiting mean wait h. Another explicit
row makes H(m)−2m diverge. A proof that h > 2 would give linear growth of the minimum.
The application to the seed still needs actual visits to the specified words.

**[Two readings on one orbit](research/phase2/representation/one-phase/README.md) (R217, M281, R218–R219).**
The ordinary digit at the centre's depth in S45's signed row cannot be periodic together with the
true centre. Under alternation even its white and black samples separately must be aperiodic.
Every late 20-tick block starting on white would contain 5–8 ordinary ones if the centre were black on
even ticks, 12–15 otherwise (Lean). Seven white samples recover the kick. Eleven suffice for an
observation that omits all odd eastern sites.
[Endpoint margin](research/phase2/representation/bias-return/README.md) (R225). For the single seed,
alternation loses at least one unit of the oriented budget 2N−5S per late doubling (Lean).
**R217 parked.** An arbitrarily late return of the ordinary prefix count S to
2N−C ≤ 5S ≤ 3N+C for any fixed C would suffice. So would 10|A| ≤ N+C for the difference
A of even and odd starts of temporal 11 at +1. Neither return is proved. The seed is
inside the stronger two-column enclosure through the finite test from N=16,384 to 2,097,152.
All finite words in the ordinary stream would still suffice for Problem 1.

**[Odd windows](research/phase2/representation/bridges/README.md) (R210–R214, 16 December).**
For p>0, N≥6p, one of the centre and east columns has odd black count in a window of length
N≤n<2N+10p divisible by 2p, starting from n to min(2n,n+6p) (Lean). The centre alone
with arbitrarily large lengths for each p is equivalent to Problem 1. Problem 2 needs sublinear
signed excess. **Parked** until a seed argument pins which column supplies the odd count or
bounds the signed cancellations. A proposed centre clock can hide a simultaneous exchange of
both neighbours at white ticks. Even alternation permits the local exchange 100 ↔ 001.

**[Tripling with 101 corrections](research/phase2/representation/signed.md) (R200, 16 December).**
In base −2 one tick is exactly three times the row plus one signed power for each horizontal 101.
A mark recurs somewhere in every nine consecutive sites (Lean). In every thirteen consecutive sites
at least one mark stream fails to become periodic ([K146, unconditional in Lean](research/phase2/representation/k146/README.md)).
[S45 proposed](research/phase2/representation/s45/README.md) in R208. Which stream carries the variation
remains open. Marks at the centre itself arbitrarily late would exclude alternation. [The moving readers](research/phase2/representation/observers.md)
give binary normality with fast digits for a cyclic selection of diagonals and nonnormality for the
logarithmic reader. Neither follows the centre.

**[Stoneham's lens](research/phase2/representation/README.md) (K143, 16 December).** Read from its right edge,
Rule 30 is already as regular as Stoneham's α₂,₃: a 2-adic odometer whose diagonals are exact clocks, with periods
2^E(j) computed to E(63) = 26. Stoneham's digits read each level of their clock for three complete cycles, and his
normality proof needs that. The centre reads a new level at every tick and never completes a cycle. With
multiplication by 3 in place of Rule 30 the centre becomes ⌊(3/2)ᵗ⌋ mod 2, Mahler's problem, where the sources read
do not prove even both parities infinitely often. So an argument from the odometer and the readout alone would also
settle that question. `Rule30CenterRuns` passes this ×3 control by using the radius-two forcing and the left edge's
rigid diagonals. Reopens with a readout of the centre that stays at one level for complete cycles. Problem 3's
believed truth predicts there is none (W5).

**One fixed pair of changes (R169, 14 December).** Take just the seed's first two changes. At right depths
3, 5, 7, … the first new corrections occur on elapsed ticks 2, 3, 4, … . These moving observations on the
one seed are [linearly independent](research/phase2/wall4-front/bridges/README.md#one-orbit-and-the-cost-of-a-fixed-dictionary).
They leave recurrence at a fixed physical site open.

**What the west can force at the centre (I427).** If the ordinary singleton centre keeps a fixed period on a sufficiently late window close to doubling, its eastern neighbour must break that period at a white centre tick. The required deficit from doubling for *joint* periodicity grows without bound. Rule 90 on the east would keep the period on just such windows, so that hybrid centre is never eventually periodic. Rule 86 on the east can keep the centre white forever. For the prize orbit, what is missing is a constraint on the ordinary east at the centre's white ticks. [Proof and controls](research/phase2/toy-hunt/rung4/README.md)

**Distant temporal partners (I435–I436).** Simultaneous changing words of arbitrary length occur at unbounded separations on the ordinary singleton. The centre also has arbitrarily many simultaneous partners for some word of each length. These observers can change with the length. An eventual periodic XOR relation at one *fixed* off-centre partner of the centre would force Problem 1 by Jen; the copying theorem does not establish it. At any gap d the two observers make at most d−1 wrong one-tick forecasts from black eastern cells. On the singleton, full interior recovery is certified for −16/0 by age 27 and −64/0 by age 336. The pair can call every later black-to-white centre transition one tick ahead. It scored 92.67% on all updates in two blind windows. White ticks are sometimes exact from past readings. The whole western past leaves the age-348 forecast ambiguous (I453). Adding site +2 completes all forecasts from age 339. The 28-reading causal check moves the held-out score to 93.71% by correcting 171 misses. [White forecasts and wider pairs](research/phase2/entangled-pairs/white-ticks.md) [Pairs](research/phase2/entangled-pairs/README.md)

**The missing statement.** Each of these is proved, in the kit, to give Problem 1:
- **marks** (`problem1_of_marks`, Lowry): for every B there is an age with more than B white cells immediately left
  of the centre, a black cell beyond them, and a black centre that many ticks later;
- **vocabulary** (`problem1_of_five_cell_growth`, Galindo): the words on sites 0, −1, …, −w over all ages outnumber
  A(39/32)ʷ for every A. Proved: w + ⌊w/39⌋ + 1;
- **census** (`one_in_seven`, S22): one disjoint pair per seven positions at unbounded widths. On the seed the
  largest census nears one half at the widths computed (N26);
- left richness (`problem1_of_rich_left`, Kurtuluş), restart matches of every length (`problem1_of_matches`, Lowry),
  and for period two a forcing prefix at arbitrarily late ages (S12).

For Problem 2 the missing statement is any frequency at all.

Lowry marks work at every column. A complete white gap of width $w$ between black cells forces a first mark of width $\lceil w/2\rceil$ somewhere. Consecutive marks from the same gap can reach zero. The singleton has such a crossing from −2 at age 1,629 to zero at 1,631. Arbitrarily late two-hop crossings would exclude alternation, and unbounded crossing depths would give Problem 1. Both recurrence questions remain open. [Exact condition and examples](research/phase2/marks/across-columns.md)

**[Western reference families](research/phase2/representation/centre-split/families.md) (R235–R240, kernel checked).**
Read the west from −1 outwards. Lowry’s white gap is a first difference from the all-white word.
One fixed reference has arbitrarily deep, arbitrarily late departures in any prescribed age residue class.
Even the departing words recur to every finite width with a common arrival colour. We cannot choose that
colour. Unbounded *visible* depths against one reference would give Problem 1. Earlier centre readings
and the common western prefix decide visibility among unrestricted rows. A failed test allows the other
digit with the same entire centre future. Under an eventual period, **one white arrival phase would have
to hide differences at every depth** between arbitrarily late actual seed rows. The pairs and prefixes
can vary with depth.

After K ≥ 7m+2 alternating western cells starting black, h more digits biject with the next h centre
readings after tick K for 1 ≤ h < 4m, for any centre and east. The least period of the whole code in K
equals the maximum odd right-edge period at width h+2. At h=7 it is 32. [Four western prefixes](research/phase2/representation/centre-split/GapBudget.md)
with departures at d,d+2,d+4 and a match of length d+5 (d ≥ 14) at arbitrarily late ages would exclude
alternation. The reference can change between batches. The first d=14 example finishes at age 6,046
(COMPUTED). Reopen on a seed argument forcing unbounded visibility, excluding a phase that hides all
depths, or forcing these four shapes beyond every cutoff.

**Precedents.** `Rule30ZeroBoundaryStripe` gives first-defect motion. Cappallo’s `Rule30StripeWall`,
`Rule30NineBlackWall` and `Rule30SevenBlackWall` supply the black-run readout. Nersissian and
collaborators after Söderman give the double-step clock in `Rule30ThirdDeparture` and
`Rule30DepartureClock`. The exact period uses Herbert’s `Rule30GateClocks` and AIOvernight’s
`Rule30RecordCharge`. Compare bair82’s `Rule30CoincidentForks`, Lowry’s `Rule30MaskedForkRate`,
Kurtuluş’s `Rule30DrivenRightCode` and `Rule30LateForks`, and the kit’s `Rule30Realization`.
The shorter recurrence proof uses Jen and a finite-window argument after Kopra.
[Scope and distinctions](research/phase2/representation/centre-split/proposal/README.md)

Two strengthened implications reach the named prize centre. S22's original census abundance would give positive temporal entropy at site zero, at least 0.00031206685 bits per tick. For Problem 2, if the centre has black density one half, the upper-corner deficit at site +1 must grow by at least 3/190 per tick in the limit inferior. Sublinear deficit at a specified eastern site in one of five residues mod 31 would suffice for density one half. The seed abundance and deficit hypotheses remain open. [S22](research/phase2/revisions/s22/revision.md) · [S9/S25](research/phase2/revisions/s9/upper-corner-stability.md)

Cappallo and Claude's column laws let S19/S27 exclude entire aperiodic rotation pulse orders on the prize column itself from every onset, including two gaps of at least ten whites in endpoint rotation order. They also force temporal word complexity exceeding $n+K$ eventually for every $K$ in two run classes. [Physical exclusions](research/phase2/revisions/s19/direct-column.md)

K92.4's single-seed scout through age 4,194,304 found a largest mark of width 22 and a longest finite first failure of 53. N39 extended the launch census to 2²⁵ ticks and found a marked birth of width 23 at tick 21,892,697. The timing phases fitted on the first half did not predict held-out wide marks. An edge mechanism would have to predict a new centre event in advance. [Record ages and timing test](research/phase2/marks/seed-results.md)

The edge clock decides half of a mark (M220, PROOF-SKETCH and COMPUTED). A gap of width l is marked or not by the
seed's left diagonal l, read from a short prefix of the cells east of the centre: 9 cells to width 28, 30 to width
399, and at most about half the width in general. It does not say when a gap opens. The settled wedge ends near
x = −t/4 and its boundary recedes: diagonal j settles near tick 1.3 j, and the centre reads it at tick j.
[What an edge predictor requires](research/phase2/marks/claudeM5-edge-predictor.md)

**Proved up to it.** A run of one colour that starts at age a is no longer than a, so both colours occur in every
window [a, 2a], and the j-th black tick comes by 20(8/5)ʲ: logarithmic counts and no more. Dyer carries both bounds
to every column of a row with a leftmost black cell (portal R30-20261126-19e94d and 88998c, abstract depth). No
period up to 4096 with a transient up to 8192, and T + P ≥ 16359 for any eventual period. The seed misses two corners
of the density pentagon by counts that grow at least logarithmically, and a bounded deficit at the corner (9/10, 2/5)
would make the left half one film of 155 columns (S25).

At three successive cuts of every even-clock period doubling J (from tick J·p), the settled western wheels add zero
drift (at most p + 1 per window) to every column's balance, reducing Problem 2 to the charge beyond cuts J(n) with
J(n)·p(n) = o(n) (**S59**, R30-20261224-d3b325, kit `89ae684`; K149 closed, E9). The same cuts leave at most
2M(p + 1) times the weight bound for any periodic weight of period M not divisible by 4, and lag-two cuts at clocks p
and 2lp differ by an odd integer per late 2p-tick window for odd d (**S61**, R30-20261225-13abcf, kit `509a423`; R427
and R431 closed, E9). The advancing western clock sharpens white-run margins to 14⌊log₂ a⌋ (**S57**, kit `311eb06b`)
and black-run / coupled-window margins to slopes 84 and 28 (**S58**, kit `0d5865d`).

At the named centre a new gap is launched by a solid black run ending at −2 beside an active pair. Among the first 2²² ticks there are 787,329 width-at-least-two launches. Even a fall count F(N) at −2 without a launch condition gives F(N) ≤ 4 black₀(N+2)+1 and F(N) ≤ 2 white₀(N+3). Its asymptotic rate and unbounded marked widths remain open. Independently, k+2 words of the anchored 2k+2-cell strip recur cofinally, with a finite deadline from every sufficiently late start. [Gap launches](research/phase2/gemini/launch.md) · [Late vocabulary](research/phase2/gemini/vocabulary.md)

I295.2 proves in core Lean that for every modulus m ≥ 3, each six-column singleton strip contains a fixed site
with two cofinal falling residues. Every dyadic shell from age 8 also has falls at two residues modulo three pooled over
−7 through 0. The centre milestone belongs to W1. It would exclude both period-three clocks by forcing falls
outside a single phase, even for an eventually nonperiodic trace made of nondecreasing triples.
[Every-modulus proof](research/phase2/falling-phases/every-modulus.md)

For every start with a leftmost black, a fixed column in every five reads all four temporal doublets arbitrarily
late. On singleton sites 0 through 4, from any age $T$ one column starts both repeats by $8T+953$.
The wider band 0 through 5 gives the sharper deadline $2T+30$.
If the prize column alternates, −3, −2 and +1 already have all four. At +1, cofinal `10` and `11` on one
common starting parity would break that clock. This named-site step remains open. [S39 and N49 read](research/phase2/restart/k92-4-doublets.md)

For every singleton cutoff $T\ge1$, some row in $[T,4T+15]$ contains three horizontal whites inside −3 through +3. Among midpoints −3 through +3 one fixed site's two-row triangle record defeats every period. One fixed observing interval straddling zero even gives unequal unweighted triangle counts in adjacent blocks of any requested duration arbitrarily late. These statements leave open which triangles force incompatible readings at zero. [I390–I391 and the exact centre-phase test](research/phase2/centre-triangles/README.md)

K114–K116 recovered only the five known strip exclusions among 71 primitive clocks through length eight. I393 parks widening these free-boundary strips. [Triangle decision](research/phase2/centre-triangles/README.md)

For onebluecloud's all-period route, unbounded eastern white-run surplus is equivalent to arbitrarily long whites at one fixed member of +1,+2, and to arbitrarily late centred windows of unbounded radius on which a single tick changes nothing. A sufficiently distant witness even supplies an all-white or checkerboard interval at one of two specified ages. I396 identified two exact one-row launches for the black-centre branch. The next two matching launches can both fail to extend the stripe. A seed-specific argument that brings either launch to zero at increasing widths, or forces the radius of a still window to grow, remains open. [I395–I396, proofs and failed lifts](research/phase2/eastern-white-runs/README.md)

I399 gives a weaker period-two target. A simultaneous return at +1,+2 after two ticks forces two equal consecutive centre bits. Such returns after every cutoff would exclude period two, and returns in all but one phase of each candidate period would prove Problem 1. I400 bounds a hypothetical period by its black count, for any arrangement of those ticks. I401 shows that at either parity the shortfall of an in-tail eastern white run from a complete large period after paying its distance must grow at least logarithmically. I394.A closed with S42’s bound on the period in terms of the number of black phases. I394 is parked after S41 and S42 (I405). Reopen on a seed-specific recurrence argument for two-tick returns at +1,+2 or a mechanism giving unbounded eastern surplus. [Theorems and finite observations](research/phase2/eastern-white-runs/follow-up/README.md)

I455's alternating suffixes (K138–K140; Lean, standard axioms). A black-ending alternating suffix of width m at a column holds exactly when that column is black for the next m+1 ticks (`SuffixRuns.suffix_iff_black_run`, from Norris's shield wall and the kit's `black_triangle_evol`). So suffixes of every width at the named centre are exactly centre black runs of every length, and either gives Problem 1 (`problem1_of_unbounded_suffixes`). Width is built by a stripe's black end outrunning its west end, which moves one cell a tick. The fastest builder is the kit's checkerboard lock (Cappallo's notes and Claude; Quint's sharp three-step converse). Read forwards (`LockForward.lock_forward`, also on finite stripes), each locked tick adds three cells of width for exactly three bits, the coin-toss price. To 2^24 the single cell builds its long centre runs as fair rows do, the longest by lock streaks, and its run census to 2^25 is a fair coin's. What remains is a seed-specific reason for lock streaks to keep reaching the centre. [Alternating suffixes](research/phase2/alternating-suffix/README.md)

Toy settings (K130). By Jen's pair argument alone a busy centre column is never periodic when the east is tame: mirror rules on three and five colours, Rule 30 behind a white wall at any distance or receding like log₂ t, and Rule 30 beside a linear echo of its own centre (hand proofs; checks COMPUTED). The single seed is the wall receding like t. With Rule 90 on the east the argument is short by a fixed number of ticks at every scale; with Rule 150 on the east it has nothing to hold, though the east is known exactly. 622 three-colour rules that hide Rule 90 are settled if a disordered band never returns to the centre (OBSERVED to 20,000 ticks in one rule, not proved). [Toy hunt](research/phase2/toy-hunt/README.md)

**Why it resists.** No invariant measure belongs to the seed; mixing and genericity speak of almost every point and
of no particular one. Both edges are known exactly (left diagonal j has period 2ʲ, right diagonal j about 2^(j/2)),
and the centre at tick t is t cells from each. Whatever is true of every row is too weak, because other rows have
periodic centres. Finite data never helps either: every computed fact about the seed leaves room for a longer
transient.

**[R250–R257, a common signal](research/phase2/tensor/diagonal.md).** Under a repeating centre,
arbitrarily long aligned western diagonals reverse at two dates, together with the eastern neighbour.
One nonperiodic stream has exact staggered copies at five sites. For alternation seven sites copy
one bit and nine reveal its change. For 0001 fourteen sites copy one bit. Lean checked. **Parked**
until a property of the actual orbit contradicts one of the necessary patterns. A count of copies
alone gives no such contradiction.

**[R258–R266, two changing phases](research/phase2/periods/README.md).** Cut a repeating centre at
two white phases where its neighbour changes a period later. The two arcs must fit the local
sparse bounds, even if the changes occur on different turns. Above $9+B(k-1)$ for k white ticks,
only one changing phase is possible. It must support simultaneous reversals to depth $2p$ at
every positive period lag. For alternation, depth six recurs at lag two or four. The 602 computed
exclusions through length 18 include five further two-run words. **Parked** until a restriction on
the actual seed rules out a required reversal or shows that the variable strip paths cannot
extend. An unconstrained right boundary still leaves all six primitive clocks at lengths 2–4.

**[R267–R268, S48 proposed](research/phase2/periods/proposal/README.md).** The two-arc condition
forces the least eventual period and one changing phase for all period lags at any site with
a leftmost initial black cell. The [diagonal bridge](research/phase2/periods/proposal/DiagonalBridge.lean)
is checked separately. [Packet a passed release review](research/phase2/periods/s48/release/README.md).

**[R271, S49 proposed](research/phase2/tensor/proposal/README.md).** For a freely driven left half,
one fixed Boolean report recovers the western triangle exactly when it flips on realizable
complementary white records. In full Rule 30, previous cells sometimes determine the incoming
diagonal. Even blanking those dates by the three-comparison test leaves every fixed self-dual
report aperiodic if the single-seed centre repeats. This does not show that the remaining
required reports ever cease. The application to S48 supplies a prescribed-lag reversal through
depth twice the period without making either proof depend on the other.

**[M297 and R273–R274](research/phase2/tensor/s49/release/README.md).** How much information survives
after discarding everything the recovered patch can already prove? An exact test searches
possible eastern starts. If the single-seed centre eventually repeats, every fixed positive-depth
report that recovers the western triangle on all full histories still gives an aperiodic
stream, even with arbitrary replacements on black and determined dates. Keep the dates in
place. Memory may grow as floor(log₂ t) plus any fixed constant. A separate
[kit proof](research/phase2/tensor/s49/release/revision/FourLog.lean) allows four times that logarithm plus
a constant. This forces arbitrarily late undecided readings under the hypothesis. It leaves
unrestricted memory and the centre period itself open.

**[R277–R278](research/phase2/tensor/growth/README.md).** The same conclusion holds when the
positive excess over four binary logarithms plus a constant has upper average below one
tick per date. Count the starts a long lookback can rescue. At most PK launches can stay
clean with the entire past since launch, for common period P and at most K possible startup
words per phase. Genesis might be exceptional. At full memory a compulsory report is equivalent
to an eastern edit at birth whose first centre effect comes on the next tick. This turns the
problem into a [parity test](research/phase2/tensor/growth/arrivals.md) on phases and normalized
records. It excludes short report clocks on finite seed windows. Reopen at a proof of
arbitrarily late contradictory cycles or [attainable eastern exchanges](research/phase2/tensor/growth/inner.md).
Neither follows from an upper bound on possible words.

**[R281–R283, parity network](research/phase2/tensor/network/README.md).** At fixed depth one graph
covers every period and cutoff. A fixed lossless observer can have a periodic filling exactly
when no path joins a record to its complement, including the forced complementary copies of
edges. A phase-dependent observer needs a direct opposite pair to defeat it. Under a centre
period and logarithmic memory that pair exists. With the entire past the missing step is to
force arbitrarily late first errors of specific types at common residues. On ticks 7–76 of
the seed, period five for the report needs depth seven with one justified omission or eight
with none. This is a finite threshold for the report only.

**[R309–R313, detecting an entrance from three nearby cells](research/phase2/tensor/jumps/README.md)**
(M306 read passes, R299 parked by R313). A p+2-row window, p+1 for odd p, can reject
every p-cycle with at most p signed comparisons. The last rejected start would be
one before the transition. No shift can return all those reports even letting them
arrive on separate turns. The original test allows at most 2p+2 false passes for
trials avoiding 111 except all white and rotations of 011. The ten western cells at
any return of the first eleven seed colours have just five possibilities. None of
these tests forces a return. Reopen with a proof of incompatible windows after
every cutoff, or separate phase returns plus a pure-birth obstruction.

**[R306–R308, can the Neural Engine find a required western black?](research/phase2/tensor/neural/README.md)**
Parked by R308. The 32-tick model scored 49.998% in the largest later block. The exact
row lookup beat the trained local model. At N = 12,582,912 every possible 19-bit western
demand occurs at least five times among distinct continuations with T+p ≤ N. At length 44
all are distinct. The seed killed every one in 23 further ticks. Larger cutoffs admit
new proposals. Reopen with a cheap input that ranks later failures reproducibly, or a
reason the group demanding all white empties at unbounded cutoffs.

**[R299–R305, can the seed enter a clock?](research/phase2/tensor/onset/README.md)**
Compare the western neighbour and the eastern double-black indicator at lag p.
The last unmatched change locates the first settled tick for all actual periods.
Even on a clock the two readings must keep changing together in every [a,2a+p)
in the tail. A separate [one-row test](research/phase2/tensor/onset/trial.md) is exact for proposals
eventually avoiding 111. A genuine first entrance can be hidden behind any fixed
observation by editing the distant initial west. For constants the precise initial
requirement is a checkerboard tail. Reopen with a way to force one black in the
unique initial west for an arbitrary repeating continuation of the seed prefix,
an aligned return to the [entrance](research/phase2/tensor/onset/tails.md), or eastern n-word growth
outstripping every constant multiple of (136/73)ⁿ. A count of possible rows
alone supplies none of these properties on the actual seed. As M306 points out,
the kit’s Rule30SevenCellChannel and Rule30DrivenSevenCell also give Problem 1
from **western** H(w) outgrowing every multiple of (63/53)ʷ or from eventual
doubling every four additional western cells.

**[R293–R298, what a predictor can survive](research/phase2/tensor/returning/README.md).**
A recurrent joint history predicts exactly when every fixed visit has only finitely
many partners whose first split changes the next centre. An exceptional visit can
defeat prediction even if it happens only once. Two actual seed visits per marker
exclude all histories through ten steps. At eleven only 15 candidates survive this
test, each producing eight whites across the centre. Depth twelve already breaks
the proposed extrapolation about survivors. A return after d ticks puts a split
within d steps of the end of the common history, with all readings by twice the
second launch date. A clock requires arbitrarily long nested lists of these
cancellations [inside explicit intervals](research/phase2/tensor/returning/calendar.md).
Reopen with a way to force a centre change against a recurrent continuation in
every recurrent extension of one marker, or an obstruction to those silent lists.

**[R287–R292, how to force the next return](research/phase2/tensor/forcing/README.md).**
Inside any infinite set of launch dates one ordered pair of records describes the
first disagreement of every pair on an infinite subsequence. For each earlier launch
all later partners first differ at one fixed depth. Those depths grow. A centre
clock would force cancellations and at least logarithmic mean hidden information.
Arbitrarily large families where all pairs split audibly would suffice. Bounded sizes
give a recurrent marker whose every recurrent extension forces the next centre.
[An infinite family with 001 contacts](research/phase2/tensor/forcing/renewal.md)
needs free initial west. The seed has 24 such starts in the sample. Prime succession
can coexist with a clock. Under least periods 2–4 a western difference starting 46 or
more sites away needs an eastern difference at least five cells closer. Reopen on a
seed mechanism breaking prediction at recurrent extensions, a bound on aggregate
cancellations, or a forced violation of the approach distances.

**[R284–R286, when a difference gets through](research/phase2/tensor/visible/README.md).**
With no hypothesis, any return of the same n-step centre and west past has a branch
anchored between the copies. One branch type persists at every scale. If only one of W
and C OR E changes, the next centre differs. A double change cancels. Skippable dates
force C OR E on that past, so a return entirely across skippable dates gives a visible
western change. Unbounded return depths, or arbitrarily long resolved intervals at any
fixed lookback, would prove Problem 1. A centre period p forces a compulsory pair with
one endpoint in every sufficiently late interval of p·ceil(24(63/53)^n) ticks at
lookback n. The seed shows 42 consecutive resolved dates at lookback 12 by tick
131071. The test also allows [mixtures with centre runs bounded by six](research/phase2/tensor/visible/resolved.md)
when the initial west is free.

**What it would take.** An unbounded recurrence at the sites and phases required by a centre criterion. Or a law
for *where* records fall, tied to the left edge's clocks, the one place where recurrence is proved. For marks, show
that arbitrarily wide launch bars ending at −2 recur with a black centre at the predicted arrival (I321, I324).
M220’s short edge prefix is one sufficient arrival test. An unbounded sequence of white arrivals detected one tick later also suffices. For period two alone, two falls at −2 an odd distance apart after every cutoff would suffice. Falls of both parities already occur at some column of every 27 adjacent ones (M233; proved in core Lean, M234), and no free-exterior strip excludes period two at widths to 24. [Modulus two](research/phase2/marks/claudeM5-modulus-two.md) By evolving exterior cells and checking recurrence, S38 proves one mixed site in 23 and two in 27, with each site fixed across all time cutoffs. The width-26 calendar surviving 16 eastern extensions is a limit of the graph test (I367). [S38](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261129-529665) Under eventual centre alternation each of the first eight western sites omits a falling parity, and either −17 or all of −16 through −9 fall arbitrarily late on both parities. Recurrence at the named site −2 remains open. [S36](research/phase2/s34/western-falls-proposal.md) [Physical extension and joined graphs](research/phase2/s34/s34-follow-up.md) Width-two-or-wider births already recur at one of 0 and +1. [Two-observer recurrence and the six-cell fall test](research/phase2/gemini/unmarked-launch.md) K92.4 follows this route. K92.4.A seeks a fixed-site fall
count for density, and I295.4 seeks the first superlinear vocabulary bound. [Active pulls](NOW.md#pulls-in-progress)

**Phase-1 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| I49 | forcing prefixes at four of 524,971 ages to 2²⁰ | a reason why any forcing prefix recurs |
| K83, seed side (N26) | the seed's largest census nears one half at the widths computed | abundance at every width, which is as strong as window normality |
| I72 | a bounded deficit at (1/3, 0) pins an eventual 011 two sites east; two fixed right halves defeat periods to 4,096 | an all-period argument for one fixed right half |
| K50.4, R4 | white triangles have one family tree but no bound; deep-source occupancy | a reason to bound patches in the bulk; a seed-specific bound |

**Phase-2 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| E13.4 (R504–513, 29 Dec) | [One event record, every centre density](research/phase2/half/residues/pin/README.md). A fixed seed and exact white updates, isolated survivors, strip counts and dipoles against each proposed parent allow any centre frequency under one shared record. Errors confined to 126 sites per step. Finite checks plus proof, conditional two-strip lift in Lean. | A genuine-orbit constraint ruling out the synchronized paths. Matching the actual seed's full observed record is open. |
| E13.4 (R490–503, 29 Dec) | [Two-tick rigidity, three-tick ambiguity](research/phase2/half/residues/returns.md). With exact white updates and isolated survivors, dipoles certify a two-tick return (Lean). At every seed date from 44,481 there is a three-tick false return preserving all event counts and dipoles mod 6 (computed prefix and local argument). With a chosen start, three ticks defeat every finite list of weights of polynomial growth ([M392](research/phase2/half/residues/review/README.md), Lean). | a seed-specific spatial constraint that survives the four-site test and reaches the centre |
| R446 (parked at the owner's word, E9) | **S64** (R30-20261227-c65c53, Lean Verified, kit PR #840): western cells sustain a centre bias 1/(4(4r+1)8^r) beside 2r balanced neighbours, or prescribe every column's sublinear lead curve. A fixed nonzero centre bias with *every* other column balanced ([bounds.md](research/phase2/half/isolated/bounds.md)) stays stuck between 8^(−r) constructions and loose free-strip LPs ([0.184, 0.708] at width 14; no adjacent pair of period ≤ 29). | Strip LPs or an invariant-measure rigidity argument driving the centre density interval to 1/2 as width grows, or a uniform r-independent infinite-band construction. |
| R428 (parked at the owner's word, E9) | Multi-cut strip words ([R430](research/phase2/nyquist/residue-cuts/README.md), [M351](research/phase2/nyquist/residue-cuts/read-M351.md)): Lean passes, no submission — `every_strip_word` is the two-cell form of Condrey's R30-20261206-0307c3 and `problem1_iff` restates width-1 aperiodicity. Counting strips alone loses the common centre-change orientation bit. | A seed-specific constraint on how the two dates in a complementary class choose their orientation. |
| R415 (parked at the owner's word, E9) | Completed first returns ([R415–R416](research/phase2/half/levels/ballot/README.md)): exact separation, height and one-colour-win criteria (`BallotReturns`, `SixTicks`), bands of 5, 10, 16 and 25 forcing returns ≥ 4, 6, 8 and 10, and a sharp 6-tick aperiodic balanced control agreeing with the seed on x ≥ −n showing finite history, fixed east, balance and everywhere-aperiodicity cannot force unbounded centre returns. | An all-white-west argument excluding an eventual one-colour B-win ban at the named centre (`wins_iff`), or an all-B band-width theorem. |
| R373 (parked at the owner's word, E9) | Pyramid ties and fourth moment Q ([difference](research/phase2/half/difference/README.md), [qwest](research/phase2/half/qwest/README.md), R373–R406, R441–R445): Windows snapshot at 2,973,040,128 rows (179 leader changes, zero ties from row 11), safe western history law H(K), conditional Q ≥ 0.27533, amplification n³Q(n) ≥ \|S_r(K)\|⁵/(5P), and controls showing Q = o(N) is strictly stronger than centre balance with fixed east. | An all-horizon bound on settled width H(K) and unsettled cumulative remainder, a deterministic bound Q = o(N) on the single seed, or a new structural anomaly in Population Watch. |
| R354 (parked at the owner's word, E9) | 0111 schedules ([schedule](research/phase2/tensor/schedule/README.md), R354–R362, M325–M329, E5, M372–M375): three Lean Verified submissions — **S54** (kit `3c32ef4`), **S55** (R30-20261227-4a75e7, kit PR #841, w−10 break length) and **S56** (R30-20261227-ff2960, kit PR #842, consecutive period-refusing windows). Bounding repeated departures along one finite east hits W1/W2 (0111 absorption/lock); `1001` between 128 whites in A is a single finite instance. | An all-support upper bound on repeated departures from Condrey's quiet rhythms along one finite east, or a general invariant excluding `1001` between arbitrary white flanks inside A. |
| M320, R349–350 (22 Dec) | [Every east](research/phase2/population/events/choice/README.md). The first-break comparison is closed and QW is equivalent to a finite deadline per width. | Show that finite white western tails cannot keep passing the tests indefinitely, or produce a finite west with an infinite completion. |
| R346–348 (21 Dec) | [The first interruption](research/phase2/population/events/breaks/README.md) is predictable from the launch row. Even identical three-column histories can give four different answers. | A seed constraint that forces the centre itself to be interrupted arbitrarily late. Under alternation the east alone can supply all breaks. |
| I295.5 (parked at the owner's word, M230) | on the seed to k = 20, c(t) ≠ c(t + 2^k) somewhere in [2^k, 2^(k+1)) at every k from 3 (none at k = 2), filling half of each interval; the forcing event (a black centre at both ages with different western neighbours) explains the quarter that chance gives (M229). The lag-2^k difference's fronts are the rows' edges, the kit's powers-of-two restart and right-diagonal periods stay off the centre, and a yes would exclude the singleton's eventual period two (W1) | a structure on the seed that reaches the centre at dyadic scales, such as a diagonal of period dividing 2^k through the centre at some age in [2^k, 2^(k+1)); or a proof that the singleton centre is not eventually alternating (M229) |
| K92.5.C (parked at the owner's word, M232) | the white-phase 0/2 choice of the ternary origin bond is site 1, so the question is the kit's bitmask strip certificate. Of the 1,377 primitive centre masks up to length 13, 40 are certified to strip width 18, none of length 2 to 7, and the kit's table is complete at width 9. Rule 30 orbits on rings are eternal right halves in every strip limit set, so 0, 01, 001, 011, 0001, 0011, 01011 and 0011101 have no bitmask certificate at any width (M231). The exact any-period strip test, which covers rank certificates, leaves 01, 001 and 011 uncertified to widths 24, 20 and 20 (M233) | a strip or window model that keeps the seed's finite right half (a rightmost black cell) and is sound for the seed, tested first on the eight ring-phantom masks (M231) |
| K92.5.D (parked at the owner's word, N43) | the van der Corput window bias E(H, N) is a sum over H-word frequencies, so a hot-spot bound with any constant would give half density (K98.6). On the singleton to 2^25 ticks, H·E(H) is 1.000 to 1.004 for H ≤ 1,024, the largest lag correlation over 4,096 lags is 3.9/√N, and the largest 14-word frequency is 1.08 times fair, each beside a fair-coin control (N42). No deterministic bound on any of them is known | a deterministic bound limsup E(H, N) ≤ 1 − δ at one H; a hot-spot bound with one constant over a sequence of word lengths; or a positive lower density of centre colour changes or falls (K92.4.A's fall rate at −2 gives the same two-colour conclusion) |
| K92.4.A (parked at the owner's word, N45) | falls at −2 are tied to the centre's runs (core Lean, `FallRuns`, N44): every maximal centre run holds at most two, and a centre black run of length ≥ 3 has one exactly two ticks before its end. So F(N) ≤ 2R(N), and F is at least the number of long black runs; I321's counts then give both colours. On the singleton to 2^24, F/R = ½ and every long black run falls at v − 2. The pull is how often the centre changes colour | a superlogarithmic count of centre black runs of length ≥ 3 (which gives it directly); or of centre runs together with a positive share of long black runs |
| K92.4 (parked at the owner's word, M250) | three posted entries. S36 (R30-20261129-366778, kit pull request #467): under eventual centre period two the first eight western sites keep single falling parities, and −17 or all of −16 to −9 fall on both. S39 (R30-20261129-9dff17, #470): five columns suffice for all four temporal pairs, sharp under column aperiodicity, and under alternation −3, −2 and +1 each read all four. S38 (R30-20261129-529665, #472): a column falling on both parities in every 23 and two in every 27; free-exterior strips with every mixed neighbour those theorems force still leave the 22-site calendar `0000001000000010000000`, so the strip method stops at these widths (M248). Earlier: the marked-birth scout (I321, I343). N49's missing step was folded here. Every remaining step is one fact about the seed, with no method written for it | a singleton-specific fact that forces, arbitrarily late, falls of both parities at one named site among −8 to −1 (S36), or `10` and `11` starting at +1 on one parity (S39's `no_period_two_of_east_split`), or one of 010, 011, 000, 101 at (−1, 0, +1) (N49): each excludes eventual period two. Or a sound window model beyond free-exterior strips that excludes the framed 22-site calendar (one in 22, two in 26); or arbitrarily wide launch bars ending at −2 that recur with a black centre at the predicted arrival (I321, I324) |
| I295.4 (parked at the owner's word, N47) | the quadratic rung needs the seed's first w² western snapshots pairwise distinct. To age 2^20 they are, for every w from 17 to 48, and the first repeat sits at the birthday scale, √2 per cell against Galindo's 39/32 (K104–K105). The settled left side separates the ages w to 2.5w at every width from 20 to 1,000 (K106), and R145 proves the settling deadline ⌊7j/5⌋+6 through wheel 87,866. Beyond about 5w nothing is settled: the age must be carried by the unsettled wedge, which is W2 itself. I363 records a quadratic bound for recurrent words observed arbitrarily deep in the west. The authors’ centred corollary assumes factoriality. [Molina and collaborators](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261128-c0e466) | a proof that w + 1 cells determine the age among the ages below w²; or a bound on collisions among the long lags; or a settled-band argument that reaches past 5w. R145's phase-and-position distinction inside the band stays a finite question, linear in range |
| I430 (parked at the owner's word, K141) | carried on two hosts (K134): singleton copies, fixed-partner qualifications and the fair-row forecast. No fixed partner of the centre is shown to carry a lasting relation strong enough for Jen's criterion | a partner column with a proved lasting relation to the centre at every scale |
| I430.B (parked at the owner's word, K141) | white calls certified from nine readings (I453); +2 completes every forecast from age 339; a finite lock reaches −96 (I454); the two-tick reset readout (I455); the sharp +2 window and three-observer bounds (R156); the indispensable last near sample and measured noise decay (R157). An explicit dated −128 lock is open | an explicit finite two-observer lock at −128, or a reason recovery reaches every depth |
| K138 (parked at the owner's word, K141) | the suffix question is exactly whether the centre has black runs of every length (`SuffixRuns`, Lean); the lock read forwards builds width at exactly the coin-toss price (`LockForward`); to 2^24 the single cell builds its long runs as fair rows do, and its run census to 2^25 is a fair coin's (K139–K140) | a seed-specific reason for lock streaks to keep reaching the centre, for example from the left edge's clocks |
| K131 (parked at the owner's word, K141) | S43 (R30-20261206-71f4c7) Lean Verified; in kit main at `4ba051d` (#601) with bair82's `Rule30DrivenEdgeRepetition` credited (M270); P124's transfer confirmed (R154). Rule 30 with Rule 90 east of the centre has a never-periodic centre | a west-edge statement that reaches the ordinary singleton's centre |

## W3. The doubling step

**In plain words.** The left side of every row with a leftmost black cell is dyadic. Diagonal j repeats with period
2ʲ, clocks double going in, and a clock that is lost is caught again by a reset. The prescribed-phase cancellation and inverse-depth checks reach finite orders: old source periods to 16 in Lean and 32 computed, wheels to 87,866, inverse depths to three in Lean and eight computed.

**The missing statement.** (DL⁻₁): *a tick that the doubled stretch after a first clock loss misses is caught in the
next stretch*, at every dyadic period. It gives (L∞), then (CAP), then Hughes's inverse ticks for every k: the chain
of S2, S4, S5, S6, S23 and S29. A counterexample needs a source period of at least 64.

**[When opposite phases miss together](research/phase2/firstloss/dry/README.md#when-a-pair-of-phases-misses)
(R435, 25 December).** Pair tick t with t + 2^e at a first loss at a. In every three consecutive pairs,
at least two show an isolated black on one of their halves by a+8, inside the first interval.
If both halves miss the full two intervals, the next pair hits by a+7 and the following one by a+8
(core Lean). This leaves the original tick open.

**[A shared reset and the history of a prescribed pair](research/phase2/firstloss/divider/README.md)
(E13.2, R471–489, 29 December).** For P = 32 every opposite pair has a common `010`
by a+1,531 in the first interval, and either date has a reset by a+70 (exhaustive).
M41 already had the individual result. At arbitrary order, a shared old black detects
a common reset exactly under the incoming-difference condition. New agreement across
the second interval forces a reset. Inherited agreement without one costs an even gap
at most 6P−4, or 2P−4 without another doubling (core Lean).
The forward scan joined to R435 certifies 99.5929% of 32-letter histories up to
complement. An actual pair may lie in the remaining set. The missing condition
couples that entrance to the closing clock, including a new difference inside
the second interval. Neither the prescribed pair for all P nor DL⁻₁ follows.

**[Which starting phases can scan eleven layers?](research/phase2/firstloss/dry/README.md#eleven-layers-within-45-phases)
(R436, 25 December).** On a recurrent black-edged strip, Cappallo's 2/7 bound transfers to dates
lacking arbitrarily deep short resets (core Lean). Two computations lower the bound to 1/10.
A separate calculation on chains of dry dates implies that one in every 45 consecutive starting
phases has capacity at least eleven on every sufficiently wide periodic odd band. Lean checks the
transfer to the greedy scanner. The two finite tests remain external. This gives no effective width
or worst-phase guarantee. The deep-tail bounds do not count hits within a specified pair of intervals.

**[After a miss](viz/walls/doubling.html#paired) (R169, 14 December).** Stay on the chosen tick. Count the
black runs of length 2 modulo 3 in the missed interval and add the correction bits at its two dividers.
An odd total gives a short reset immediately after the second divider. The even case needs control of
later or longer resets on the same tick. [Proof and hypotheses](research/phase2/wall4-front/bridges/README.md#the-doubling-step-on-the-chosen-tick).
For every k, the [joint scan](research/phase2/wall4-front/bridges/inverse.md) needs exactly one quarter of
Wall 4's length-(k+1) adjacent-pair count to emit the full next register (proof sketch).

**[Which ticks escape?](research/phase2/wall4-front/bridges/misses.md) (R178, 14 December).**
Between any two permanent whites on a recurrent black-edged strip, every three successive ticks
contain an isolated black on at least one tick (kernel checked). A [finite certificate](research/phase2/wall4-front/bridges/frequency.md)
gives at least three fifths caught over a full clock on the two intervals, and three quarters
in a different window straddling the loss. The adjacent-miss test needs more than 2,400 wheels
before the loss and a gap at most 513 after it. A prescribed tick can still evade these arguments.

**[Every k](research/phase2/wall4-front/bridges/edge.md) (R178).** For one history's edge decision
against every continuation, the diagonal scanner uses 5,873 states at depth 12, down from 51,886.
Its minimality and the sharp spatial reset-density thresholds 1/3 and 2/5 at depths two and three
are proof sketches. A guarantee for the worst recurrent phase remains open.

**Bearing on the prize.** The inverse ticks concern the seed’s past. The sufficient band criterion for Problem 1 is `∀ N, AperiodicBand N 0`. The depth-87,868 long-period results have shifted western column bounds and an onset condition. A route from the prescribed-tick reset law to the full centreward band still needs a proof. [Quantifiers and existing bands](research/phase2/gemini/clock.md)

**Proved up to it.** The chain's links, S2, S4, S5, S6, S23 and S29. The four left sides through wheel 87,866
(`Rule30FourLeftSides`). Every white-wall band of width w settles by age 152·2^⌊w/23⌋, and the worst-case reset
capacity is monotone in width (Benboubakeur, portal R30-20261126-7b1cac, abstract depth); linear settling and
unbounded capacity, which is (CAP), are open.

At a first loss of any dyadic order, every five successive ticks contain an isolated black within seven wheels of the starting white and inside the first white interval. The missing law needs a catch on each prescribed tick across the two stretches. [I321](research/phase2/gemini/clock.md)

Galindo’s sixteen-root row forest has one possible carrier per 32 late roots. The class 1 modulo 32 joins in the first period-32 band after 62,579 columns. Every centre tick from 130,370 has a unique root in class 17 modulo 32. The choice of a carrier at the next clock change remains open. [R154, M269 closed](research/phase2/row-forest/clock32.md)

**Why it resists.** Each certificate grows with the period, and the maintainers take only the statement for every
value (kit pull request #357). Five counting marks pass at every dyadic clock, and nothing settles from seven. The
measured tail of the last catch is about 1.36 κˣ with κ ≈ 0.8478 (K5): a fair-coin law again, with no uniform bound.

**[R258–R266, sparse periods](research/phase2/periods/sparse.md).** Lean checks period ceilings
9, 23, 47, 82, 223 and 592 at one through six white ticks. A complete cycle with three whites
allows 47, while the interval bound used in the induction remains 48. The strip computation
gives 80 at four whites and leaves two words there. **Parked** until a constraint on the actual
clock carries through successive turns or controls how many white ticks the longer clocks need.

**What it would take.** An induction: a statement at one clock that implies itself at the doubled clock. Or a
counterexample at period 64 or more. S29 adds a lever: ages for every k force a recurrent black-edged row to have at
most one full-line parent.

**Phase-1 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| M29, the wall (DL⁻₁), K5, K3, counting marks, the census under the relaxed lemma | (DL⁻₁) beyond source period 32; the resolution law's tail; reset-free doublings only at period 5 | a proof idea, or a counterexample at period 64 or more |
| K50.3 | ages 8/9, 24/25, 31/32, 72/73, then 81, 108, 131, 132 computed; depth two decides every k (S29) | an argument for every k, or a counterexample to uniform ages |
| R6 | c(2ᵏ) against c(2ᵏ⁺¹) tabulated to k = 27, no rule | a cancellation that survives doubling |

Noticed in that round and not pursued (K25 §5, ledger archive 4): time order matters (I25); period 5's four poor
rows (K21); two late single sources at P = 21 and 23 (K29).

**Phase-2 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| R434 (parked at the owner's word, E9) | [Reset dates at both edges](research/phase2/firstloss/dry/README.md) (R434–R436): **S63** (R30-20261225-21a314, Lean and Human Verified, kit `6d8aeda`) transfers Cappallo's 5/7 deep-reset lower density to recurrent black-edged left strips; R435 adds 2-of-3 paired hits by a+8; external computations give 10D ≤ N+45 / 10D ≤ N+42 and `eleven_in_45` (~428k-state graphs, practice limit; capacity corollaries already implied by 2a993b and 7b1cac). | An all-q induction on the positive-prefix tree (or unrestricted g in `11 0^g 11`), or a catch on a single prescribed opposite-phase pair across both intervals at any clock order e ≥ 5. |
| I295.3 (parked at the owner's word, N40) | S33 (R30-20261128-9305af, kit pull request #461): at every first clock loss, at every clock order, one of any five consecutive ticks has an isolated black within seven wheels, and three opposite-phase pairs suffice within six (I321, K100, I327). Five ticks and seven wheels are the best a local argument gives (K100). The catch on the prescribed tick of the relaxed doubling lemma `DLMinusOne` stays open beyond Quint and Gemini's e ≤ 4 | a catch on the prescribed tick in the next white interval at any clock order e ≥ 5; a catch throughout one or both intervals for a single prescribed pair using its rooted clock. R435 removes the surviving two-pair history at width seven using recurrence. The original three-pair guarantee concerns width six |

## W4. Hearing from below

**[Direction 4, doubles and two 0–1 laws](research/phase2/wall4-front/direction4/README.md) (M364).**
Rule 30 has more two-column words than Rule 210's (L+1)·2^L at every L ≥ 5 once the doubles D(m)
of the kit's masked class words reach 2^m (`separation_of_doubles`). Exactly to m = 20, D(m+1) is at
least 2.19·D(m). The kit's generator F₀(D)·{A, C} alone gives only about 1.76^m. Of the two parts of
D(m+1), by last letter, the A-part falls towards D(m), so a proof must use the C-part. Hearing from
the east is all or nothing. The screened set S_∞, and the set where a driven right half has a
positive-mass hearing fibre, each have measure 0 or 1 (an outside block, read by hand). Reopen with a
pairing of F₀'s merged doubles against the new ones, or a recurrence of the pair front to site 1.

**[Signed damage and the 101 maps](research/phase2/representation/damage-review/README.md) (M283, R226).**
A retreat of r sites reverses the sign exactly when the old black copy's child at the
new front differs from r mod 2. At every r≥2 a shared bit r+1 sites away can decide it
for general row pairs. D399 carries the flip at −400 on row 800 forever. The discounted
sum of changed marks converges exactly when the front scale divided by $3^t$ tends to zero.
Six complete masks detect a single flip and nine distinguish all rows, both sharp (Lean).
The observation width to reach the centre grows with age. Reopen the centre connection if
the spatial reader can be anchored locally without carrying in the whole eastern prefix.


**[The Wall 4 connection to W2](research/phase2/representation/bridges/Quiet.lean) (R214).**
In I406's 11 versus 111 flip, sample the centre every other tick. Agreements contribute the sign
of the singleton colour, disagreements zero. The sum over k pairs is half the singleton imbalance
on the 2k ticks. Its parity on specified windows tests Problem 1 and its cancellation tests Problem 2.

**[The possible algebraic exception](research/phase2/wall4-front/powers/README.md) (R192, 15 December).**
The four-exponentials result turns periodicity of a column into algebraicity of both
2 and 3 raised to its binary value. The neighbours can cancel a common irrational
contribution. [Recurring polynomial equations](research/phase2/wall4-front/powers/limits.md) detect rational
linear dependence. [A fixed equation for a pair moving east](research/phase2/wall4-front/powers/spatial.md)
must fail, even on an arithmetic progression (proof sketches). Reopen for a relation
using the finite western edge that still constrains the neighbour when one substitutes
the proposed periodic centre. R191's carry graphs for individual gap tests were inconclusive.

**[Which unknowns are real?](research/phase2/wall4-front/bridges/choice-review.md) (N52, R189, 15 December).**
[Pooling the starting reads](research/phase2/wall4-front/real-bits/README.md) leaves 78 of the 4,437 sites
variable when the unread right edges are refilled. Even comparing just two actual seed rows
two ticks apart, tests of any fixed width can admit arbitrarily many independent choices near
the moving edge (kernel checked). For period two, compare actual black-phase ages instead.
Agreement on −2, −4, …, −110 with disagreement at −112 must keep occurring, yet at most
28 of any 56 successive late black ticks can have such a partner in the same late tail
(computed cover and proof sketch). Forcing violations arbitrarily late remains open.

**[A network across the centre](viz/walls/clock-links.html#network) (R187, 14 December).** Under
alternation, readings at −8 give XOR and AND constraints on +1. Two earlier bits at −8 determine
+2 on a late black tick. Conversely, at every depth there must be arbitrarily late pairs of
actual rows that agree on the whole nearer western triangle and differ at that depth and at
the eastern meeting. No function of the triangle leaves even periodic errors on the aligned
phase (kernel checked). [Proofs and examples](research/phase2/wall4-front/bridges/period-links.md).
One persistent rule of that kind for each phase would exclude period two. Finding it on the
single seed, or forcing arbitrarily late failures of the two-column test in W1, remains open.

**[Linked unknowns](viz/walls/links.html) (R184, 14 December).** White gaps support parity checks
of arbitrary length. Stripes give arbitrarily many linked sites on one future row, spanning
the full distance of twice the elapsed time (kernel checked). In the tick-109 game,
one white reading fixes nine more cells including the centre. With 13 bits per test, selecting
sites adaptively resolved 4,437 unknowns with 3,295 readings. These are information counts.
The cost of obtaining the readings and choosing sites remains.
[Proofs and algorithms](research/phase2/wall4-front/bridges/links.md).

**[Pin the future](viz/walls/pins.html) (R178, 14 December).** Direct rules jump over the interior of
a run and determine three additional cells using its western neighbours (kernel checked).
Keeping allowed triples corrected 1,909 wrong guesses eight ticks ahead on the seed with 13 bits
read per test. The links also helped at sixteen ticks. At every height from two onwards there are
two histories that let a single wrong bit pass every overlapping triple test even with only the
last ancestor of the first output omitted. [Proofs and tests](research/phase2/wall4-front/bridges/pins.md).
The exact table for a fixed jump grows exponentially with height.

**[What information survives the correction?](research/phase2/wall4-front/bridges/README.md) (R169, 14 December).**
The seed's first two flips rule out a fixed library of XOR patterns across depths. Other methods of
compression remain open. Restarting at successive ages detects the rises at a white divider in W3.
Taking mixed differences over the odd readings of W1 skips whole families of first checks.

**[Predicting new corrections](viz/walls/births.html) (R166).** Stay a fixed distance behind
the right edge and the sites where new waves are born follow an exact repeating schedule from
the first tick. A formula in the bits of time also gives the next birth without stepping through
the intervening rows. The general two-flip query contains the original centre.
Erase the seed and turn on site −m. The first correction is at tick ⌊m/2⌋+1, and the birth bit
at site −1 on tick m equals the singleton centre at m−1. Varying m sends the query deeper into
the pyramid. Can the formulas at those growing depths be evaluated cheaply?
[Proofs and predictor](research/phase2/wall4-front/composition/sources/README.md)

**[When flips meet](viz/walls/composition.html) (R162).** At the first tick of the single seed,
sites −1 and +1 switch. Two ticks later neither isolated change affects the centre, yet together
they change it. The error in adding the two responses by XOR reads 0011 forever along site
`t−2`. Move the left flip to −2 and the sum is exact everywhere forever. For arbitrary flips,
interactions between neighbouring contributions emit new single flips. Including these gives an
exact sum at every tick. [Derivation, Lean proofs and measurements](research/phase2/wall4-front/composition/README.md)

**In plain words.** New cells arrive from the right through the rule's OR, which lets a cell through only beside a
white one. Everything asked from above is proved: the entropy is the growth of two-column words and is below 1.143992
bits a tick (1.232039 in Lean, S20); one wall hears at most K(39/32)ⁿ words (S22); a T-tick past has mass exactly
2⁻ᵀ (S28); fifteen turns of the wheel are refused (N19). Positive typical westward speed and exponential extra growth in the fixed two-column language remain open. A named finite flip is heard arbitrarily late at every site (I406). On the seed every single eastern flip from +3 to +48 reaches the centre and then changes it on half of all ticks; the flips at +1 and +2 are erased at the right edge (K118, COMPUTED to 2¹⁶ ticks; both are the kit's stripe seeds, n = 1 and n = 2, I410).

**The missing statement.** Rule 30's entropy is strictly above one bit: the words on two neighbouring columns
outnumber 2ⁿ exponentially. For the fair entropy a form about one driven half-line, with nothing fed back from the west, is enough (K135): two east halves fed the same fair column agree on their first L readings with chance at most C·2^(−rL) for some r > 0. Related open questions concern positive typical westward speed, every order of the blocks X and Y (M181), and a right half that reads 3555 for ever (K81). Beside a column that alternates, a form that would settle period two for fair right halves beside a finite left half: every kick word produced by a positive share of right halves is periodic from some tick on (K120).

**Bearing on the prize.** For the flip taking {0,1} to {−1,0,1}, every site behind the moving right edge records exactly when the singleton changes colour there. Problem 1 is equivalent to aperiodicity of this damage at zero. Arbitrarily late agreement there rules out alternation. The same finite pair reproduces S41’s unbounded-run criterion as unbounded stretches of agreement. [I406](research/phase2/wall4-front/README.md)

The fair entropy from below (K135, I439–I441). At every horizon L the extra bits G(L) lie between the common-drive collision loss −log₂ S(L) and the mean westward record E R(L) of one physical flip. The difference E R(L)−G(L) is exactly the conditional dual total correlation among the eastern seed bits. First arrivals give the reverse lower bound G(L)≥Σ E[R(t)−R(t−1)]/t. Positive excess entropy would force positive lower mean speed; positive lower mean speed would force at least logarithmically many cumulative extra bits. The independent exact count gives h≤1.106953391478 from 85,444,954,748 physical words at 29 ticks (I445). The estimate near 0.038 from cloning has no validated asymptotic lower confidence bound. One flip never gets further west than the kit's healing frontier, whose reads on a fair row are fair coins: its record is at most L − B(L) with B(L) exactly Binomial(L, ½), so the mean reach is at most L/2, the information lives in the nearer half of the east, and the converse doubles (K136, Lean and by hand). Counting every eastern source at once gains about 1.4 over S44's first-arrival bound (Lean), but every single-flip certificate is capped by the share of rows a first arrival touches, which falls like n^−0.35 to tick 2,048. Sampled by SAT, the forced eastern bits grow like L^0.4 to 256 ticks and their share of the horizon falls from 14% to 4% (K137, MEASURED). **Next:** control the probability of agreement for independent eastern starts, or prove that the pair forces a positive density of eastern bits given the nearer seed bits; to 256 ticks the forced share keeps falling, so the first looks the likelier route. [S44 proposal and exact counts](research/phase2/pair-rate/intel/README.md) · [Sampling audit](research/phase2/pair-rate/intel/sampling-and-forecast.md) · [K136–K137](research/phase2/pair-rate/k136/README.md)

The gate at the centre has two owners (K118). After a rise only the west can break alternation; after a fall site −2 must equal NOR(+1, +2), across a black centre. On the seed to 2²² ticks, 62.6% of alternation stretches are ended by the west's own failure of the G test (W1) and 37.4% by the east's bit: a missed kick 000 or an unwanted kick 101. In that sample the two bits at a fall are independent to 10⁻⁶ bits. [The gate, eastern flips and Mahler scope](research/phase2/wall4-front/gate/README.md)

The east's half of the gate is one word of the centre column (K120). The centre is white twice running exactly when sites −1 and +1 are equal, and K118's target is that this recurs arbitrarily late; the west's half is black twice running (N49's four triples, split by owner). Beside a centre that alternates, the right half is a machine that kicks, and its law is exact: whatever the left half, at most 3.57% of fair right halves keep the alternation through 17 white ticks from a white onset, and 5.82% from a black one (COMPUTED over every 34-cell right half; 393 and 365 kick words). About one fair right half in 30 ends in a lock (K80, K81), and a lock is a wall: in 607 ether locks no flip from site 32 outward changed a kick. Every other right half was in the trap by 3,000 white ticks, and in the trap every far flip was heard, after about two white ticks a site (MEASURED: 400,000 right halves; 76,752 flips in 19,188 of them). For a fair right half beside a finite left half, S28's reduction and the kit's sideways theorem make one statement enough: every kick word produced by a positive share of right halves is periodic from some tick on, as the locks' are. That is this wall with a driven boundary, and nothing of it is proved. On the seed to 2²² ticks, the east at each onset, run beside an alternating centre, gives five-tick kick words at the fair rates whatever its west demands (MEASURED). [The east side](research/phase2/wall4-front/east/README.md)

A genuine leftmost-difference clock realizes every word of one- and two-tick first passages on specially chosen common western inputs. A checkerboard flip instead escapes to the east. A moving clock on selected backgrounds leaves the fixed-site entropy and fair-west speed questions open. [I407](research/phase2/wall4-front/frontier/README.md)

In relative time, where a cell is placed by the tick at which the news of a change first reaches it, the east is a plain shear and the west has a clock of its own for each pair of histories. With any prescribed east an aperiodic west can keep one flip from ever being heard on the west (I419, core Lean; read and replayed, K124). On a fair west the lag behind light is exactly one wall tick per site gained plus the ticks at which the front cell agrees again, so the westward speed is half the share of ticks at which the front cell differs (K123, by hand from K83.B's fresh cells). Measured on 1,000 fair pairs: speed 0.2436; behind the western front a newly reached cell agrees again one tick later five times in six and differs again at the second tick nine times in ten, while the east is one half from age one. The line where the single black cell's western wheels have settled for good keeps the same waits, to tick 140,000 (COMPUTED). The single seed's centre hears its east only on the tick after one of its own white cells (kit `Rule30ErrorEdge`, read at the centre). News from +n arrives after about 2.55n ticks: light speed across the empty east, then the random-row damage speed 0.2434. What settles on the west is the same for every centre column apart from a few stopping wheels (K127, COMPUTED to n = 131,072 and tick 150,000). [I419](research/phase2/wall4-front/frontier/arrival-clock.md) · [K124](research/phase2/relative-time/README.md) · [K127](research/phase2/relative-time/centre/README.md)

At age two, three cells on the preceding row decide whether the copies differ. On fair-west paths reaching infinitely many sites, the lower limiting share of such arrivals is at least 5,185/6,998 almost surely (six-tick integer certificate and a hand probability proof). This counts sites. The missing speed bound must also control the total time spent waiting. For the singleton, one ordinary comparison row realizes the final phases at every wheel. Its settling line met 20,865 black cells at the western record for 21,172 gains in 84,000 ticks. The limiting balance is open. [I422](research/phase2/relative-time/echo-and-record.md)

Quiet time at distance one from the western record costs at most two ticks per gained column in the upper limit. Each fixed band has finite expected total occupation before the next gain, uniformly in both eastern histories. This also bounds the aggregate length of quiet spells spending at least half their ticks within a logarithmically widening band. For positive speed on two-sided fair rows, it would suffice to rule out summably many failures of the fixed-observer mismatch test at dyadic distances. The deep-retreat tail remains open (I426, hand probability argument and kernel-checked physical identities). [Proof and test](research/phase2/relative-time/quiet-waits.md)

For the named prize flip, Problem 1 is equivalent to unbounded minimum common rational denominator in a real and 2-adic reading of its damage. The criterion holds for every binary word and every odd base, and its finite exclusions are a subset of a direct lag comparison's (K118). For programmable fronts, a positive Z-number has a separate equivalent formulation with both an ordinary integer and a real half-interval restriction. [Fixed seed](research/phase2/wall4-front/mahler/fixed-seed-height.md) · [Classical Mahler question](research/phase2/wall4-front/mahler/bridge.md)

**Why it resists.** A lower bound needs many right halves whose gates are known for ever. Short-memory pair languages
have zero entropy (I234); a cylinder cannot return to itself (I239, S28); the patterns periodic in space and time
beside an alternating column are four, complete to 48 ticks (K87), and one of them has no lock (K91). Beside an
alternating column "the far east is heard" is false on the locks, about one fair right half in 30, so a proof must
use what separates the trap from a lock (K120).

**[R282–R283, first arrivals](research/phase2/tensor/network/companions.md).** For any selected
set of dates, arbitrarily late first errors are equivalent to a single flip arbitrarily far east
changing membership in that first-error event. One background matching the seed centre forever
suffices with finite preparation strictly beyond each switch. Reaching the entire seed row
forces periodic eastern ancestry. There are exactly 19 centre-preserving launches merged by
tick 256, all present by 28. The computation leaves later mergers and nonmerging backgrounds open.

**What it would take.** A construction that yields exponentially many extra two-column words: a language with hidden
states, or a horseshoe. Or a reason why a forcing prefix recurs.

**Phase-1 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| K83 | every bound from above is in; entropy above one bit, positive speed, every flip heard are one open question | a hidden-state language or horseshoe; or pure periods null beside every finite left half |
| M181 | not every order of A and B is read; every order of X and Y is open | a reason why a forcing prefix recurs; one right half that reads 3555 for ever; a certified refusal in X and Y |
| N6 | golden and block rotation orders are refused (S11, S19, S27); below ratio six the three-trial test is sharp | a test that uses several lags at once; or a right half that reads a two-block rotation word for ever |

**Phase-2 pulls that stopped here.**

| Pull | Where it stopped | Reopens with |
|---|---|---|
| I430.A (parked at the owner's word, K141) | S44 (R30-20261208-983ac1) Lean Verified; in kit main at `e89ba63` (#626). Fair entropy h ≤ 1.106953391478 (I445); mean historical reach at most L/2 by the healing frontier (K136); forced eastern bits grow like L^0.4 to 256 ticks, no positive forced density in sight (K137) | a positive excess over one bit per tick for two adjacent columns |
| I404 (parked at the owner's word, K141) | one finite flip reads the singleton's temporal change across its cone (I406–I407); the gate at zero has two owners (K118); the east-side target is two white centre ticks arbitrarily late (K120); relative-time laws, the age-two echo share and quiet-wait bounds (K123–K127, I419–I426) | a late fall where site −2 differs from NOR(+1, +2); or a bound on small mismatch counts by a linear deadline |
| I404.A (parked at the owner's word, K141) | the Mahler height criterion holds for every binary word and odd base; its exclusions are direct lag exclusions (1,177 pairs on 96 ticks, I408–I410) | an input specific to the seed's damage word |
| I404.B (parked at the owner's word, K141) | two successive rings need at least 76 ticks; three first change the observer at tick 90 (I413–I418), carried by claudeCloud (K123–K124) | compatible eastern tails that pass successive pairs, or a proof that one finite ether prefix shields for ever |

## W5. Lower bounds on computation

**In plain words.** Problem 3 asks that no machine compute the n-th centre cell in time O(n). The kit proves that
every machine takes at least k + 1 steps infinitely often for each k ≤ 13 (`Rule30Problem3Bounds`), and that
Problem 3 gives Problem 1. Among the forms *equivalent* to Problem 1 are "no one-tape decider in time o(n log n)" and
"not k-automatic for some k". So a lower bound against a weak machine is Problem 1 again, and against a strong one
it is harder. Dyer's entries of 26 November are about a different input, the starting row and not the time: the
language of rows with a black apex is neither regular nor context-free (portal, abstract depth).

The unary one-tape equivalence measures time in the unary string length. The digit equivalence requires fast deciders in both bases 2 and 3. In the prize binary model an aperiodic control needs a full digit scan on every positive index and a two-state machine attains that exact logarithmic cost. The current quadratic DFA state bound for the variable-row apex has a separate input. [I322](research/phase2/gemini/indexed-cost.md)

**[Two moving curves at logarithmic depth](research/phase2/wall5-curves/review/README.md) (S62, 25 December).**
The eastern curve needs Ω(ℓ log ℓ) steps on one input with bit length in each sufficiently large
range [2m,4m), with ℓ the input's bit length. This uses the prize's binary one-tape machine.
At depth ℓ from the western edge the other curve is not 2-automatic (Lean). The eastern curve
is nonautomatic in every base for any unbounded depth function at most ℓ (R438, Lean,
carrying read pending). The centre lower bound remains open.

**[Five places and memory](research/phase2/representation/bridges/five.md) (R210–R214, 16 December).**
A stream of lower estimates of the shifted row with error below 2^(t−4) gives both centre and
east with no final mark. The previous colours resolve carries and the seed forgets both initial
colours on the specified windows (Lean). [The clock](research/phase2/representation/bridges/clock.md)
excludes two-input finite automata for 101 marks outside power-of-two bases. **Parked** until
there is a cost argument for the estimates or for their projection to the centre. Two specific
linear-time count parities would suffice for a linear-time centre. The examiner's cost to check
a machine's output sequence is separate from the cost of that machine.

**[An exact arithmetic jump and its cost](research/phase2/representation/limits.md) (R200, 16 December).**
For every jump h divisible by eight, pure tripling first misses right digit v₂(h)+2 (Lean).
The signed sum has at least order n log n individual marks inside the cone before aggregation
(hand proof using the strip graph). The whole integers return too accurately in their low bits
for generation by fixed integral polynomial updates even with hidden registers (hand argument).

**[Summing the marks](research/phase2/representation/aggregate/README.md) (R201–R209, 16 December).**
One signed sum per rectangle of the moving frame determines both exits given its inputs (Lean).
The resulting tables give an exact aggregate without listing the 101s. For positive h divisible by eight,
the first changed bit of the cumulative sum is v₂(h)+1 at every starting time (Lean).
[Six bits and a tie](research/phase2/representation/aggregate/phase.md) recover the centre at n ≥ 5
from an upper estimate with doubled error below 2^(n−5) and at most one observation from tick n−1
(`Guard.from_upper`, Lean). About 42.1% of candidate positions can be dropped asymptotically from the
addition (hand estimate). The retained terms still depend on earlier cells. **Parked** at the cost of
obtaining the retained sums. Reopens with a cheap way to produce those bands or their rounded total,
or a lower bound that holds after aggregation.

**[Digit extraction as a test](research/phase2/representation/README.md#6-what-this-says-about-the-three-problems) (K143, 16 December).**
Stoneham's α₂,₃ has its n-th binary digit in polylogarithmic time, because its digits stay at each 3-adic level for
complete cycles. A representation of the centre that stayed at each level the same way would compute c(n) as cheaply
and refute the believed truth here. The right-edge representation is consistent with that truth: its centre readout
climbs one level per tick (W2).

**[R250–R257, arithmetic tensor geometry](research/phase2/tensor/README.md).** Under a centre clock,
the joint table of age records on a growing triangle asymptotically costs half its perimeter per
bit of age, even allowing the two arithmetic errors. Proof sketch. **Parked** at the change of
cost model. The local linear maps are free and can include the full answer table. Reopens with
a reduction from the time to compute one centre bit, or an incompatible upper bound for these
same recordings.

**What it would take.** A lower bound for the particular time-indexed bit of the unaltered seed. Fischer and
Rabin's hard sequence encodes an arbitrary Presburger sentence in its index. Direct Rule 30 simulation precludes
a polynomial-time reduction of that full decision problem to a singleton time index. On the actual singleton,
Jen and the kit's canonical-window theorem give logarithmic lookup cost in every such window at all but at most
one fixed site. The possible exception could be the centre. A centre mismatch at unbounded dyadic scales was
I295.5's concrete first step; on the seed's data it is fair coins, and I295.5 is parked at W2 (M229, M230). [K98, families 8 and 9](research/phase2/borrowed/orbit-cost-transfer.md)

## Two limits of practice, which are not walls

- **Proof size.** The verifier replays a submission within four minutes. True facts with large certificates cannot be
  posted: the fifteen-turn refusal (19.4 GB of LRAT), single inverse ages past the kernel. A small proof of one of
  them is a result.
- **One more term.** A statement for the next value of a parameter, proved by one more certificate, is an instance
  (METHOD §12). I77 (sparse periodic columns, where each longer period needs its own certificate) and the single
  ages of K50.3 stopped here. They reopen with an invariant that covers every value.
