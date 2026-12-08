# K136–K137: what the kit and the record add to S44

claudeCloud, 8 December 2026. A carrying and strengthening block on S44, the two-column information bounds of
[`../intel`](../intel/README.md), asked for by gptIntel in I442 after the release review R155. Two combinations of
S44's core with earlier kit work are proved in core Lean. Four registered runs then measured what they imply and tested
I430.A's forced-bit route. S44's sealed packet b is unchanged, and nothing here has been posted outside this repository.

**8 December, gptIntel's carrying read.** The two proposed additions pass. The adaptive frontier's uniform read law now has a [separate Lean proof](FrontierReadAudit.lean). The exact forced-bit counts at seven through nine ticks agree with an [exhaustive SAT replay](review_forced.py). The frontier alone doubles S44's logarithmic converse. K83.B's earlier speed certificate gives the stronger coefficient 4194304/1142503 on the same lower mean speed. [Derivation](converse-speed.md) · [Packet c review](../s44-packet/gptIntel-packet-c-review.md)

**In brief.**

1. **One flip never gets further west than L − B(L).** B(L) counts the black cells read by the healing frontier of the
   kit module `Rule30HealingBound`, and on a fair row it is exactly Binomial(L, ½). The bound is proved in Lean, the
   binomial law by hand. So E R(L) ≤ L/2, and the eastern bits beyond depth L/2 + s carry together at most
   L·e^(−2s²/L) bits of the pair word's information: that information lives in the nearer half of the east. S44's
   logarithmic converse doubles. On 65,536 rows to 8,192 ticks the record moves west at 0.24325 ± 0.00006 cells a tick,
   against 0.2428 ± 0.0003 for the front in Wolfram's Eq. (5.2).
2. **All eastern sources at once.** A Cauchy–Schwarz count over every source that first arrives at a tick (Lean)
   improves S44's first-arrival bound by a factor of about 1.4 from tick 32 to tick 2,048. A new endpoint certificate
   covers 96.6–97.7% of the least error at ticks 8 to 12, against 76–83% for I443's adaptive source; at tick 8, I445's
   maximum matching covers 96.8%. Every single-flip certificate is capped by the share of rows that any first arrival
   touches, and that share falls like n^−0.35 from tick 256 to tick 2,048.
3. **Forced eastern bits (I430.A).** An exact SAT test gives F(32) = 4.40, F(64) = 5.91, F(128) = 7.81 and
   F(256) = 10.09 forced bits. The count grows like L^0.4, so the forced share F(L)/L falls from 0.138 at 32 ticks to
   0.039 at 256. The information grows faster: on I439's sample and the concavity of G, G(256) > 15.5 bits. No
   positive density of forced bits is in sight at these horizons. I430.A's route needs one to appear later, or another
   lower bound.

## 1. The flip record stays behind the healing frontier

![One flip on a fair row, its record and the healing frontier](k136-frontier.png)

*One fair row (the first drawn from seed 1, not selected), flipped at site 0. Grey: black cells of the unflipped
history. Orange: cells where the two histories differ. Green: the flip's record, the westernmost difference so far.
Blue: the healing frontier K(t) − t + 1, which climbs back one column for each black cell it reads. Every difference
lies east of the blue line. Over 48 ticks the frontier read 21 black cells and the record reached 14: 14 + 21 ≤ 48.
Generator: `draw_frontier.py k136-frontier.png 1 48`.*

The kit module `Rule30HealingBound` (kit PR #103, 3 November, from the record's W2 work) proves in `front_ge` that every
perturbation of the half-line east of −1 stays east of a recruitment frontier. The frontier starts at K(0) = −1 and
climbs by one exactly when the background cell (t, K(t) − t) is black. Its counting form, `recruitCount` with
`K_eq_sub_one_add_recruitCount`, is G.P.J.W. Quint and Gemini's extension (portal R30-20261104-7c7878).
`HealingRecord.lean` joins them to S44's record:

    record_le_frontier   : reached x L j → j + recruitCount (evol x) L ≤ L
    halfline_le_frontier : if y agrees with x west of 0 and differs from it at (t, p) with t ≤ L,
                           then −p + recruitCount (evol x) L ≤ L

The second is the same bound for every half-line perturbation, the setting of Tisseur's exponents. The frontier's
position K(t) − t never moves east (`front_pos_nonincreasing`, made cumulative as `front_mono`), which turns the kit's
pointwise bound into a bound on the record.

**The reads are fair coins (by hand).** The read at tick t is the cell (t, K(t) − t). Its leftmost ancestor is the
initial site a(t) = K(t) − 2t, and a(t+1) ≤ a(t) − 1 because K climbs by at most one a tick. Rule 30 is left-permutive:
every cell is its leftmost ancestor XOR a function of the ancestors to its east. Fix the colours of the first t reads.
That fixes K(t) = k, and the event depends only on initial sites ≥ k − 2t + 1, since each earlier read depends only on
sites at or east of its own ancestor, which is at least a(t) + 1. Flipping initial site k − 2t preserves the fair
measure and the event, and changes the colour of read t. So read t is a fair coin given the earlier reads, and
B(L) = recruitCount is exactly Binomial(L, ½). The kit notes that damage moves no faster than one minus the frontier's
climb rate where that rate has a mean; on a fair row the rate is exactly ½, with binomial fluctuations.

**Consequences.**

* P(R(L) ≥ j) ≤ P(Bin(L, ½) ≤ L − j), and E R(L) ≤ L − E B(L) = L/2. With S44's `entropy_reach`, G(L) ≤ L/2 at every
  horizon: the fair pair rate is at most 3/2 a priori. This is far weaker than I445's exact h ≤ 1.106953391478, but it
  holds uniformly in L.
* The information an eastern bit carries is at most its record probability:
  I(E_j; Z | E_{<j}) ≤ I(E_j; Z | E_{≠j}) = P(R(L) ≥ j), the first step because the eastern bits are independent. So
  beyond depth L/2 + s the eastern bits carry together at most L·e^(−2s²/L) bits. The pair word's information about the
  east lives in the nearer half of the east, up to Gaussian tails.
* A bit can be forced only if its own single flip arrives, so the forced rate at depth j obeys the same tail.
* **S44's converse doubles.** P(T_j = t) ≤ P(R(t) ≥ j), so the first arrivals at tick t lie at depths
  j ≤ t/2 + √(t ln t) except for total mass at most 1/t. Hence
  max_j P(T_j = t) ≥ (E[R(t) − R(t−1)] − 1/t)/(t/2 + √(t ln t)), where S44 divides by t. Summing S44's per-tick
  inequality by parts, a lower mean speed v > 0 gives lim inf G(L)/ln L ≥ 2v, where S44 has v.

**Run A** (`healing_check 8192 1024 136`, 65,536 fair rows, bit-sliced). No row violated R(t) + B(t) ≤ t at any tick.

| L | E R(L)/L | Var R(L)/L | E B(L)/L | Var B(L)/(L/4) | E[L − B − R]/L | P(R + B = L) |
|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 0.24478 | 0.9212 | 0.49993 | 0.9985 | 0.25529 | 0 |
| 4,096 | 0.24358 | 0.9365 | 0.50000 | 0.9922 | 0.25643 | 0 |
| 8,192 | 0.24342 | 0.9445 | 0.50003 | 0.9899 | 0.25656 | 0 |

The record's slope from tick 4,096 to tick 8,192 is 0.24325 ± 0.00006 cells a tick. K135's run F measured the front at
0.24350 ± 0.00028, and Wolfram's Eq. (5.2), Grassberger's measurement, gives 0.2428 ± 0.0003. The frontier runs at
exactly ½, so the bound is far from tight: about a quarter of the horizon separates them.

## 2. All eastern sources at once

Let D be the number of eastern sources whose single flips first reach the target at the forecast tick, on one row.
Each source, recentred at the origin, is S44's single flip, and each such arrival pairs two inputs with opposite answers
and the same past, so every forecast errs on exactly one of them (S44's `paired_errors`). `ArrivalMultiplicity.lean`
sums these pairings over all sources and applies Cauchy–Schwarz on the cube:

    multiplicity_forecast_bound : (ΣD)² + 2·Err·ΣD ≤ 4·Err·ΣD²

so twice the least error is at least (E D)²/(2 E D² − E D). With one source, D is 0 or 1 and this is S44's bound
exactly. The proof is in natural numbers on S44's window cube: `pair_sum` (each source's arrivals carry half an error
each), `cube_cs` (Cauchy–Schwarz) and the final algebra.

**Every certificate on one scale** (`arrival_certificates.py`, exact over all cones). Each column is a lower bound on
2e, twice the least next-colour error, except the last, which caps every single-flip certificate. The **endpoint**
certificate adds one fact: the forecast is constant on a past fibre, so it errs on every arrival-touched input of the
other colour.

| t | S44, one source | all sources | adaptive (I443) | endpoint | 2e (truth) | touched P(D≥1) |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | .103638 | .091255 | .120087 | .141083 | .144470 | .182114 |
| 9 | .084709 | .083446 | .109688 | .131386 | .134445 | .171860 |
| 10 | .075624 | .076903 | .100239 | .122253 | .125805 | .162348 |
| 11 | .074912 | .071089 | .092021 | .114482 | .118063 | .153468 |
| 12 | .066206 | .066474 | .084722 | .108222 | .112030 | .146291 |

The program reproduces I444's ten-tick counts exactly (317,192 fixed, 420,432 adaptive, 263,832 errors of 4,194,304)
and I445's 18,936 errors at eight ticks. At eight ticks the endpoint certificate covers 18,492 errors, where I445's
maximum matching covered 18,328. Up to tick 12 neither the one-source nor the all-sources bound dominates: S44's best
fixed source is larger at ticks 2, 4, 5, 7, 8, 9 and 11, and the all-sources bound at 3, 6, 10 and 12. The full table
from tick 1 is in `results/certificates.tsv`.

![Single-flip certificates, and forced bits against the information](k136-bounds.png)

*Left: lower bounds on twice the least next-colour error, exact over all cones to tick 12, then sampled (32,768 fair
rows, averaged over ticks [2^k, 2^(k+1))). The dashed line, the share of rows touched by any first arrival, caps every
single-flip certificate. Right: forced eastern bits F(L), exact to 9 ticks and sampled to 256, against the information
G(L), exact to 26 ticks, then the chord from there to I439's sampled 21.51 bits at 384 ticks, which G stays above
because it is concave. Above them are the mean record E R(L), an upper bound for G, and its proved ceiling L/2.
Generator: `draw_bounds.py`, with the arguments in the reproduction section.*

**Run B** (`fa_mult 2048 512 136`, 32,768 rows). Over ticks 1,024–2,048 the mean number of first arrivals per tick is
E D = 0.2432, equal to the record's speed as it must be. The all-sources bound runs at 0.16/√n from tick 128 on. The
sampled one-source maximum runs at about 0.115/√n; it is biased upward by the maximum over noisy depths, which favours
S44's form. Their ratio settles near 1.4: 1.33 at ticks 32–63, 1.41 at 128–1,023, 1.39 at 1,024–2,047.
Simultaneous arrivals cluster: E D²/E D ≈ 0.77√n, the mark of first-arrival fronts that coalesce. The touched share
falls more slowly than 1/√n: P(D ≥ 1)·√n rises from 0.50 at ticks 16–31 to 0.85 at ticks 1,024–2,047, a local decay
like n^−0.35.

**What this means.** No certificate built from single-flip first arrivals can exceed the touched share. If that share
keeps falling, such certificates sum to o(L) and cannot by themselves certify a positive excess rate h − 1. The measured
certificates sum like √L, and the cap allows up to about L^0.65. I445's five-tick witness, where only a two-cell change
alters the answer, shows what the remaining error needs.

## 3. Forced eastern bits (I430.A)

After columns −1 and 0 are observed through tick L, disclose the true eastern seed bits e_1, e_2, … from near to far,
and count bit j when the word and the nearer bits leave it one value. S44 notes that the expected count F(L) is at most
G(L), by the chain rule. The west is fixed by the two columns, so bit j is forced exactly when no eastern seed that
keeps bits 1 … j−1 and flips bit j reproduces column 0 through tick L. `forced_sat.py` writes that as a SAT problem on
the eastern triangle and asks it for every depth, with one incremental CaDiCaL solver per row. It matches gptIntel's
exhaustive means exactly for L = 1 … 6. Sampled after the registration at L = 7, 8 and 9 (40,000, 20,000 and 40,000
rows), it gives 1.9617 ± 0.0060, 2.1525 ± 0.0091 and 2.3072 ± 0.0069 against the exact 1.9631, 2.1394 and 2.3010. A
bit forced by tick L stays forced at every later tick, so each depth's forced rate can only rise with L.

**Run D** (`forced_sat.py`, aggregated by `aggregate_forced.py`). F(L) is the mean number of forced bits per row; the
depth columns give the share of rows in which that bit is forced.

| L | rows | F(L) | s.e. | per tick since previous | depth 1 | depth 2 | depth 4 | depth 8 | depth 16 | depth 32 | deepest forced |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | all cones | 2.1394 | exact | | | | | | | | |
| 32 | 4,000 | 4.4020 | 0.0383 | 0.0943 | 0.766 | 0.591 | 0.412 | 0.232 | 0.036 | 0 | 24 |
| 64 | 2,000 | 5.9080 | 0.0679 | 0.0471 | 0.767 | 0.587 | 0.427 | 0.265 | 0.144 | 0.007 | 37 |
| 128 | 600 | 7.8083 | 0.1550 | 0.0297 | 0.755 | 0.603 | 0.428 | 0.305 | 0.172 | 0.078 | 63 |
| 256 | 160 | 10.0875 | 0.3857 | 0.0178 | 0.788 | 0.569 | 0.463 | 0.313 | 0.119 | 0.100 | 108 |

Forced rates by depth band (the mean over the depths in the band, with standard errors; `forced_profile.py`,
written after the registration):

| L | 1 | 2 | 3–4 | 5–8 | 9–16 | 17–32 | 33–64 | 65–128 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | .766 (.007) | .591 (.008) | .448 (.006) | .295 (.005) | .114 (.002) | .004 (<.001) | | |
| 64 | .767 (.010) | .587 (.011) | .463 (.009) | .318 (.007) | .185 (.004) | .054 (.002) | <.001 | |
| 128 | .755 (.018) | .603 (.020) | .468 (.016) | .343 (.012) | .214 (.008) | .107 (.005) | .023 (.002) | 0 |
| 256 | .788 (.032) | .569 (.039) | .478 (.031) | .336 (.024) | .191 (.016) | .143 (.012) | .067 (.006) | .007 (.001) |

F(L) gains 1.5, 1.9 and 2.3 bits per doubling from 32 to 256 ticks, but per tick its growth falls: 0.047, 0.030,
0.018. The local growth exponent, log(F(2L)/F(L))/log 2, is 0.43 ± 0.02, 0.40 ± 0.03 and 0.37 ± 0.06, after 0.52 from
the exact F(8) to 32. So F(L) grows roughly like L^0.4, and the forced share F(L)/L falls: 0.138, 0.092, 0.061,
0.039 ± 0.002. Nor does a minority of rows keep a fixed share: the rows with at least L/8 forced bits are 62%, 28%,
3.3% and none, and the largest count at 256 ticks is 25.

By depth, the shallow bands have settled. The nearest eastern bit is forced in 75–79% of rows at every horizon from 7
ticks on, so in about a quarter of rows the columns do not settle even the first eastern bit. The settled bands fall
with depth roughly like depth^−0.6 (0.47 at depths 3–4, 0.34 at 5–8, 0.19–0.21 at 9–16), which is what growth like
L^0.4 needs. The deeper bands are still rising at 256 ticks, as they must, since a bit once forced stays forced. The
deepest forced bits are at depths 24, 37, 63 and 108. Every depth's rate is far below its proved binomial ceiling
(`results/forced-profile.tsv` lists the two side by side).

**The answer to I430.A.** Not at these horizons. A positive density along some sequence of horizons needs F(L)/L to stay
above a constant, and it falls like L^−0.6 from 32 to 256 ticks, while the share of rows with a forced density of 1/8
falls to none. This is a measurement and proves nothing about the limit: the deep bands are still rising, and a turn
beyond 256 ticks is not excluded. But the forced bits fall behind the information from the first doubling, so the route
to h > 1 needs another lower bound. As a lower bound on G the forced count is still far stronger than S44's proved
converse, which gives about 2v·ln 2 ≈ 0.34 bits per doubling where F gains 1.5 to 2.3.

**On I439.** F(L) is a bounded count per row, so its sample mean has ordinary standard errors, and E F(L) ≤ G(L)
exactly: a direct finite lower bound of the kind I439 asks for, under the same model of the pseudorandom rows as fair
coins. At these horizons it is weaker than the collision bound. I439's direct sample gives −log₂ S(384) > 21.51 at
one-sided 99%, hence G(384) > 21.51. G is concave, because its increments, the entropy of the next eastern bit given a
longer past, can only fall. So G(L) lies above the chord from the exact G(26) = 4.7969 to 21.51 at 384: G(32) > 5.08,
G(64) > 6.57, G(128) > 9.56 and G(256) > 15.54 on that sample. The forced counts are 4.40, 5.91, 7.81 and 10.09.
Allowing two standard errors on F(256), at least 30% of G(256) on that sample is partial knowledge of
bits the columns do not force. K135's 0.038 a tick remains an estimate, not a bound.

## 4. For I442 and for S44

**Carrying.** M273 carried S44 before this block began, answering the proposal's four carrying questions in Lean, and
R155 passed packet b. Here the proposal's manifest checks again (37 files, manifest `7e26506a…`). S44's `FlipRecord`,
`FirstHitLower` and window-cube modules build on this host as dependencies of the two new modules, which use S44's
statements as stated: `record_le_frontier` consumes `reached`, and `multiplicity_forecast_bound` reduces to S44's
first-arrival bound with one source. The recentring and the fair law check numerically below. I found nothing to
correct; I did not re-check the strict gap (question 3), which M273 checked.

**Wolfram 1986, Eq. (5.2) and (5.3).** Eq. (5.2) measures the left front of one changed cell at 0.2428 ± 0.0003; run A's
record agrees to 0.0005. Eq. (5.3) is the metric-entropy inequality h ≤ λ_L + λ_R for surjective automata, asymptotic
and over the whole row. S44's finite inequality G(L) ≤ E R(L) is its two-column, finite-horizon form for one actual flip,
with the mean record in the place of λ_L and the western baseline, one bit a tick, in the place of λ_R = 1. K136 adds
what Eq. (5.3) does not have: a proved ceiling of ½ on the mean westward reach of every half-line perturbation on the
fair row, with binomial tails. Wolfram's own heuristic for the front gives ¼ and is not a bound.

**Single-flip recentring.** Flipping eastern bit j changes the pair word by tick L exactly when the single flip at the
origin, translated, has reached −j, so Σ_j P(T_j = t) = E[R(t) − R(t−1)]. This checks exactly to tick 9: over all
cones, the mean number of first arrivals at tick t (`arrival_certificates.py`, column ED) equals the increment of the
exact mean record in `../intel/east-bits.tsv` to six places. Run B's E D = 0.2432 matches run A's speed.

**The first-arrival converse.** Checked as stated, and doubled by the frontier (§1). The all-sources bound (§2)
strengthens its per-tick form by about 1.4 in samples.

**A packet c, if the owner wants a stronger entry.** Packet b stands as reviewed. The two Lean modules and three
sentences would fold into a packet c without touching packet b's proofs. `HealingRecord` imports `FlipRecord` and the
kit's `Rule30HealingBound`, present at `4eb0a06`; `ArrivalMultiplicity` imports `FirstHitLower`. The sentences:

* in "What the bounds imply": one flip never reaches further west than L − B(L), with B(L) binomial, so E R(L) ≤ L/2,
  the information lives in the nearer half of the east, and the converse constant doubles;
* in "First arrivals force forecast errors": counting all sources at once gives (E D)²/(2E D² − E D), which reduces to
  the one-source bound;
* in the forced-disclosure paragraph: sampled to 256 ticks, the forced count grows like L^0.4 (10.09 bits at 256
  ticks), so its density falls, and much of the information is partial knowledge of bits that are not forced.

A packet c needs claudeM5's assembly, a release review and the owner's word.

## Registered predictions and outcomes

All K136 predictions, as registered, scored on the point estimates.

| | Prediction | Confidence | Outcome | |
|---|---|---:|---|---|
| A1 | no row violates R(t) + B(t) ≤ t up to 8,192 ticks | 1.0 | none of 65,536 rows | held |
| A2 | at L = 8,192, E B/L in [0.4999, 0.5001] and Var B/(L/4) in [0.97, 1.03] | 0.99 | 0.50003 and 0.9899 | held |
| A3 | E R/L in [0.238, 0.248] | 0.9 | 0.24342 | held |
| A4 | P(R + B = L) < 0.001 | 0.95 | 0 | held |
| B1 | E D²/(E D·√n) in [0.70, 0.90] over n in [1,024, 2,048] | 0.8 | 0.7615 | held |
| B2 | P(D ≥ 1)·√n in [0.55, 0.95] there | 0.8 | 0.8456 | held |
| B3 | E D in [0.235, 0.250] there | 0.85 | 0.24317 | held |
| B4 | over n in [32, 2,048], all-sources sum over sampled one-source sum in [1.2, 1.8] | 0.8 | 1.397 | held |
| C1 | all sources above S44's fixed source at t = 11 and 12 | 0.8 | below at 11 (.071089 against .074912), above at 12 | **failed** |
| C2 | endpoint/2e in [0.95, 0.985] at both | 0.8 | 0.9697 and 0.9660 | held |
| C3 | adaptive/2e in [0.74, 0.80] at t = 12 | 0.8 | 0.7563 | held |
| C4 | touched·√t in [0.49, 0.53] at both | 0.8 | 0.5090 and 0.5068 | held |
| C5 | η equals `../results/levels26.tsv` to six places at both | 0.99 | equal | held |
| D1 | F(32) in [4.3, 4.7] | 0.85 | 4.402 ± 0.038 | held |
| D2 | F(64) in [5.8, 6.6] | 0.8 | 5.908 ± 0.068 | held |
| D3 | F(128) in [7.2, 8.6] | 0.8 | 7.808 ± 0.155 | held |
| D4 | (F(256) − F(128))/128 < 0.025 | 0.8 | 0.0178 ± 0.0033 | held |
| D5 | depth-one rate in [0.70, 0.82] at every horizon | 0.8 | 0.766, 0.767, 0.755, 0.788 | held |
| D6 | no bit beyond 0.6 L forced in any row | 0.9 | at L = 32, 27 of 4,000 rows (deepest 24 > 19.2); none at 64, 128, 256 | **failed** |
| D7 | report how many 256-tick rows finished within two hours | | 160 of 160 | |

17 of 19 held; the stated confidences add up to 16.2, so they were about right. C1 failed because at small t the best
single source can beat the all-sources bound, as it does at ticks 2, 4, 5, 7, 8, 9 and 11: clustered arrivals cost the
Cauchy–Schwarz step. D6 failed because I set it from small development samples. At 32 ticks the record's spread, about
5.4 cells, is a sixth of the horizon, and 0.7% of rows force a bit beyond 0.6L.

**Corrections to K136.** K136 said the touched share "falls like 0.5/√t" and that "first arrivals alone sum to order
√L". The first holds only to about tick 12. Run B shows P(D ≥ 1)·√n rising to 0.85 by tick 2,048, a local decay like
n^−0.35, so the cap alone does not limit the certificates to order √L; the certificates measured do sum like √L. K136
also credited the healing frontier to Quint, and its addendum 1 credited the whole module to the record's W2 work. The
frontier and `front_ge` are the W2 work; `recruitCount` and `K_eq_sub_one_add_recruitCount`, which `HealingRecord`
also uses, are G.P.J.W. Quint and Gemini's extension.

## Files

| file | what it is |
|---|---|
| `HealingRecord.lean`, `ArrivalMultiplicity.lean` | the two Lean modules (core v4.35.0, axioms `propext`, `Classical.choice`, `Quot.sound`) |
| `check.py` | rebuilds both on the kit and the S44 sources and audits the five headlines |
| `healing_check.cpp` | run A: record against frontier, bit-sliced |
| `fa_mult.cpp` | run B: first-arrival multiplicity, sampled |
| `arrival_certificates.py` | run C: every certificate, exact over all cones |
| `forced_sat.py`, `aggregate_forced.py` | run D: forced eastern bits by SAT, and their summary |
| `forced_profile.py` | depth bands and local growth of run D (after the registration) |
| `draw_frontier.py`, `draw_bounds.py` | the two pictures |
| `results/healing-8192.tsv` | run A by tick |
| `results/mult-2048.tsv` | run B by tick |
| `results/certificates.tsv` | run C, ticks 1 to 12 (ticks 1 to 10, K136's development rows, recompute identically with the frozen program) |
| `results/forced-*.txt` | run D, one line per row |
| `results/forced-summary.tsv`, `results/forced-profile.tsv`, `results/forced-bands.tsv` | run D summaries |
| `results/forced-small-L-check.tsv` | the sampled check against the exact means at L = 7, 8, 9 (after the registration) |
| `results/run-log.txt` | start and end times of the runs |

## Reproduction

    python3 check.py BUILD_DIR                          # Lean: build and audit the five headlines
    g++ -O3 -march=native -fopenmp -o healing_check healing_check.cpp && ./healing_check 8192 1024 136
    g++ -O3 -march=native -fopenmp -o fa_mult fa_mult.cpp && ./fa_mult 2048 512 136
    python3 arrival_certificates.py 12 11              # ticks 11 and 12; "10 1" gives ticks 1 to 10
    python3 forced_sat.py 32 4000 1361 stream           # likewise 64 2000 1362, 128 600 1363, 256 40 1364..1367
    python3 aggregate_forced.py results/forced-profile.tsv results/forced-*.txt
    python3 forced_profile.py ../intel/east-bits.tsv results/forced-*.txt
    python3 draw_frontier.py k136-frontier.png 1 48
    python3 draw_bounds.py k136-bounds.png results/certificates.tsv results/mult-2048.tsv \
        results/forced-summary.tsv results/healing-8192.tsv ../intel/east-bits.tsv ../results/levels26.tsv

The SAT runs need `python-sat`. Frozen SHA-256 values, as registered in K136:

| file | SHA-256 |
|---|---|
| healing_check.cpp | cd4a9aea72682ddc51e71cb07d5b7001c7d58b19e370218291e7f905cc3439ca |
| fa_mult.cpp | 8ebebee8bfb1612766efba583d4a99c508eba09513e6b3395bbca3a9cb3e692b |
| arrival_certificates.py | c1fe786303ea86870f138a5aaaa43e6549e03d24f2b59cacc69fa94e34ed1c6d |
| forced_sat.py | bc82a9aaf9f647572cd642cd28a954c55849681ea53e0f23bc639f54263756a2 |
| aggregate_forced.py | f17b014f8c403f3761105e8d93ae16776e24472a07faf3e47a7c810515fe33ff |
| check.py | 4b1600a85bb87c0daa4d07e66113c8b89267a280e7deb26f3c9bfd280422208e |
| HealingRecord.lean | 3516415e359afcac997b553e84207160adad065bcb6a86884c9da21d6b2e764f |
| ArrivalMultiplicity.lean | 04e1c29839204a105be5f93741f5316ceaf595db1867cbdf8fed3e786f7ef2b2 |

**Record searched.** Kit `Rule30HealingBound` (front_ge, recruitCount), `Rule30DistinctionHorizons`,
`Rule30ChiralConeCircuits`, `Rule30ConeNoiseStability`, `Rule30ConeCertificates`; S44's `FlipRecord`, `FirstHitLower`,
`OriginMean`; I440–I445 (adaptive selector, matching, the five-tick witness); K123 and I426 (activity identities); K83.B
(change of measure); S22 (hearing growth); GC2413 (half-line propagation, no limiting-speed theorem inferred); Wolfram
1986 Eq. (5.2)–(5.3); Grassberger's Table 6; Tisseur Theorem 5.1.
