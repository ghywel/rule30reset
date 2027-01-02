<!-- kit-commit: a2dbf4d 2027-01-02 -->
# The Rule 30 Prize kit, in one reading

*What is already proved, what is open, and how the open statements connect. Written from the kit at commit `a2dbf4d` (main, 2027-01-02),
the commit in the stamp line above, and kept in step with the kit's main by [KIT-UPDATE.md](KIT-UPDATE.md). One line
per catalogue row, with contributors, is in [KIT-INDEX.md](KIT-INDEX.md). Everything below is the kit's claim; check
the Lean source before building on it.*

The kit is [WolframInstitute/Rule30PrizeKit](https://github.com/WolframInstitute/Rule30PrizeKit): Lean 4.35.0 with
Mathlib `v4.35.0`, 1,341 modules under `lean/Ruliology/` (314 under `Rule30Certificates/`) and 123 under `equivalents/Rule30Equivalents/`. Every theorem
uses only `propext`, `Classical.choice` and `Quot.sound`. At 12:38 UTC on 2 January the portal held 803 entries, 800 of them Lean Verified. Its verifier was pinned at `5fb5915`.

## 1. The problems

```lean
def rule (a b c : Bool) : Bool := xor a (b || c)
def cell : Nat → Int → Bool                       -- single black cell at 0, time 0
  | 0, p => decide (p = 0)
  | t + 1, p => rule (cell t (p - 1)) (cell t p) (cell t (p + 1))
def EventuallyPeriodic (f : Nat → Bool) : Prop := ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → f (t + P) = f t
def center (t : Nat) : Bool := cell t 0
def Problem1 : Prop := ¬ EventuallyPeriodic center
def Problem2 : Prop := ∀ k : Nat, 0 < k → ∃ N, ∀ n, N ≤ n → k * (2 * (blackCount n : Int) - n).natAbs ≤ n
-- Problem 3 (Rule30Problem3): no one-tape Turing machine reading n's binary digits, least significant first,
-- computes center n in time O(n). Problem3 ⇒ Problem3Verbal (o(n)) ⇒ Problem3Robust (n^o(1)) ⇒ Problem1.
```

All three are open. Every result in the kit is partial.

## 2. Where each case stands

| Case | Status |
|---|---|
| Period 1 | **Proved** for every column, and for every configuration with a leftmost black cell. |
| Small periods | **Proved:** no eventual period P ≤ 4096 with transient ≤ 8192 (`Rule30Window`); any eventual period has T + P ≥ 16359 (`Rule30FactorWindow`). |
| Period 2 | Reduced to statements about the zero-boundary left half (Q01 and weaker forms, §3). All **open**. Q01 is proved for every start of width ≤ 52. At width 52 the least uniform even death bound is 96. The right-half dichotomy holds for a right half with at most one black cell (`Rule30PeriodTwoSingleCell`). |
| Least period 3 | Reduced to the two **open** finite-left statements Left001 and Left011. Ordered tables at −4,−5 characterise both clocks (`Rule30WesternObserver`). Finite right halves enter the 14-cell traps. AbsorptionT t001 is **false**. The ether-and-wall route is closed: the 12 × 3 ether has no wall of any width. |
| Least period 4 | Reduced to Absorption, and to the weaker Lock, for each of 0001, 0011, 0111. Both **open**. Rotation of the driver preserves Lock, so the three account for all twelve primitive rotations (`Rule30LockRotation`). The pure ether lies in no trap of width ≤ 20; single-cell and high-support absorption are proved for all three words (`Rule30EtherSingleCell` for 0001, `Rule30EtherSingleCellWords` for 0011 and 0111). |
| Longer periods | **Open.** Excluded families include 1 0^q for q = 7 or q ≥ 9 (§5). |
| Problem 2 | **Open.** Many equivalent forms and sufficient conditions (§6); unconditional density bounds are weak (§5). |
| Problem 3 | **Open.** Unconditionally, every machine computing the centre takes at least k + 1 steps infinitely often, for each k ≤ 13 (`Rule30Problem3Bounds`). |

## 3. The web of open statements

Arrows are proved implications; a statement inside one box is proved equivalent to the others in it. Every box is
open unless marked.

```mermaid
graph TD
  UBE["UBE: every finite left start driven by a periodic word with a black phase escapes"] --> Q01
  UBE --> U3["UBEAt 3 ⇔ Q001 ∧ C3w0 w011"]
  BWH["BWH ⇔ RW ⇔ exact-width death bounds"] --> Q01
  Q01["Q01 ⇔ every natural Y reaches an even number under G ⇔ no Theta f is finite ⇔ mortality ⇔ repeat budget ⇔ QP 2 ⇔ UBEAt 2"]
  Q01 --> SEP["SEP ⇔ QN ⇔ LR1 ⇔ constant-tail separator ⇔ orbit separator"]
  Q01 --> Q01Gap["Q01Gap ⇔ MassDiverges ⇔ FiniteSeedsTerminate ⇔ all reachable odd ground resets crash ⇔ stepwise active-weight gain"]
  SEP --> Q01Gap
  Q01Gap --> Q01GW["Q01GapWords ⇔ Q01TwoWords"]
  Q01GW --> Q01GC["Q01GapCore ⇔ Q01TwoCore ⇔ TwoCoreThetaUnbounded"]
  Q01GC --> CQ01E["CQ01Empty ⇔ the integer condition with right start 0"]
  Q01Gap --> GL["Q01GapLift W, each W ≥ 16; W gives every wider W′"] --> GLC["Q01GapLiftCore W"] --> CQ01E
  Q01GC --> GLC
  MDL["MassDivergesLift W"] --> GL
  MDL --> MDLC["MassDivergesLiftCore W"] --> GLC
  SEP --> CQ01E
  Q01 --> CQ01["CQ01 ⇔ no finite configuration has an eventually 2-periodic centre ⇔ Psi R infinite for every finite R ⇔ coupled integer condition"]
  RDQ["RD ∧ Q01Gap, or RD ∧ Q01GapWords"] --> CQ01
  CQ01 --> NP2["no eventual period 2"]
  Q01 --> NSG["NoSeedGE2 ⇔ uniform GE2 mass bound by weight"] --> NP2
  NSG --> NSF["NoSeedGE2FamilyWords"] --> NP2
  LATE["Late western quartets or violation of the legal word bound after every cutoff"] --> NP2
  NSG --> Q01Gap
  Q01 --> NS01["NoSeed p01 (ladder bounds suffice)"] --> NP2
  CS["Sharp G mass conjecture S (refuted)"] -. "former sufficient condition" .-> NP2
  SEP --> NP2
  BWH --> NP2
  UBE --> P1["Problem 1"]
  GOW["For fixed d ≥ 2 the cyclic Gowers bound fails for every proposed period and transient at some admissible length"] --> P1
  COF["Cofinal anchored uniqueness or renewable eastern recovery or unbounded white-cut valuations"] --> P1
  CM["CQ ω"] <--> SHELL["Unbounded minimum coupled mass ⇔ forced outer shell for every inner radius"]
  RP["Coprime short-clock western return lags after every cutoff"] --> SHORT["No centre clock of least period 2 to 8"]
  EP["Simultaneous eastern returns across five starts for every stride"] --> P1
  REF["Unbounded visible departures or arbitrarily large visible batches"] --> P1
  P1 <--> RANK["Unbounded dyadic centre-window rank"]
  RICH["Left richness: under every T and P some width 2n shows more than T + P·2^(n+1) different left words"] --> P1
  CENSUS["Disjoint terminal pairs at mean density ≥ 1/7 at unbounded widths"] --> ENT["Positive centre-word entropy"] --> P1
  EIGHT["Disjoint terminal pairs at mean density ≥ 1/8 at unbounded widths"] --> P1
  SIX["Mortality in the sixteen-suffix band test at arbitrarily large widths of both parities"] <--> Q01
  EAST["Unbounded eastern white-run surplus ⇔ unbounded constant runs at any fixed site"] --> P1
  RUN["RunGapTarget on periodic white runs"] --> P1
  P1 <--> EXIT["ExitBound ⇔ FrozenEastTarget ⇔ ExitBoundCore"]
  P1 <--> MIR["Two-sided XOR mirror escape for all P ≥ 2"]
  P1 <--> RS["Every centre tail has a right-special word of every length"]
  BGEN["Generator b alone has no eventually periodic readout on unbounded orbits"] <--> FCR["FinConfRows"] --> P1
  PF["Seven-cell or quad read scales"] --> P1
  F["Same-phase western forks for every N, or unbounded first witness-free delay"] --> P1
  GAPS["Late gaps or late echoes"] --> FEAS["Late feasibility"] --> SURV["Late survival"]
  SURV --> BOTH["Together with failure of every sufficiently late restart"] --> P1
  HD["Eventually H(w+4) ≥ 2H(w)"] --> H["Unbounded H(w)(53/63)^w ⇔ unbounded Z11(w)(53/63)^w"] --> P1
  TR["Tail rigidity"] --> SR["Self rigidity"] --> P1
  EXP["Exponential circuit lower bounds infinitely often"] --> ROB
  SUP["Superlinear circuit lower bounds"] --> INF
  ROB["Problem3Robust"] --> ALLK["Infinite b-kernel for each b ≥ 2"] --> INF["The centre has infinitely many distinct 2-kernel sequences"] --> P1
  DL["DL = DLFrom 5: a reset in the first stretch at every tick of each first loss"] --> DL1
  DL1["DLMinusOne = DLMinusOneFrom 5: every tick has a reset in one of the two stretches at each first clock loss"] --> LI["LInfinity: every tick has resets at arbitrarily large depths"]
  GRS["Every reference driver for a legal gate future has arbitrarily deep synchronizing segments"] --> GCL["All finite inverse stacks for these futures close uniformly over initial registers"]
  CAP --> LINE["Every k on the line for rows with a leftmost black cell"]
  ROW["Rowland finite-point conjecture"] <--> DY["Right-edge all-ones certificates at unbounded dyadic scales"]
  LI --> CAP["CAP: the worst-phase one-layer reset capacity K1 of the edge band is unbounded"] --> EVK["every-k inverse ticks at the wall, from age W(k) − 1 + 2^W(k)"]
```

**Period 2, in words.**
- `Rule30PeriodTwo`, `Rule30PeriodTwoCoupled`: Q01 ⇒ CQ01 ⇒ no eventual period 2. `Rule30ZeroBoundary`: Q01 ⇔ the
  Theta form ⇔ the integer form ⇔ bounded and staged forms. Quint and Gemini give integer and mod-4 forms of CQ01
  and its empty-right case in `Rule30PeriodTwoSideways`. `Rule30FrontierChart`: Q01 ⇔ mortality ⇔ repeat budget.
- `Rule30SeparatorQ01`: Q01 ⇔ SEP ∧ the case of free bits with two adjacent whites; SEP ⇒ Q01Gap, SEP ⇒ CQ01Empty;
  BWH ⇒ Q01. `Rule30WedgeBridge`: BWH ⇔ RW. `Rule30SEPToPeriodTwo`: SEP, RW, BWH each exclude a period-2 centre trace on
  finite rows. Open: whether SEP ⇒ Q01, or Q01 ⇒ RW.
- `Rule30GateTrap`: Q01 ⇒ Q01Gap ⇒ CQ01Empty (black cells of u ∅ come 3 or 5 double steps apart after step 146).
  `Rule30GateTrapWords`, `Rule30GateTrapLift`: Q01Gap ⇒ Q01GapWords ⇒ Q01GapCore ⇒ CQ01Empty; the gap words 333, 3353,
  3533, 3553, 5533 and 3535353 are excluded after trap entry. On the graph these five exclusions are complete for 3/5 gaps (Quint and Gemini, 75-state observer). This counts graph paths with free exterior inputs. `Rule30TrappedRuns` excludes four closed runs of four 5-gaps from delay two exactly at ladder widths W ≥ 45 (among W ≥ 16), and five runs from entry there. `Rule30GateTrapLadder`, `Rule30GateTrapLadderCore`: a lift
  path of width W is a run of W-column windows from the trap under the double step with free exterior inputs, and
  Q01GapLift W says no finite constrained start is eventually read by one. For 16 ≤ W ≤ W′, Q01Gap ⇒ Q01GapLift W ⇒
  Q01GapLift W′ ⇒ Q01GapLiftCore W′ ⇒ CQ01Empty; Q01TwoCore ⇒ Q01GapLiftCore W; MassDivergesLift W ⇒ Q01GapLift W, and
  MassDivergesLift W ⇒ MassDivergesLiftCore W ⇒ Q01GapLiftCore W. At W ≥ 16 the open right-half trap-or-periodic dichotomy and Q01GapLift W imply CQ01; core mass divergence may restrict seeds to y < 2^H at horizon H. All are open. `Rule30ZeroCoastBridge`: MassDiverges ⇔ Q01Gap, and the seeds surviving the gap language to horizon H number N(H)
  with N(H + 10) = N(H + 4) + N(H) exactly. Q01Gap is also equivalent to eventual termination of the forced zero-bit continuation from every surviving prefix (`q01Gap_and_massDiverges_iff_survivingSeeds_void_crash`); it suffices to check macro-step termination at every reachable odd-horizon age-zero reset (`q01Gap_and_massDiverges_iff_reset_iterVoidMacro_crash`). Equivalently, survivor popcount bounds the horizon (`massDiverges_and_q01Gap_iff_survivingSeeds_konig`), or from every horizon some finite step raises every survivor's active weight by at least one (`q01Gap_and_massDiverges_iff_stepwise_wtH_increment`); one uniform crash lookahead would prove Q01Gap (`void_schedule_telescoping_weight_bound_and_q01Gap_iff`).
- `Rule30PeriodTwoWidth13`: under an alternating centre the left trace lies in GE2; Q01 ⇒ NoSeedGE2 ⇒ no period 2;
  RD ∧ Q01Gap ⇒ CQ01. `Rule30ZeroCoastBridge` embeds the gap language in GE2, so NoSeedGE2 ⇒ MassDiverges ⇔ Q01Gap. `Rule30PeriodTwoMass`: a positive linear G mass floor suffices. Galindo refutes the proposed sharp floor (§4). `Rule30PeriodTwoLadder`: the mean
  ladder law is an exact fair-coin count; geometric ladder bounds ⇒ NoSeed p01. `Rule30PeriodTwoNoFloor`: no uniform
  floor H ≤ qA + d with q < 14 (**refuted** by eternal periodic rows).
  The two crystal truncations survive n to n+12 and n to n+23 ticks respectively
  (`Rule30CrystalTruncationAndPatternFloors`). For arbitrary drivers trace inversion still
  preserves the first disagreement and finite-seed exclusion is equivalent to weight escape
  (`Rule30DrivenLeftWeightEscape`).
- Woś's refinements of the 23-word gap language (`Rule30PeriodTwoQuintupleExclusions`, `Rule30PeriodTwoPure35Exclusions`,
  `Rule30PeriodTwoGE6Exclusions`): NoSeedGE2TwentyThreeWords ⇒ NoSeedGE2Pure35Refined and ⇒ NoSeedGE2ThirtyWords, each
  ⇒ no eventual period 2, as do their mass floors and ConjS4 forms; all **open**. No right half reads a periodic `[3,5]`
  gate5 trace (`not_periodic_gate5_of_pos`), and preperiodic gate walls have no finite seed (`Rule30PeriodTwoPreperiodicWalls`).
- `Rule30PeriodTwoGapFamilies` strengthens the thirty-word filter by two infinite families, strictly.
  Every sufficiently late alternating trace passes. Excluding finite seeds even for this smaller language
  would exclude period two. For local prefix tests such as GE2, pointwise escape is equivalent to uniform
  escape at each bounded weight (`Rule30SparseEscape`).
- `Rule30ZeroBoundaryPeriodLanes`: QP P generalises Q01 (QP 2 ⇔ Q01, QP 3 ⇔ Q001); QP P excludes (0^(P−1) 1)^∞, and every
  period-P word with a black and no two adjacent blacks (`Rule30IsolatedBlackQP`);
  P ∣ Q and QP Q ⇒ QP P; QP 4 ⇒ Q01 ∧ C3 w0001.
- During centre alternation, returns of the word 0101001 at sites −4 through +2 take a multiple of four ticks, six
  ticks, or ten ticks. A gap ≥ 12 forces the next gap to be six, and ten forces four, if alternation continues.
  At a black pulse from the second white sample, sites 2 and 5 determine the next gap (4, 2, 5 or 3). A wrong forecast
  detects a clock break before its endpoint. Inside the gate trap, site 5 alone gives the next pulse gap, and the
  packed even row is 4 modulo 8 at a pulse (Quint and Gemini's extension of `Rule30GatePulseReturn`).
  48 clean gate readings, or 47 after a white sample,
  certify the 829-window trap, and both are least for a uniform test (`Rule30GateObserver`); so RD is a statement about the gate alone.
  Every right half beside an alternating column is in a closed set of 777 twelve-cell windows from white sample 35, sharply; from there two
  successive gaps after a kick are one of nine pairs, and no right half kicks once in four for ever (`Rule30UniformEntry`,
  `Rule30AlternatingArrivals`). If the centre alternates, Lowry's net, shell and odd kicks are aperiodic on each phase.
  An alternating singleton tail has arbitrarily late returns in both white phases modulo four (`Rule30EventReturns`).

**Consequences on the actual eastern slice.** Under period two or least period four the singleton
must avoid every aligned rung of its corresponding lock tower at every depth
(`Rule30SingletonTowerAvoidance`). Period three would force an aperiodic phase at +2.
Aligned 0011 forces one at +2 phase 3. Aligned 0001 forces one at +2 phase 0 and +3 phase 3
(`Rule30XorBoundaryBasinCollapse`). For period three, emptiness of the core left by repeatedly
removing vertices with no incoming or no outgoing edge descends from depth D to positive depths
below it on each skeleton (`Rule30PeriodThreeBiPeelDescent`).

For any fixed stack of inverse ticks, a synchronizing segment makes all four possible input states agree.
If each reference driver has such segments arbitrarily deep, one common depth works for all competing initial
registers (`Rule30InverseCascade`). The hypothesis remains open for arbitrary legal gate futures.

For Q01, `Rule30CarryClustersAndDualTowerQ01` gives an even iterate by step r on odd x with
v₂(9x²−1)=2r+1, r≥1, from a 3-sparse cluster identity.

**Period 3**. Quint and Gemini identify period-three universal black-phase escape with Q001 ∧ C3w0(011). The 011 prefix law admits exactly 2^n of 8^n rows.

For the singleton (`Rule30EtherThreeLeft`, `Rule30EtherThreeSkeleton`, `Rule30PeriodThreeLanguage`). Q001 ∧ C3w(011) ⇒ no
eventual period 3; C3w(001) ∧ C3w(011) ⇒ no period 3; C3w(001) ⇒ C3s001 ⇒ not eventually 001; C3w(011) ⇒ C3r011;
C3g001 ⇒ Left001 and C3r011 ⇒ Left011. Four equal readings arbitrarily late at −2 exclude period 3. So do arbitrarily late length-3n windows at −2 escaping the ±2 count bound for each target, n and 2n (`Rule30WestTripleWeight`). At −6, recurrence of one five-reading word forbidden by each clock suffices. The 001 and 011 lists have nine and sixteen words, with 10101 in both (`Rule30WestSixReading`). The centre is eventually 011 ⇔ the count n − 3C + 6A at site −2 is bounded above (`Rule30OneThirdClock`). C3s001 ⇒ C3g001Sharp ⇒ not eventually 001 (`Rule30EtherThreeGateLanguage`). Left001 ∧ Left011 ⇒ no eventual period 3 (`Rule30PeriodThreeEntry`).
The left statements restrict the free-phase readings by the corresponding complementary gate words. AbsorptionT t001 is **false** (`Rule30EtherThreeNotAbsorption`: a period-15 trap apart
from t001 holds a right half for ever), so 001 needs a weaker entry statement. GateEntry ⇒ GatePeriodic ⇒ not eventually
001 (`Rule30EtherThreeGate`; both open; the form for 001 of Lock, on the second white tick of each 001).

For 011 the coupled singleton enters the trap at aligned lengths ≥T+461
(`Rule30PeriodThreeCoupledEntry`). The coupled gap test excludes all starts of weight ≤24
at horizon 76 and ≤6 clusters at 132 (`Rule30PeriodThreeCoupledArithmetic`).

**Period 4** (`Rule30Ether`, `Rule30PeriodFourSkeleton`). Absorption w ⇒ Lock w ⇒ not eventually w, for w = 0001,
0011, 0111; the three Locks ⇒ no least period 4. C3 ⇒ (period 4 ⇒ period 2). Problem2 ⇒ not eventually 0001 or 0111,
and no odd eventual period. Q01 ⇒ C3 w0001 ⇒ no eventual 0001, by reducing the obstruction to nested alternating streams (`Rule30SparseCut`). The finite left half is necessary (`Rule30EtherWallWitness`).

**Sufficient for Problem 1, from the restarted left half and the horizontal words** (24 and 25 November): unbounded finite first-failure times
(`Rule30MarkedGaps`); matches of every length by centre-driven restarts (`Rule30RestartVisibility`); horizontal words of width w beyond A(39/32)^w
for every A (`Rule30HorizontalDiversityBounds`), which follows from mean disjoint-pair density at least 1/7
at unbounded terminal widths (`Rule30TerminalHearing`). This last hypothesis forces exponential centre-word growth at every length
(`Rule30PhaseCensus`). A seven-cell channel with eight lookahead bits gives a 24(63/53)^w cap and makes density 1/8 sufficient for Problem 1 (`Rule30SevenCellChannel`). Unbounded eastern white-run surplus L−j is equivalent to unbounded constant runs at any fixed site. On the singleton it would make every column aperiodic (`Rule30EasternRuns`). Occurrence on the seed is open.
The `Rule30FastBand` equivalence tests Q01 on candidate bands with sixteen inner suffixes at arbitrarily large widths of each parity.

**Inverse ticks at the wall** (`Rule30EveryKStatement`, `Rule30EveryKCascade`, `Rule30EveryKInverse`). CAP ⇒ for
every k, every k-tick predecessor of an aged nonzero finite row is finite with its edge exactly k inside, and every
cell-1 history occurs, from age W(k) − 1 + 2^W(k), where W(k) is the least width of capacity k
(`conditional_every_k`). Any proved settling age works. Quint and Gemini reduce K1 to the universal 16-phase value for all widths 1 through 53,208 (`K1_eq_universalK1_of_le_53208`). CAP is open.
The target holds at k = age = 0 and persists as age increases. Positive multiples of a cycle period give the same schedule and phase capacity. The target needs age at least 2k (`Rule30ZeroCoastBridge`).
On every pointed recurrent strip, let a reset be a closed run 0 1^(3m+1) 0. If every tick has a reset between the
white wheel at each first clock loss and the white wheel after next (`DLMinusOne`), every tick has arbitrarily deep
resets (`LInfinity`). Compactness then gives CAP (`Rule30RelaxedWindows`, `Rule30ResetCompactness`). The two-stretch
hypothesis follows from the open single-stretch condition DL (`dlMinusOne_of_dl`). Quint and Gemini close all first losses at exponents 0 through 4, a total of 65,814 anti-periodic drivers (Rule30DoublingLanes). For every exponent e the first loss has its next white at least 5, 21, 23 wheels on (e ≥ 0, 1, 2), and nine whites or eight blacks force a catch (`Rule30FirstLossBounds`). Both hypotheses reduce to exponents at least 5, or periods at least 64. On the whole line, if w>0 and k≤K1(w), every k-tick predecessor of a row
with a leftmost black cell has its edge k sites inside from age 2^w (`Rule30EveryKLine`). The least ages for
one and two ticks are 8 and 24 on the line (`Rule30TwoSidedInverse`). Beside any prescribed wall they are 8
and 24 for starts at least two sites away, and 9 and 25 for an adjacent start (`Rule30DrivenLeftInverse`).
The upper bounds allow arbitrary inverse wall bits, and the sharpness examples use the prescribed wall bits.
For every k, depth two at T ≥ 2 decides both start classes, at T and T+1. Ages for all k would force unique parents for recurrent black-edged rows (`Rule30DrivenLeftDepthTwo`, `Rule30DrivenParentBand`). Quint and Gemini prove the sharp three-inverse-tick ages 31 and 32, and the `ExactAt` to `TargetAt` bridge.

**Other routes to Problem 1.**
- Arbitrarily late, arbitrarily long returns every four ticks to the four-bit eastern prefix
  of value 11 (decimal) imply Problem 1. The general observer criterion requires a safe
  invariant for each return block (`Rule30East11Recurrence`). Existence of the returns is open.
- For an eventually periodic centre, refine to a white phase with site −1 fixed one tick later. Problem 1 is
  equivalent to eventual periodicity of the exit signal, or of site +1, on every such phase.
  Only two cases remain, when the following tick is black or when it is white and its site −1
  differs from the centre one tick later. It also suffices to prove that at returns of each r-tick
  white centre run, the indicator of r white sites immediately east is eventually periodic (`Rule30WhitePhaseComplexity`,
  `Rule30ExitPhase`). These targets remain open.
- Under a centre period, late survival of white restarts means some phase never fails.
  Late western gaps or echoes imply survival via feasibility. Combine with eventual failure of
  every restart for Problem 1 (`Rule30GapAndEchoBridges`).
- For horizontal vocabulary H(w) from the centre west, eventual doubling every four cells suffices.
  Growth beyond all multiples of (63/53)^w is equivalent to that of the prefix-11 increments Z11
  (`Rule30DrivenSevenCell`, `Rule30TransitionVocabulary`). The unconditional bound 85w≤72H(w)+C
  holds at arbitrarily large widths (`Rule30VariableBands`).
- Unbounded visible departures from one western reference or arbitrarily large pairwise visibly split
  batches imply Problem 1 (`Rule30WesternReferences`). Under alternation from T, after T+70 every prefix of
  length ≥14 admits at most 16 six-bit extensions. A seventeenth forces a forbidden quartet. Recording
  phase and white-time eastern readings bounds the number of length-n western words by
  (2·277332/27918)·1.303^⌈n/2⌉ (`Rule30WesternForkBudget`, `Rule30WesternGrowthBudget`,
  `Rule30WesternGateBudget`, `Rule30WesternLegalBudget`). Counting infinite right halves from T gives
  242000000·1.0968^⌈n/2⌉. Eventual doubling every 15 cells or terminal pair density 1/30 at unbounded widths
  rules out period two. Both hypotheses are open (`Rule30GateCover`, `Rule30WesternGateCount`).
- Problem 1 ⇔ for every w, arbitrarily large dyadic H give binary rank > w for the centre windows of
  length 2H starting at H through H+2^w (`Rule30DyadicSeparation`). Under a period, arbitrarily long
  western-neighbour returns correspond to a last lag error in a two-sided late seed limit (`Rule30ClockEntry`).
- Reports from sites −2, −1 and +1 detect the exact onset of period p>0. Each window from s onward must
  fit some p-periodic trial of its own. The sharp lengths are one for p=1, p+1 for larger odd p and p+2
  for even p unless the centre is eventually white. On the seed, Problem 1 holds exactly when every p has
  arbitrarily late failing windows of p+2 reports (`Rule30OnsetReports`).
- For the seed, sample m times at stride p>0 and compare the counts from five consecutive starts.
  If one centre word a10b recurs at all m samples from the first start, the range is ≥m/8 for site +1
  or for the OR of +2 and +3. Under period p every late p-block contains a first start working for all m>0.
  Thus Problem 1 follows if for every p there are arbitrarily late p-blocks where each first start admits
  some m>0 giving both ranges <m/8. This remains open (`Rule30EasternPhases`).
- For fixed d ≥ 2, the order-d cyclic Gowers sum of any spin sequence periodic after T obeys a lower
  bound at every N > 2T. A violation at some such N for every candidate (P,T) rules out eventual
  periodicity of the centre (`Rule30PeriodicGowersLowerBounds`).
- Same-phase western forks at every scale, or unbounded first witness-free delay, suffice
  (`Rule30SamePhaseFork`, `Rule30FirstWitnessDelay`). Seven-cell or quad read scales also suffice (`Rule30PeriodicClockFork`).
- For every tail start and shift P ≥ 2, compare the single-seed diagram with its P-tick translate. Problem 1 is equivalent to an initial centre mismatch or a later failure of the mirror rule: at a black centre the left neighbour must match, and at a white centre the two neighbour differences must agree (`problem1_iff_two_sided_xor_mirror_escape`).
- The coupled family (`Rule30Coupled`): CQ ω ⇔ no finite configuration has centre ω; CQ ω for every periodic ω with
  a black cell ⇒ Problem 1, with reductions to half-balanced even periods under Problem 2.
- Observability (`Rule30TraceEdge`, `Rule30DividedDifference`): ObserverCriterion ⇒ EdgeObservable ⇒ Problem 1;
  Problem 1 ⇔ SeedTraceShiftFree. Edge recovery from finite trace windows fails (`Rule30TraceAmbiguity`).
- The left edge (`Rule30AperiodicBand`): an aperiodic band from column 0 at every depth ⇒ Problem 1; bands are proved
  to depth 87,868 for long periods.
- Density along progressions (`Rule30LeftAntiPeriod`): half density along dyadic progressions ⇒ Problem 1; Problem 2 ⇒
  no odd eventual period.
- Words (`Rule30StripCertificates`): Problem 1 ⇔ no finite word is an eventual tail.
- The cancellation race (`Rule30CancellationRace`): rows t and t + p of the seed differ west of 0, and the nearest
  difference marches to the centre at unit speed. Problem 1 ⇔ the computable map from one cancellation to the next
  terminates for every start t and lag p > 0 (`problem1_iff_cancellation_race_terminates`). Problems 1 and 2 hold for
  the seed exactly when they hold for its anti-centre twin, whose centre is the seed's complemented from tick 1
  (`Rule30NullStokesAndTwins`).
- Linear complexity (`Rule30BerlekampMassey`, core Lean): Problem 1 ⇔ the centre's linear complexity is unbounded
  (`unbounded_linear_complexity_iff_problem1`). Problem 3's three hardness levels pass to the black-count parity and to
  site −1 (`Rule30TuringReductions`). Each tier also implies its corresponding hardness for at
  least one column in each adjacent pair k,k+1 with k≥0 (`Rule30SpacetimeColumnComplexity`).
- Counts (`Rule30SourceTransitions`): on the single seed, the centre is eventually period two ⇔ the error in
  2C ≤ n + 2A + 1 at site −1 stays bounded, for the counts C and A of §5.
- Problem 3 ⇒ Problem 1 (`Rule30Problem3`, `Rule30Problem3Bounds`); UBE ⇒ Problem 1 (`Rule30BlackPhaseEscape`); the
  frozen-boundary conjecture ⇒ Problem 1 (`equivalents/`). The readout conjecture on unbounded
  orbits of generator b alone is equivalent to FinConfRows, hence suffices for Problem 1
  (`FrozenBoundaryStripe`).

- `Rule30CoupledMass` gives both mass and outer-shell tests for CQ ω. Every finite window alone is realisable.
- `Rule30MaskedAnchors`, `Rule30RenewableEasternObservation` and `Rule30WhiteCutValuation` give separate sufficient
  hypotheses for Problem 1. They require cofinal windows under their own endpoint and observation assumptions.
- `Rule30WesternPhaseReturns` converts the western return hypothesis into an exclusion at periods 2 to 8.

With a leftmost black cell, a fixed-width test on a column's past that eventually decides its eastern neighbour at
every white tick implies that column is aperiodic (`Rule30DecidedNeighbor`). This condition is open at the centre.

A repeating column in a row with a leftmost black forces aperiodicity of every symmetric XOR at distance ≥4 if
its period is ≤9, and at distance ≥60 if its period is ≤13 (`Rule30ShortPeriodFolds`, `Rule30FarFolds`).
For 0111 this holds at every positive distance (`Rule30AllFolds`). The open C3 w0111 is exactly escape from
{4,17,21,24} modulo 32 for every white-wall integer orbit sampled every fourth tick (`Rule30PeriodFour0111WhiteWall`).

Comparing a row with its own period shift suffices for the rigidity route to Problem 1
(`Rule30TailRigidity`). For circuits the bounds must hold on the centre itself. Superlinear means
beating every linear gate budget infinitely often (`MachineToCircuit`).

## 4. Barriers: what cannot work

- **Limits of right-hand tests.** Each eventually periodic driver either forces the neighbour to repeat
  at white ticks for every right half or occurs as the sole repeating column of some full-line history
  (`Rule30RightHalfReach`). For every finite strip there are drivers with a free neighbour sample on
  every repeat (`Rule30EveryWidth`). Right-copy beyond site 14 can even destroy tail rigidity
  (`Rule30TailRigidityLimits`).

- **Same-period eastern answers.** Beside an alternating column no strip, however wide,
  can force the right neighbour at white ticks to repeat with that clock. The no-beat test
  is complete for lack of any such answer. For 10100 neither this obstruction nor strip
  settlement works. Longer answering periods remain possible (`Rule30NoBeat`, `Rule30NoBeatComplete`).
- **Fooling windows.** For every Boolean function, input-window fooling bounds have a
  list length times squared bit-length ceiling (`Rule30Problem3CrossingDiagrams`).

- Without a leftmost black cell, all columns can be aperiodic and omit both 111111 and 101001.
  Another example has each column omit at least one of four five-bit words (`Rule30SilentColumns`).

- At period nine even one fixed infinite strict west can serve two phases (`Rule30WesternPhaseAmbiguity`).
  A single input bit per tick cannot drive a finite-state decoder of every four-mirror report (`Rule30MirrorLowerBound`).
  Future pairs on a period-three skeleton can conceal the first free bit for every depth ≥15 (`Rule30PeriodThreeBlockObservables`).

- **Local tests.** Every choice of the 98-tick blocks in `Rule30PeriodTwoSwapBlocks` passes
  GE2FamilyWords at every horizon. Seed bits at 98n+6 are free, and changing only the first block
  preserves reconstruction from depth 70. Prescribing all these bits black rules out a finite seed.
  A Thue–Morse example passes 001 phase, word and window tests without finite realisation (`Rule30PhaseClock001`).
- **Adjacent pairs.** On nonempty finite seeds, genuine Boolean readings of adjacent pairs admit no fixed
  local predictor at lags 1–7, regardless of radius or drift. At lag k even k neighbours each way are
  insufficient. A singleton predictor would bound right-edge clock growth (`Rule30PairAncestry`,
  `Rule30PairCones`, `Rule30PairClocks`). See `Rule30SampledPairs` for elementary updates on progressions.
- **Uniform certificates.** No single positive-width ether lock table covers all exterior finite seeds
  (`Rule30EtherLockTower`). Neither finite-left branch of period three admits a strictly decreasing
  rank through a finite abstraction for blocks divisible by 15 (`Rule30PeriodThreeLeftBarriers`).
- **Compression.** Equal blocks of space and time of size >1 cannot emulate Rule 30 itself
  (`Rule30BlockRigidity`). Nonconstant exact local observations with a fixed resolving window and
  a closed evolution retain full spatial information rate (`Rule30OverlappingFactors`).
  Only Rule 30 and its colour conjugate Rule 135 occur as nonconstant elementary targets on all
  rows (`Rule30ElementaryFactors`). No minimal-span window of positive width, sampled with positive
  space and time strides on all rows, evolves affinely over an abelian group (`Rule30AffineFactors`).
  In the other direction, no group or affine automaton over a finite group has Rule 30 as a factor (`Rule30NoGroupCover`).
  For minimal-span Boolean observations of width w≥2 on all rows, right permutivity excludes
  any local update at positive lag. Bipermutivity excludes even a nonlocal update
  (`Rule30RightPermutiveFactors`). At unit stride and any positive lag k, left permutivity with
  a local update forces w=2t+1 and a shifted t-th iterate up to complement. Conversely each
  admits a radius-k update (`Rule30LeftPermutiveFactors`, `Rule30PermutiveFactors`).
  Minimal-span ANF degree-≤2 factors at any positive lag reduce to projections or one-step
  iterates up to complement (`Rule30QuadraticFactors`).
  On each nonempty finite seed, the only adjacent-bit readings
  with fixed local one-tick updates are constants, projections and their complements
  (`Rule30PairReadings`). The adjacent-black indicator defeats even time-dependent uniform
  fixed-radius updates arbitrarily deep inside the seed cone (`Rule30DeepPairProjection`).
  Every nonconstant exact unit-stride Boolean factor of width w at positive lag is onto.
  Each nonempty output word has exactly 2^(w−1) preimages at the corresponding input width
  (`Rule30FactorBalanceAndSurjectivity`). Patt involutions give cubic non-iterate factors at every
  positive lag. Minimal-span left-permutive factors have no even degree ≥4 (`Rule30CubicFactors`).
  The language of two adjacent columns over arbitrary rows is nonregular (`Rule30TwoColumnNotRegular`).
  Shadowing already fails on two columns. For d ≥ 2 a nondeterministic automaton recognizing
  d-column histories through length n needs at least ⌊n/11⌋+1 states (`Rule30NonShadowing`).
  At length L≥2 the two-column word count lies in [3·2^L−2,4^L), compared with (L+1)·2^L for rule 210.
  Strict separation from 210 for all L≥5 is conditional (`Rule30TwoColumnSpectrum`,
  `Rule30MaskedClasses`). No fixed sitewise background flips translate rule 210's defect
  evolution to rule 30's (`Rule30DefectClusterComparison`).
- **Coupled clocks.** `Rule30CoupledClockEntry` saves a logarithmic term in the entry deadlines for 0011, 001 and 011. For 0011, adjacent-depth pure future injectivity holds exactly through
  depth five (`Rule30XorBoundaryDefectSlabs`). For 0001 at positive depth d,
  two-sided tail injectivity holds exactly through depth eleven
  (`Rule30PeriodFourEtherCoreAndRelays`).
- **The sharp G mass floor fails.** Galindo constructs arbitrarily late G words with H = 7A + 9 and even H = 7A + 8. Any natural-coefficient G floor H ≤ qA + d needs q ≥ 7, with d ≥ 9 at slope seven. `Rule30MassCounterexamples`.
- **Irreducible controls for Q01.** Beside either eventually constant wall, every nonzero finite left start has column −1 word complexity p(n)−n → ∞ (`Rule30ConstantWallComplexity`). An irreducible radius-two automaton reproduces that dynamics on even depths and has immortal finite starts. An irreducible 2-adic control emits the same trace while surviving forever (`Rule30CABarriers`).
- **Settled left edge.** No spatially and temporally periodic full-line history can agree with a sufficiently old singleton left edge over the explicit interval in `Rule30EffectiveCyclicStrips`. Both the age and width depend on the tested periods.
  - **One reusable anchor.** A single black site shared by the edge and a spatially p-periodic history lets the match be
    undone any number of times, each step gaining two cells west for 4p east. For the seed, a doubly periodic match
    on [K,H] after n ticks of a black diagonal forces 2n−p<K (`Rule30ReusableWire`).
  - **Every driven edge.** The barrier holds for every positive finite left half with arbitrary forcing at its low
    bit, by a recurrent-strip argument with no explicit age. A repeated factor of the parity trace with matching
    drive at ages s<t and width w has w+D≤t for every D once w is large (`Rule30DrivenEdgeRepetition`). Tiled by
    bounded, balanced words, the trace's directive has more than n+K factors of length n, so it is not Sturmian
    (`Rule30RenewalClock`).
  - **Drive 010.** For a fixed positive width cap W, the language of head-trace prefixes grouped into
    triples is nonregular. A width-sound K-state nondeterministic presentation of m triples from a
    positive initial row with top bit k<W obeys 3m≤k+6(s+K) whenever 3s≥W (`Rule30DrivenStateSeparation`).
    When the head stays white at black drive ticks, a fixed block of initial bits is recoverable by
    a spatial scan with two preceding depth columns (`Rule30DiagonalCarryTransducer`).

- **Structure alone is not enough.** Rules 90, 150 and 210 satisfy every structural fact the arguments use, yet their
  centre columns are eventually constant (`Rule30Realization`). Rules 90 and 150 beside a wall have exact, sharp Q01
  deadlines (`Rule30WallDeadlines`). With a white wall in rule 210, a start of width ≤W makes depth 1
  white at some even tick ≤2W+2 (`Rule30Rule210DyadicForcing`). For planting depth L ≥ 1, the survivor count through time t at width ≤ W equals
  rule 30's plus one exactly when W ≥ 2L−1 and t ≥ 2⌈W/2⌉. It equals rule 30's elsewhere
  (`Rule30PlantedSurvivor`). Radius-2 left permutivity allows periodic columns (`Rule30RadiusTwoClock`).
  An alternating 90/150 hybrid has immortal finite rows (`Rule30HybridWall`). For rule 210 the empty left half
  sustains the imposed clock and every admissible left half evolves by rule 90. On the whole line, every finite
  start excludes an eventually alternating centre in either phase (`Rule30Rule210Clock`).
  Under rule 210 a row with leftmost black at 0 and black at 1 has a white column 0 from tick 1, whatever follows. So Jen's
  argument alone cannot show that a column repeats with probability 0 beside a random right half (`Rule30Rule210Coins`).
  Rule 30 at cells −1, 0, 1 with rule 90 elsewhere and a white left half permits the centre period 1536
  (`Rule30ThreeRepeats`). One fixed pair of special cells in a rule 90 world has unlimited periods (`Rule30SpecialBlock`).
  Even Rule 30 throughout any fixed window around the seed, a left-moving black edge and Jen together
  allow a periodic centre in an inhomogeneous world (`Rule30AnyWindow`, `Rule30JenFixedRules`).
  With free east and initially white west, Rule 150 at selected depths in a nonadjacent set S≥2
  suffices to put black centre ticks exactly at 0, 1 and twice S (`Rule30ThinSet`).
  A joint block in Rule 90 can simulate the seed, encode halting in eventual periodicity, or
  restate Problem 1 in 42 cells (`Rule30BlockComputer`, `Rule30BlockMachines`, `Rule30BlockWatcher`).
  The mixed 30/90 example has limiting lower and upper densities 2/3 and 5/6 (`Rule30MixedDensity`).
  For every T a start white east of the origin can match the singleton forever on every right ray of depth < T
  and alternate centrally from T. It need not have finite support. Rules 30, 120, 180 and 210 share a doubling
  law up to complementation, yet Rule 120 on seed 11 has a white centre from tick three
  (`Rule30QuadraticLeftAdditiveControls`).
- **Tiling 0001.** If free concatenations of two distinct N-bit words include this background,
  closure after any positive number of ticks on the same grid requires N to be a power of two
  (`Rule30EtherReturns`). Closure after exactly N ticks is impossible for N > 1. After a nonempty
  finite change, snapshots t and t+N (t,N ≥ 4) cannot share two width-N tiles even on separate grids
  (`Rule30EtherTiles`).
- **No ranking.** No ranking through a finite abstraction, no local ranking, no edge-DFA ranking proves Q01
  (`Rule30ZeroBoundaryBarriers`); no well-founded rank of width and a finite-monoid image (`Rule30RecognizableBarrier`);
  no additive ranking bounded below on late rows (`Rule30FreeMiddle`); no finite abstract ranking in the coupled frame
  (`Rule30PeriodTwoSideways`), nor inside the 3/5 gap clock: seeds that follow the period-5 gate 0 1^9 satisfy
  TwoCoreOK and the clock, and defeat every finite-abstraction ranking over ten-step blocks on both lift ladders at every W ≥ 16 (`Rule30GapBarrier`).
  Comparing column 1 at t and t−4, a birth means agreement becomes disagreement. No integer potential of both
  fixed-radius windows and t mod 4 can be nonincreasing and drop at each birth for all finite nonzero starts
  whose centre is black exactly at odd ticks from t−4 through t+1 (`Rule30LocalBirthPotential`). A potential
  specific to the singleton remains possible.
- **No conserved quantity.** At every positive iterate, an integer density conserved on all closed walks is a constant plus a shift
  coboundary (`Rule30IterateConservation`). The one-step parity version is `Rule30ProductParity`; an autonomous local observable is
  constant (`Rule30LocalFactor`).
- **Temporal differences.** For every positive lag the singleton difference rows admit no elementary rule valid at all sufficiently late ticks (`Rule30TemporalDifference`).
- **No linear chart.** Theta is affine only to depth 6; a linear chart of the constrained starts is the free-bit chart
  (`Rule30LinearCharts`); the cone tip is not affine (`Rule30ConeTip`).
- **The finite hypothesis matters.** A periodic left half can realise period-4 and alternating centres
  (`Rule30EtherWallWitness`); infinite rows can share an entire centre trace (`Rule30TraceMerge`,
  `Rule30FeedbackErasure`); InX rows with equal images need share no tail (`Rule30UnrestrictedClosing`).
- **Late observations.** Beside an alternating singleton centre, a one-in-five pattern of black right-neighbour
  readings on white ticks for n updates starting at age b≥31 requires 35n<27b+2478 in every phase (`Rule30LateObservation`).
  Under any proposed singleton centre period, matching future left windows and clock phase can hide the previous
  right bit. A reader recovering it on the singleton would prove Problem 1 (`Rule30PastSwap`).
  If the singleton centre eventually repeats, every fixed positive-depth lossless diagonal report
  for full histories remains aperiodic even with arbitrary labels at black and determined dates
  for eventual lookback ≤⌊log₂ t⌋+O(1) (`Rule30DiagonalReversal`). For period P from S and depth D≥1,
  a pair of complementary white-date records occurs at lag kP with 1≤k≤2^n where n counts white
  centre dates in [S,S+D−1) (`Rule30ReversalLags`).
- **Seven of the eight transitions.** For each neighbourhood b, some evolution from the seed inside the light cone obeys the other
  seven transitions and has at most 1466·3^k black cells by tick 2^k, so they cannot force faster growth (`Rule30AllEightBitsNecessity`).
- **Neighbouring columns do not settle Problem 2.** With the row fixed from any site eastwards, western cells can bias the centre
  for ever beside neighbours with bounded leads (`Rule30ColumnControl`).
- **Finite starts can share a growing centre window.** At h = 336q + 97, two starts supported on [−h,h] agree in
  columns 0 through 112q + 26 at every tick from 28 through h, then have opposite centre bits at h + 1. The entire
  right half at age h determines the start under the same support bound (`Rule30HalfAgeOrigin`).

- **Local observations.** On all finite starts, a finite-window layer updated from its own value and centre ticks
  0 through k already factors through centre ticks 0 through k−1 (`Rule30CenterLayer`). A local dissipation
  inequality holding on every bulk word is always equality (`Rule30DissipationBarrier`).
- **Alternating drive.** Free eastern strips permit both colours at the first site at all sufficiently late white
  phases from every start exactly up to width 18. Width 18 needs 72 pairs of ticks. Strip 6809 obstructs every
  width from 19 on (`Rule30FreeStripAmbiguity`).

## 5. Unconditional results with reach

- **Which starts could repeat?** For a fixed column at most (3·2^m+2)/7 nonwhite m-cell starts
  can repeat there. Among starts with k≥1 black cells the fraction is at most k/m. Among 1, 101,
  10101, … at most one centre can repeat (`Rule30StartsThreeSevenths`, `Rule30HalfOfStarts`,
  `Rule30AlternatingStarts`). None of these identifies a particular exception.

- **Word counts.** Fix the initial cells strictly west of the centre. At most 7(5/4)^n centre words of length n
  remain (`Rule30FixedLeftWords`). With both sides free at most 43(5235/2321)^n adjacent-column words occur
  (`Rule30TwoColumnEntropyEight`). In the seed, length-n records at −1 and +1 starting by 2n determine n+1
  centre readings (`Rule30NeighbourReadout`).
- **Diagram kernels.** In any base 2^v, v≥1, a finite diagram kernel forces the doubling depths eventually
  affine in 2^n on residue classes modulo a common P (`Rule30KernelDepthCeiling`). A finite kernel in any
  base ≥2 forces bounded ratios between successive eventually white left diagonals (`Rule30WhiteDiagonalGaps`).

- **Readers.** `Rule30Readiness`, `Rule30StripReader` and `Rule30GapReader` exclude
  passing run lists on every leftmost-black row with explicit deadlines. `Rule30WideRuns`
  permits arbitrary positive strip width. `Rule30PrefixTraps` and `Rule30TrapMixtures`
  exclude three entries followed by mixtures of 148 block families. Six visible-wall
  classes force unbounded factor excess (`Rule30VisibleWallConsequences`).
- **Period-three gates.** `Rule30PeriodThreeMultiCellCones` gives sharp white prefixes
  17/16/15 for 001 and 21/20/22 for 011 by phase, and uniform entry for at most K black
  cells in an explicit prefix. Column 1 gives exact late entry tests
  (`Rule30PeriodThreeGateObserver`). Beside 0111 all (2,2) ether prefixes with ≤10 extra
  bits and then zeros enter the wall by 484, sharp (`Rule30PeriodFour0111Preimages`).

- `Rule30StaggeredCascade` reads both centre parities through an invertible triangular change of
  coordinates. `Rule30CheckerboardNormalForm` gives finite padded rows with the same centre as the seed.
  `Rule30VacuumHistoryImages` transfers adjacent histories west across a constant terminal interval
  and bounds black-cell counts at white births.

- By start 2n there are at least ⌊6n/5⌋ distinct masked length-n words and as many joint words at −1,0
  (`Rule30MaskedPacking`, `Rule30OrbitWords`). Four joint mirror readings have ≥⌊6n/5⌋−69 by start 2n+69
  and leave at most three trimmed interiors (`Rule30MirrorRecovery`). After 12 startup dates, two adaptive readings
  recover all four with delay three (`Rule30TwoMirrors`). The XOR-driven half-line
  has no jointly periodic adjacent positive depths from a nonempty finite start even with arbitrary drive
  (`Rule30XorBoundaryLeftHalf`). For a periodic clock with leftmost black, a black run r<P ending in white
  satisfies both 21r<13P+75 and 67r<41P+272 (`Rule30WallPotential`). `Rule30LocalCenterRecovery` recovers
  interior centre bits when 11 is absent and starts of 00 are ≥38 apart. At distance three, six consecutive
  endpoint readings determine both final interior cells, sharply (`Rule30SixDates`).
- In any right-moving stream without eventually periodic spatial tails, at most (2n+16)/7 rows
  in any n dates eventually avoid both 010 and 011110. This holds outside countably many
  singleton 2-adic phases (`Rule30ResetDensity`).
- `Rule30FiniteStateTime` characterises finite-state right-edge time shifts on a cylinder by the signed
  integers. `Rule30WhiteDegree` relates degree L at all widths to Rowland’s first conjecture.
  A recursion minimizes Mahler degree among nonzero 2^e-periodic indicators supported
  inside a given nonempty set of residues. A window readout has period 2^m iff it is
  constant on components of the residue-word graph (`Rule30MahlerMinDegree`).
  `Rule30SubluminalRayComplexity` extends the hardness transfers to moving observers.

- **Coupled windows.** Even with arbitrary east, a leftmost black at −W and a P-periodic centre on
  [0,B) in complete blocks of ≥8 whites and 2 or 4 blacks force B+6 ≤ 7W+14P (`Rule30GrammarRunsCoupled`).
  A suffix [s,B) in complete black-then-white blocks, with white minima 16,13,18,14,15,14,16,16,16 for
  black lengths 1…8,≥9, gives B ≤ W+2s+14P (`Rule30GrammarCategoriesCoupled`).
  For 001, 0011 and 0001 the western white boundary gives eastern entry or pair restrictions
  (`Rule30PeriodThreeCoupled001`, `Rule30PeriodFourCoupled0011`, `Rule30PeriodFourCoupledEntry`).
  Isolated blacks can be erased from passing periodic restarts, while a fixed residue table cannot
  decide late double-pulse first returns (`Rule30PeriodicRestartFailure`, `Rule30DoublePulseWindows`).
- **Returns and delays.** Length-n failure-free prefixes with every black burst of length
  at least two number at most 113560·(259/200)^n (`Rule30ReturnCoalescenceAndGrowth`).
  For j≥3 the minimum bit count for white-return coalescence lies between (2j+5)/9 and
  2j+3 (`Rule30CoalescenceDivergence`). A tick-one match of the first 20+7k cells of
  `etherRow 3 0` forces the oddness pattern for gate samples i<24k+35 (`Rule30EtherDelaySlope`).
- **Western tails.** Three consecutive reset-free western tails force the first eventually constant
  or repeating 00111 up to phase. Two white left-moving rays 2m+1 apart force eventual periods ≤2^m
  between them (`Rule30RayEntropyAndDryCollapse`). On the full line, five consecutive reset-free
  generations leave two constant rows and the shifts of (00111)∞ (`Rule30NonSyncGenerations`).

- **Centre and its neighbour.** For any T and n≥1, one of the two signals supplies n+1 distinct length-n words
  within [T,2(T+n²+2n)], even with the eastern bit masked on black centre ticks (`Rule30LateNeighborFactors`).
  For starts with a leftmost black, one to four white dates per period give ceilings 9, 23, 47 and 82.
  `Rule30SparsePhase` bounds every white count recursively. Above its sparse threshold, the period is
  least and one white phase carries all western changes, sharpening `Rule30FivePairRelay`.
  Any singleton centre period p with R cyclic changes and K black dates satisfies
  p ≤ min(2^(76R+81), 2^(79K+81)) (`Rule30MarkedPeriods`). In every column of any row with a leftmost black cell,
  p ≤ (R+1)·2^(3R+30) (`Rule30SparseReturns`, sharpening `Rule30ColumnPeriods`), so p ≤ (2K+1)·2^(6K+30), and black runs have at most 17·11^R cells (`Rule30BlackRunLimit`). An eastern white run of length L at site j
  in that tail obeys log₂ p < 1560(j+p−L)+intercept (`Rule30EasternDeficits`).
- **White right halves.** If sites ≥0 first turn all white at tick m and site 0 has no consecutive
  blacks through m, the initial right half is one of 36 periodic words and m≤28. Independently,
  9k black ticks at site −1 force (01)^k immediately east at tick 9k (`Rule30ZeroMaskVacuumAncestry`).
- **Forcing words.** After 7⌈j/2⌉+2 black centre ticks, the next 2j+1 readings and the centred radius-j patch at
  their middle tick determine one another. For any initial row, the centre contains every finite word exactly
  when the rows visit every centred patch (`Rule30ForcingWords`). Radii 2m−1 and 2m share a sharp minimum
  K(m). K(1)=8 and K(m)=max(K(m−1), H(m)−2(m−1)) for m≥2, where H(m) is the least black drive time
  forcing m white-black pairs immediately east. One target per radius defeats every shorter prefix
  (`Rule30SharpPrefix`).
- **Eastern snapshots.** For fixed k,L each age progression contains a subprogression where sites
  1 through t−L determine the previous k centre bits against arbitrary histories (`Rule30EasternRecovery`).
- **West and east.** For a singleton west under any eastern drive, late joint p-periodicity of the centre
  and centre OR east on [a,b) forces b+3⌊log₂ a⌋<2a+C(p) (`Rule30DrivenLogWindow`). The coefficient rises to 14 in `Rule30DrivenClockWindow` from a ≥ 2^(2p+18). A Rule 90 east with
  eventually periodic initial tail makes every eastern column including the centre aperiodic
  (`Rule30HybridNinety`). On the true seed under centre period p≥2 the eastern lag mismatch count by
  age 2^k peaks above rk eventually for each positive rational r<3/2+1/(p+2) (`Rule30LagDiscrepancySix`).
  In each pair of distinct columns one has linear complexity >n/2 infinitely often after any finite
  chain of positive-lag differences (`Rule30WhitePhaseComplexity`). No two centre tails both have
  finite Newton support modulo respective coprime moduli >1 (`Rule30NewtonCoprime`). Fixing
  all initial sites ≤0 limits centre-word growth to ½ log₂(18545/10000) bits/tick (`Rule30EastChannelCapacity`).
- **Right tip.** Every moving singleton tip square of side 2^k contains at least 5·3^k/189 black cells
  (`Rule30ConePacking`). One western preparation preserving the centre through A lets the centre record
  through 2H identify every centre-to-tip replacement at each age ≤A with that strict west and white
  exterior, for H≥A a period of right diagonal A (`Rule30SingleProbe`). Pinning the entire singleton cone
  through n fixes the initial row on [−2n,2n] and conversely (`Rule30ClueBounds`).
- **Base −2.** On the singleton, read each row from the right edge as X and the left ends of
  its horizontal 101s as B. Then X(t+1)=3X(t)−2B(t). Every nine consecutive sites see a
  101 centre arbitrarily late. Every thirteen consecutive sites contain an aperiodic 101 indicator
  (`Rule30NegabinaryTripling`). On the singleton B is negative from tick 17. Every nonzero finite
  row eventually more than triples its absolute reading each tick (`Rule30NegabinarySignDomination`).
  The tripling identity splits at the centre. For nonzero finite rows at least one of t,t+1
  satisfies 20·abs(X)≤11·abs(2B) for t≥3. A finite western extension realizes arbitrary
  (X₀,B₀,B₁) modulo 3^k for k≥1 (`Rule30NegabinaryCenterSplit`). Whole 101 maps at ticks 0–5 expose one changed cell and at 0–8
  fix the row, both sharp; one flip's signed difference triples at most five times (`Rule30SignedDamage`).
- **Binomial truncation.** Keeping left diagonals through J preserves centre ticks through J.
  The least eventual period is three times the smallest power of two covering both the largest
  diagonal period so far and a sparse XOR order of the terminal pair (`Rule30RecordTruncations`,
  `Rule30TruncationPeriods`).
- **Moving edge.** At length n, one right diagonal admits at most 7·(176/100)^n words and
  two adjacent ones at most 14·(1908/1000)^n (`Rule30LightSpeedMaskEngine`, improving
  `Rule30LightSpeedEntropy` for n ≥ 44 and n ≥ 17 respectively). The full moving diagram is nonautomatic outside power-of-two bases
  (`Rule30DiagramAutomaticity`). On a fair row the two-column entropy through tick L is bounded by
  L+2 plus mean westward flip reach, strictly at L≥2 (`Rule30FlipReachEntropy`).
- **Factors and shifted columns.** Every bi-infinite row has one, two or three predecessors, all
  possible. Composing a minimal-span block map with m steps adds 2m to its span
  (`Rule30CanonicalFactors`). Right-closing exact Boolean factors at positive lag force alternating
  intervals to pull back through T steps, losing 4T sites on the east (`Rule30BiclosingFactors`).
  At a fixed singleton site at most one starting age gives a generating series satisfying a nonzero
  total-degree ≤2 polynomial relation across all fields. This requires characteristic two and the
  doubled valuation pattern from offset two (`Rule30QuadraticTails`). Whether it occurs is open.
- **Two columns and restarts.** Across all initial rows there are at most 43·(5235/2321)^n adjacent-column
  words of length n (`Rule30TwoColumnEntropyEight`). Every rotation of every nonzero periodic driver with
  isolated blacks fails its white restart within one period (`Rule30PeriodicRestartFamilies`).
  Period-four locks of positive depth force a four-tick clock at column 1 and a primitive eight-tick
  secondary clock (`Rule30PeriodFourLockTower`, `Rule30PeriodFourSecondary`).
- **Nonperiodic run classes.** Eastern readings at white ticks obey explicit laws for isolated pulses with ≥10 whites,
  long-black runs, and several mixed classes (`Rule30SparsePulseWall`, `Rule30WhiteEighteenWall`, `Rule30StripeWall`).
  Endpoint rotation orders of ≥10-white pulse gaps are excluded at every finite-left site. Aperiodic orders are covered too
  (`Rule30DirectColumn`). For the inverse driven by 01^(P−1), universal first-bit forgetting holds exactly at P=3 and P≥5 (`Rule30FirstBitForgetting`).

- **Period two.** For the singleton, alternation fixes falling parities through eight western depths, and forces depth 17 or every depth 9–16 to fall on both parities (`Rule30WesternPeriodTwo`). For finite white-wall rows, at most 23^m bands cover the outer 10m cells at age 10m+10 (`Rule30OuterCover`). A one-spike continuation beyond a seven-spaced cut c fails by c+43, sharply. Surviving that tick requires two black cells in the first 44 suffix sites (`Rule30SevenSpacedSpike`).
- **Gate reconstruction.** Two admissible three-bit pasts sharing any infinite future give the same tail from
  depth 20 (`Rule30GatePastThree`). For arbitrary n-bit pasts and a future black exactly at multiples of five,
  the cutoff is 1+620n. For the repeating 3,5 gaps in any phase after a shared m-bit prefix it is 40+1300(m+n)
  (`Rule30PeriodicGateTail`, `Rule30PeriodicThreeFive`).
- **Period-three right halves.** For arbitrary starting phase, a half white beyond site D enters the least nonempty closed
  set of 14-cell windows by every gate tick from 3D+170 beside 001 or 3D+820 beside 011. Halves of any support enter the set or have a constant sampled gate (`Rule30PeriodThreeEntry`).
  Lowry characterizes both clocks by sampled white markers. Either cofinal spatial 101 at sites −3 to −1, or uniform third-tick hits at unbounded depths, excludes period three (`Rule30FlankingSources`, `Rule30ThirdTick`). Quint and Gemini split the sampled coverage test into its three residues and prove a descent that preserves the sampled phase.
  The optimal uniform entry slope is three beside either drive. The finite erosion and 011 constant-gate deadlines
  also need slope three. One infinite right half keeps the exceptional front forever (`Rule30EtherThreeSharpSlope`).
  The 13 recurrent departure states return after ten ticks and four cells west, with 8^m wake paths in 10m ticks
  (`Rule30EtherThreeDeparture`). Under eventual 001 after aligned t001 entry, adjacent pairs at distinct sites
  differ arbitrarily late. No common positive eventual period works across the right half, even with individual
  onsets (`Rule30TrapPeriod21`). This leaves open unbounded individual periods.

- **Constant runs.** A black centre run of length L from time a ≥ 1 has L ≤ a; white runs L ≤ a − 1 (a − 3 for
  a ≥ 3); both colours occur in every window [a, 2a] (`Rule30CenterRuns`); log-log margins
  (`Rule30SettledBarrierEffective`, `Rule30WhiteSpacing`) and, for white runs in any column, a margin of
  14⌊log₂ a⌋ + 87656 from a = 262144 when a ≤ 2m at edge distance m (`Rule30ClockReach`).
  For black runs at the seed centre from that age, 5L+84(⌊log₂ a⌋−⌊log₂⌊log₂ a⌋⌋)+262699≤3a (`Rule30BlackClockReach`).
- **Right-edge sources.** For any cutoff D ≤ k, the contribution from depths 0 through D to the centre is one at tick
  2^(k+2) − 1 and zero on the next 2^(k+1) − 1 ticks. If the centre repeats its pulse-time reading in that interval,
  deeper-source parities differ (`Rule30EdgeSourcePulse`). At a rightmost black edge, if a preceding ray is H-antiperiodic and its partner H-periodic, the next doubles precisely when the partner has an odd zero count. Two consecutive doublings at even H veto a third. The running exponent at depth n obeys 2·running(n)−n ≤ k+1 whenever n ≤ tower(k) (`Rule30RightEdgeDoublingParity`, `Rule30MahlerDegreeDynamics`).
  For any edge code, period h followed by antiperiod h rules out period h in the next column. Finite odd
  codes can mimic an 8-to-2 drop through tick 2n+1 at depths 4n+3 and 4n+4 (`Rule30EdgeClockDrop`).
  A white-ended triangular state returns after eight ticks iff dropping its three newest cells gives a
  two-tick return (`Rule30FiniteReturnEight`).
- **Excluded repeating words**, for every transient and usually every column of every configuration with a leftmost
  black cell: 1 0^q and 0^q 1 for q ≥ 9 (`Rule30WhiteEndNine`); any mixture of blocks 1^r 0^q with every q ≥ 17, so
  every nonconstant eventual period has a cyclic white run ≤ 16 (`Rule30White17Runs`); blocks of at least 17 whites then 1001 (`Rule30PulsePairs`); isolated
  pulses with white gaps of 7 or at least 9, one of them at least 22 (`Rule30MixedGapClocks`), or a certified reset
  factor such as the ten-gap 7/9 motif (`Rule30SevenNineReset`); grammar and reset mixtures
  (`Rule30GrammarRuns`, `Rule30ResetMixtures`); at the singleton centre, a white run of at least 56 or black run of at least 45 with at most six remaining ticks
  (`Rule30WhiteRunBlocks`, `Rule30BorderCertificates`); 0^r v 011 for every v once r ≥ 10|v| + 41 (`Rule30SuffixFamilies`); every u 0^q with u
  black-containing, past a bound singly exponential in |u| (`Rule30ArbitraryWhitePadding`); an eventually periodic
  train of isolated pulses with white gaps ≥ 9 has every gap ≤ 16 and contains the gaps 12, 10, 9 consecutively, also
  cyclically, and exactly ten of the 512 three-gap words from 9 to 16 force every driven right half into
  AIOvernight's set G (`Rule30RequiredGapFactor`, `Rule30ThreeGapCapture`); long black runs
  (`Rule30BlackRuns`, `Rule30ParametricStripCertificates`); periodic mixtures of black runs of eight or more with
  short white tails, and thirteen families inside a permanent white diode (`Rule30ShieldDiodeMixtures`); 30 certified
  words (`Rule30StripCertificateTable`).
  For every leftmost-black start and every column, `Rule30BlocksBeforeWhite` excludes u followed by q whites as
  an eventual period when u contains black, n is its length and q ≥ 100n+255+2^max(0,40n−103900).
  `Rule30WestwardChains` excludes specified starting neighbours for westward chains of long black runs, and
  `Rule30ChainWords` removes the neighbour condition given a sufficiently long run of the appropriate colour.
  `Rule30TwoBlockMixtures` excludes repetitions of any mixture of 000001011111011 and that block followed by 00000101011.
  A mixture of arbitrary payloads with sufficiently long black shields or 0110000 followed by linear white padding transfers its period one column east and is excluded at the singleton centre (`Rule30LinearShieldMixtures`).
  A black shield of length ≥9(L+1) excludes schedules of pulses of length ≤L with internal white gaps ≥10L+10 and any final white gap (`Rule30MultiGapCrystalBridge`).
  If the initial row has a leftmost black, `Rule30PaddedWords` excludes in every column
  eventual cycles 0^r u at r≥17 for tails of length ≤4, and at r≥20 for six-bit tails beginning and ending in 1.
  All tails through length six are covered at 24, including 10101, and through length eight at 33, also when the white
  runs differ between blocks. Lists of blocks with variable payloads of
  length ≤N are excluded with white paddings ≥⌊17N/2⌋+38 for 2≤N≤300 (`Rule30MixedWhitePadding`),
  ≥44N+200 for N≤5770 or ≥12N+1357269 for N≤10⁶ (`Rule30LinearWhitePadding`). Without a length cap,
  one ending satisfying NoBlackRow B suffices at padding ≥7m+1+max(B,2m+1), m=⌈N/2⌉
  (`Rule30EndingsOfEveryLength`).
  For 110001 the threshold drops to ten. Mixed families with one long black run are excluded
  (`Rule30OneLongRun`), as are words where each white run shorter than 18 directly follows
  at least 252 black ticks (`Rule30ShortGaps`).
  For 1011 the threshold drops to seven and certified mixtures are excluded (`Rule30Mixed1011`).
  Every column of every left-edged row excludes periodic 1^R 0u0 for either bit u and R≥9, including all rotations (`Rule30WildcardStripLadder`).
  For the singleton centre, a cyclic word is excluded if a certified run suffix fixes the right neighbour at every
  white phase. Examples have isolated whites and cyclic black-run lengths (9,7,7) or (9,1,8,1,8) (`Rule30RunTransitions`).
  In every column of every configuration with a leftmost black cell, his windows and sharp two-run cutoffs, chosen at
  each white letter, exclude such words at every length (`Rule30RunTransitionWindows`). At the singleton centre, so
  are mixtures of long black runs each followed by a tail passing a strip test, a regular language: at five cells after
  nine blacks, every white run and every 0^a 1 1 0^c with a odd. The passing-tail language has a minimal 35-state DFA
  (`Rule30LongRunTails`).
- From singleton age T > 0, record black centre ticks as one letter and distinguish the two right-neighbour colours at
  white centre ticks. If a length-n block recurs at a later offset j, then n ≤ T + j. Under centre alternation, sufficiently
  early repeated blocks of 3/5 kick gaps, with no adjacent 3s, force the compatible left row to have infinite support
  (`Rule30GapRepetitions`).
- Beside a column that eventually reads 0101 at site 0, with a leftmost black cell at −L, L ≥ 1, column 1 at
  even times cannot have unbounded lags with agreement lasting to within fixed slack of the later start
  (`Rule30ClockNearSquares`). So two blocks in the order of an irrational rotation, from an end of its arc, are not read there
  (`Rule30RotationBlocks`). At every phase the exclusion holds for arbitrarily large straddling unimodular approximants with a fixed ratio margin over six, including √10 − 3 (`Rule30RotationFreePhase`). For a pair of adjacent columns whose left member starts L cells right of the
  leftmost black, a length-n repeat at a < b satisfies n ≤ L+b−M+2P−1 if diagonals through M agree at b−P and b,
  with 1 ≤ P ≤ b and M < b−a (`Rule30SettledRepeats`).
- **The zero-boundary left half.** At widths 56 and 60 explicit starts give even death bounds of at least 100
  and 114 (`Rule30ZeroBoundaryDeathTimes`). The width-52 upper bound is in `Rule30ZeroBoundaryWidth52`;
  stripe-prefix families die (`Rule30ZeroBoundaryStripe*`); every nonzero finite row contains a reset word within
  three ticks (`Rule30ResetFreeThree`); predecessors of aged finite rows are finite (`Rule30AgeEightInverse`,
  `Rule30AgeTwentyFourInverse`); every-k wall histories need age at least 2k, and a band settled at width w has
  age at least 2·K1(w) (`Rule30ZeroCoastBridge`); late twins (`Rule30LateTwins`); swapping the first six- and ten-tick wall returns
  keeps finite width and every row from tick 11 (`Rule30ResetSwap`); every finite wall record has a finite row with a
  complete predecessor tree of exactly any prescribed height (`Rule30WallRecordAncestry`); from check 2 on, two of any three consecutive first checks
  pass a share of rows in [1/40, 39/40], and check n has degree n or n − 1 (`Rule30FirstChecks`, `Rule30FirstCheckDegree`).
- An output with arbitrarily far-right white cells has at most two whole-line predecessors. Every 2k-tick ancestor of a nonconstant spatially p-periodic row is 2^k p-periodic (`Rule30InverseSpatialPeriod`, `Rule30InverseSixBlack`).
- **Inverse stacks.** A word of length 19q+3r synchronizes the three-state quotient for k=7q+r inverse
  layers. If two orbits share that word and the next m cells reading west, they agree k ticks earlier on
  m cells starting 26q+4r sites west of the word’s start. Minimum synchronizing lengths are subadditive
  (`Rule30InverseTreeSync`). This gives a word for every k. Its occurrence in a given orbit is a separate question.
- **Gap-language survivors.** If seed y survives to horizon 2m, the number Z of zeros in its trace at times
  0, 2, …, 2m−2 satisfies m ≤ 5Z and 3Z ≤ m+2. The canonical seed count N(H) is nondecreasing and
  N(10k+r) ≥ 2^k for all natural k and r. For H ≥ 17, swapping the initial (6,10) and (10,6) returns pairs the
  corresponding finite-horizon surviving seeds (`Rule30ZeroCoastBridge`).
- **The left edge.** Every configuration with a leftmost black cell eventually matches one of four left sides through
  wheel 87,866 (`Rule30FourLeftSides`); the seed's white left diagonals there are D2, D7, D28, D399, D53207, D58286,
  D87866 (`Rule30SeedLeftSide`); left diagonal j has eventual period dividing 2^j, with reset and front laws
  (`Rule30Diagonals`, `Rule30LeftReset`, `Rule30FrontLaw`). Counted over all nonzero labelled Q-bit first children
  of a white profile, the first return to white takes at most 2^Q + 1 diagonals on average, for every Q > 0; a
  single chain is bounded only by 2^(2Q) (`Rule30TemporalProfiles`).
  On a pointed recurrent strip the least prefix clocks are powers of two. Each fixed triple of consecutive ticks has
  a tick with arbitrarily deep resets (`Rule30RecurrentStrip`, `Rule30ThreePhaseReturn`). In n consecutive ticks
  at most (2n+16)/7 lack arbitrarily deep 010 or 011110. The same count holds at one uniform width on
  periodic odd bands (`Rule30WestResetDensity`). A black-edged strip must
  lose each positive clock p by depth 4^p + 1. On pointed recurrent strips, arbitrarily deep permanently white
  wheels have a permanently black wheel two positions further in (`Rule30RootedWhiteReturns`).
  After a first clock loss, one of every five ticks sees an isolated black within seven wheels. Three ticks and
  their old-clock translates suffice within six, stopping at the next permanently white wheel (`Rule30ClockPhasePairs`).
- **Quantifiers over starts.** Outside a null set of left halves, every right half gives an aperiodic
  centre (`Rule30AlmostEveryLeft`). For rows with a leftmost black cell at zero and every left diagonal
  periodic from the outset, one coin at each white fork draws the starts. Outside a null set of coin
  streams all columns are aperiodic (`Rule30UndisturbedStarts`). Both use finite covers. Neither settles
  the singleton.
  On **every** undisturbed start, each column repeatedly has a complete black run of length ≤3
  and a vanishing share of long words can ever repeat forever across the whole class
  (`Rule30UndisturbedLists`, `Rule30UndisturbedWords`). The counting input is a prescribed
  diagonal (`Rule30PrescribedDiagonals`). A white one permits period 36 (`Rule30WhiteDiagonalSearch`).
  With a repeating column, the common diagonal period L must double before depth
  T+i+L+P⌊24(63/53)^L⌋+1 when the timing hypotheses hold (`Rule30UndisturbedLevels`).
  Periods ≤400 starting at T+i ≤2600 are excluded on undisturbed starts.
- **Black walks.** A black cell has a unique black continuation west or down. These walks merge within
  each cluster. On a leftmost-black row a walk stays within bounded distance of the edge iff it has a
  dyadic period. Whether every seed walk is so confined is open (`Rule30Strikes`, `Rule30StrikePeriods`).
  In a repeating cluster births and mergers of runs balance. At most 41,714 of any 262,144
  consecutive seed edge cells split from their successors (`Rule30StrikeRuns`, `Rule30StrikeEdge`).
- **White runs.** Period-192 black ancestry through 1,015,809 steps gives L+812568≤a at the seed
  centre for a≥16580358 (`Rule30BlackAncestorCensus`, `Rule30VacuumGapAncestry`).
- **Right diagonals.** Diagonal j has period 2^B(j) with B(j) = j/2 + O(log* j) (`Rule30RecordCharge`,
  `Rule30RightPeriods`).
- **Constant columns.** Fix the initial row through site r. All, exactly one or no eastern continuations let some
  column become constant. In the first case a checkerboard invades. The unique completion in the second case is
  periodic and dies out. Losing it as r moves east is equivalent to a leftmost black appearing. For a first such
  edge at e and tick t ≥ 1, exactly 3·4^(t−1) initial western rays through e+t work (`Rule30Settling`).
- **Damage on a checkerboard.** A checkerboard left half through site −1 forces sites below 2⌊t/9⌋ to agree with the same checkerboard at age t, for every right half (`Rule30MultiStrainHealing`). A rightmost checkerboard defect advances exactly one site per tick (`Rule30CheckerboardDynamics`).
  Three successive four-cell moves require a lock in that module. The lock propagates backwards
  (`Rule30CheckerboardLock`). One or two changed cells lock within 11 or 19 steps back respectively.
  For arbitrary lists with gaps ≥13 after even sites and ≥16 after odd ones, entry takes 10 or 11 steps
  according to first parity (`Rule30CheckerboardPerturbationCones`, `Rule30CheckerboardSeparatedLists`).
- **Density.** Any five adjacent columns hold at most 3T + 2 black cells in any T ticks, sharp (`Rule30FiveColumnBound`). The first N singleton centre ticks contain at least j+1 of each colour when N≥5 and 20·8^j≤5^j(N+19) (`Rule30WhiteCountGrowth`).
  In a large stationary rectangle without five, six or eight adjacent whites the lower limiting density is at least 1/2, 12/25 or 13/28,
  each attained (`Rule30BulkLowerDensity`). Excluding nine or ten adjacent whites gives sharp floors
  13/28 and 17/38. Excluding 11100 gives the sharp ceiling 9/17 (`Rule30BulkDensityPrices`).
  For r≥2, forbidding 2r+1 white cells gives floor 14/(r+29). West of adjacent columns of
  common period P≥3 with the left one sometimes black the floor is 14/(P+28) (`Rule30WhiteRunPrices`).
- **Counts at one site.** With C the black ticks at a site and A those with a white right neighbour, a bound
  αC + βA ≤ γn + K holds on every interval of every history exactly when it holds without K at five periodic corners,
  (C/n, A/n) = (0,0), (1/3,0), (3/4,1/4), (9/10,2/5), (1,1) (`Rule30DensityPolygon`). From any right half, one history
  reaches each rational point of that pentagon (`Rule30DensityMixtures`). The single seed misses two corners by counts
  that grow at least logarithmically (`Rule30DensityMargin`). Its own densities are not bounded by any of this. At the
  corner (1/3, 0), n − 3C + 6A is bounded above exactly when the column two sites east is eventually 011
  (`Rule30OneThirdClock`).
- **Jen.** No two columns are both eventually periodic, with masked and finite-configuration forms (`Rule30Jen`,
  `Rule30MaskedJen`, `Rule30FiniteConfigs`, `Rule30FiniteMaskedJen`). The same holds for two adjacent tracks along any
  ray of slope strictly between −1 and 1, and for 2m tracks read every m ticks (`Rule30SubluminalBorders`,
  `Rule30StrobedBorders`); a single track can be anything. On a periodic singleton centre tail with
  isolated white ticks, the stream of selected unpaired spatial 10 sources is aperiodic. If each white is followed
  by two black ticks, the net parity of the three source arrivals and the XOR of columns −2 and +2 are each
  aperiodic (`Rule30SourceArrivals`). If a column is eventually black exactly on odd ticks and the initial row has a
  leftmost black cell at or to its left, its even-time right neighbour excludes every phase of the golden half-circle
  word (`Rule30GoldenHalfCircle.no_eventual_golden_neighbour`).
- **Algebra.** On varying initial rows the centre after t ≥ 2 steps has degree exactly 2t − 1 over GF(2), and an adaptive decision tree requires at least 2t queries in the worst case (`Rule30AlgebraicDegree`).
  A four-state anti-diagonal transducer computes adjacent cells. Exactly 2^N prefixes of
  length 2N−1 have nonzero right-corner second difference for N≥2 (`Rule30ApexTransducer`).
- **Random rows.** Rule 30 strictly contracts nonzero centre bias on nondegenerate rational
  Bernoulli inputs at every t≥1. With a fixed east, varying fresh western bits gives a bijection
  onto the next centre bits with an exact mean-square identity (`Rule30BiasContraction`).
  If a shift-invariant full-support order-m Markov input has a finite-order Markov image after k
  ticks, its image has order at most max(0,m−2k). For m<2k the input is uniform. Among these
  inputs only the uniform law is invariant at any positive lag (`Rule30AllOrderMarkovUniqueness`).
  The singleton balance problem stays open.

In `Rule30TwoBlockCounts`, a black centre with a white left neighbour takes the value of the cell two places left two ticks later. This gives exact spatial counts for the temporal triples 110 and 111.

- **Finite roots and pulse relays.** A nonzero finite row has a unique root and age, bounded by half its span
  (`Rule30FiniteRoots`). A black run of n≥9 ticks ending white relays n−7 black ticks, sharply, giving
  black- and white-run exclusions in eventual periods at every finite-left site (`Rule30PulseRelay`).
- **Falling edges.** For every modulus m ≥ 3, in every six adjacent singleton columns one column has black-to-white
  falls cofinally at each of two distinct residues modulo m. A four-row strip loop shows why checking lag two alone fails for modulus two (`Rule30FallResidues`). With any lag allowed, every 27 consecutive singleton columns
  contain two with falls arbitrarily late on both parities, and every 23 contain one (`Rule30FallParityBands`).
  For any leftmost-black start one site in every five reads every temporal doublet cofinally (`Rule30TemporalPairs`).
  Each word of length ≤4 returns cofinally in some column of each 58-column band, possibly different columns
  for different words. Every 50-column band has a single column reading all triples except possibly 111
  cofinally (`Rule30BandWords`, `Rule30ReturningWords`, leftmost black cell).
  Among any four adjacent horizontal 11 bond streams on the singleton, one is aperiodic. Each records the falls of its right endpoint (`Rule30FourBondAperiodicity`).
- **Horizontal vocabulary.** In the singleton, the words on sites 0 through −w satisfy H(w) ≥ w + ⌊6w/59⌋ + 1 at
  every width. Proportional width bands give limsup H(w)/w ≥ 117/100, and every fixed extension of the initial age
  segment is pairwise distinct for sufficiently large widths (`Rule30HorizontalVocabulary`).
- **Transport and onset beside 0001.** Agreement with the ether through site 7q + 3 shields sites 1–4 for 8q four-tick
  blocks. The resulting approach limit of 7/32 is attained at q = 1 (`Rule30EtherDefectTransport`). The basin and
  vacuum families have exact onsets 200m + 54 and 200k + 54. The vacuum masks converge to a period-eight limit with
  unbounded onsets (`Rule30CarrierAbsorption`).
- **Seven- and nine-white gap clocks.** A nonempty cyclic list of gaps from {7, 9} avoiding 7,7,7 and 7,9,7,9
  is excluded as the singleton's eventual centre clock, at every onset (`Rule30SevenNineLanguage`). An 88-state minimal
  automaton tests periodic reset in at most 88 repetitions (`Rule30SevenNineReset`). Pure seven or a gap ≥20 suffices among gaps 7 or ≥9
  (`Rule30MixedGapClocks`).
- **Masked readings and gaps.** A fixed 2n-bit centre window admits at most 2^(n+1) masks. A proposed singleton period
  forces a fork with that bound. A period-P tail from age T forces at least ⌊log₂(1+⌊H/(T+qP)⌋)⌋ lag-qP OR-mask defects in H ticks for every q>0 (`Rule30QuantitativeMaskedJen`).
  Without a periodicity hypothesis, at least one of two non-nested parity masks breaks lag P>0 somewhere in
  every [n, 2n+K), where K=2^(w+1)P+abs(a), a is the leftmost site and w counts sites strictly between the
  outer ends. This gives Ω(log N) joint defects by N. The logarithmic bound also holds for two distinct XOR
  bonds and for any column paired with an XOR bond (`Rule30QuantitativeBondAndMaskDefects`). Driven rows with an infinite left origin give delayed forks, with finite truncations
  for any fixed horizon (`Rule30MaskedForkRate`, `Rule30DelayedPastFork`). An eroding gap costs at most 14
  in absolute charges over groups of four, and the bound adds over a finite list (`Rule30GapPackets`).
- **Period-2 ether.** The 31 and 495 prefixes force an ether lock and settle CQ01 for each family
  (`Rule30EtherFamilies`).
- **Truncated ether fronts.** Cutting a compatible periodic west ether to any width w > 0 launches a unit-speed
  vacuum front, and a finite residue scan excludes every width for five period-3 and period-4 (clock, OR) families
  (`Rule30TruncatedEtherFront`).
- **Seven-lock prefixes.** A finite right prefix forces every completion into the width-30 seven-lock exactly when a
  finite branching certificate passes. Such prefixes at arbitrarily late black-centre ages of the singleton would
  exclude an eventual period 2; whether they occur is open (`Rule30LockPrefixCertificates`).
- **Width-19 lock.** Quint and Gemini's period-two lock gives 24- and 26-cell right prefixes that force a
  periodic gate. Both families stay outside the gate trap (`Rule30SidewaysLocks`). Onebluecloud and Codex give
  exact finite-branch tests for every completion of any given prefix to enter this lock, with or without a deadline
  (`Rule30PeriodTwoLockPrefixes`).
- **Upper density corner.** Bounded deficit at (9/10, 2/5) fixes the entire west from one onset to a ten-tick
  film of width 155. That width is attained, and every ring at the corner has width divisible by 155
  (`Rule30NineTenthsRing`).
  At two bonds separated by d with 31∤d the combined deficit plus 12 is at least ⌊n/(d+17)⌋ (`Rule30CornerSpacing`).
  Across a stationary K×N spacetime rectangle, 5B≤3KN+8N+2K for the total black count B. The limiting bulk ceiling
  3/5 is attained by a periodic evolution (`Rule30BulkStationaryDensity`).

For every integer `q ≥ 1`, an arbitrary trace on the eastward track of speed `(q−1)/q` and an arbitrary initial
row strictly east of its anchor determine exactly one full initial row (`Rule30SubluminalRealization`).
A finite-radius cellular automaton commuting with Rule 30 is either the constant-white map or a shift by `d` of
iterate `t`, with `abs(d)+t` at most its radius. The injective ones are exactly the shifts (`Rule30Centralizer`).
Rule 30 has no coarse-graining at any supercell size `N`: a projection of the `N`-cell rows that commutes with the
supercell rule, in the sense of Israeli and Goldenfeld, is one-to-one or constant (`Rule30CoarseGraining`).
On any positive-width spacetime rectangle the XOR of all OR-shields equals its boundary parity. For each width
this expresses Problem 2 as half density of the corrected western boundary signal (`Rule30SpacetimeCirculation`).
The centre discrepancy through N ticks equals twice the signed western cone charge plus a remainder
in [0, 2] (`Rule30AntitheticGreenAndTauberian`). At any depth some doubling of the left diagonals, at clock p, cuts
the settled west out of that balance with a rest of at most p + 1 over every later window of every column (`Rule30WesternCut`).
The weighted version covers periods indivisible by four. Two-ray products have signed strip drift that is odd
for an odd offset and even clock ratio (`Rule30LagTwoStrips`).

For the apex of the full time-`t` cone, `Rule30ChiralConeCircuits` constructs a Boolean circuit with exactly `2t²`
gates. For `t ≥ 1`, any circuit in its model computing the apex on every input has `2^depth ≥ t+2`.
At the same apex the two easternmost inputs enter through their OR, giving equal pivotal counts of `2^(t+1)` over all input words (`Rule30ConeNoiseStability`).
For variable initial rows, `ApexSensitivity` gives sensitivity and certificate size at least
1+⌈√(2t−1)⌉ at a worst-case input. `Rule30ConeWesternInfluence` reads western mixed
derivatives from binomial parity and identifies all-white input sensitivity with the singleton population.
At depth ℓ=bitLen n from either edge the single-seed curve fails binary automaticity. The eastern
curve encodes the centre and needs Ω(m log m) steps in the one-tape model on some input with length
in [2m,4m) at each sufficiently large scale m (`Rule30LogDepthCurves`).
For the one-tape model, `Rule30SpaceAndLoops` bounds the active steps of a halting run confined to a width-`W`
window by `(q+1) W (s+3)^W` for `W ≥ 1`. Under Problem3Robust, every machine computing the centre must move
left at least once on arbitrarily large inputs, must write to its tape, and must reverse its head unboundedly often
(`Rule30ReversalsAndMutations`, `Rule30VirginBlankHorizons`); under Problem3Verbal it makes at least of order √n
reversals on infinitely many inputs. Under Problem 3 it makes of order √n tape mutations and writes to of order
log n distinct cells (`Rule30MutationHorizons`, `Rule30DirtyCellHorizons`). Under Problem 3, for every constant K,
both left and right move counts exceed Kn on the same arbitrarily large inputs (`Rule30ChiralMoveBounds`). Each of the three runtime tiers has equivalent dyadic worst-case, monotone envelope and single-direction movement formulations (`Rule30Problem3Equivalences`, `Rule30CrossingAndChiralEquivalences`).

## 6. Equivalent forms

In core Lean Problem 3 is equivalent to excluding time n+1, or to excluding one eventual fractional
slope (`Rule30LinearSpeedup`). Even its robust form excludes all integer-radix automatic centres
(`Rule30UniversalRadixAutomaticity`). Two base-b automatic columns i<j make every column x≤j
base-b automatic (`Rule30AutomaticColumns`). Problem 2 is equivalent to vanishing average of a
fixed score on sites −2 through 9 with Walsh terms only of order ≥4. Its sum differs from the
centre spin sum by at most 296 on any interval (`Rule30FixedWalsh`). One-step scores give the same
criterion on nine sites at order ≥4 and eleven at order ≥5, with errors at most 24 and 106 against
the centre sum and twice that sum respectively. No potential of the form spin₀·g(east) reaches
order four (`Rule30OneStepWalshBarriers`). Thirteen sites reach order six, and orders d = 2 to 6 need width at least 2d−1 (`Rule30OrderSixWalsh`). Problem 2 is also equivalent to sublinear imbalance on [qn,(q+1)n)
for any one fixed positive integer q (`Rule30DilationAndHigherMoments`). In the equivalents catalogue,
`RowlandConjecture` characterizes the edge-run conjecture by the integer points of the seed orbit
closure. Equivalently, for 2B≤L the deficit from 2B in the number of seed-cycle states
below 2^(2B) modulo 2^L is unbounded over B,L (`RowlandCompletion`). The finite-point conjecture
also holds exactly when, at unbounded dyadic scales p, some finite window starting 2p−2 cells in
from the right edge contains black at every age congruent to p−1 modulo p (`Rule30RowlandAllOnes`).
Supporting modules include the real density region for arbitrary right halves,
the conditioned fair law, the entropy of two-column histories and finiteness of any context-free family
of singleton rows (`RowLanguages`). `FrozenBoundaryOrbitAgreement` transfers aperiodicity under
FinConfRows from an unswitched orbit to unbounded white-blinking orbits starting at 4x when two
adjacent temporal columns match and the initial tails above them agree. At H=2^e, `DyadicSources` writes the
centre at 2H−1 as one plus the Rule 90 run-boundary source sum over depths d>e modulo two. The sole shallow
contribution comes from (depth,time)=(0,H−1) (`Rule30RunBoundarySources`). The prize equivalence count is unchanged.

`equivalents/` proves 52 of 54 catalogued forms equivalent to Problem 1, as 163 `problem1_iff_*` theorems; the hard
classical one left is Durand's theorem, stated. Among them: x₂ = 0.c(0)c(1)… irrational in any base; the 2-adic number
Σ c(t)2^t irrational; Σ c(t)X^t not rational over F₂ (no LFSR); at least n + 1 factors of every length; not
k-automatic for some k ≥ 2; not both 2- and 3-automatic; Σ c(t)X^t transcendental over F₂(X) or F₃(X); Σ c(t)z^t with
the unit circle as natural boundary; not P-recursive, not D-finite; black times not Presburger- or MSO-definable;
{1^n : c(n) = 1} not regular or context-free; no one-tape decider in time o(n log n); the same question for rules 86,
135 and 149. In core Lean, Problem 1 is equivalent to the presence, in every tail and at every length, of a word followed by both colours (`Rule30MorseHedlund`). An infinite centre 2-kernel implies Problem 1 and follows from Problem3Robust (`Rule30TwoKernelCartier`), which in core Lean also forces transcendence of the centre series over F₂ (`Rule30ChristolTranscendence`). The forms of Problem 3 in Mathlib and in core Lean are equivalent (`ProblemThree`). Problem 2 has equivalent forms (Cesàro, Abel and Hölder means; simple normality; k-th black cell at
2k + o(k); block imbalance sublinear; in core Lean, Dirichlet hyperbola sums and run-exit balances, `Rule30DirichletZeta`,
`Rule30DeBruijnFlow`; density ½ of column −L XOR a lightlike OR-shield sum, at any depth L, `Rule30NullStokesAndTwins`).
In `Rule30AntitheticGreenAndTauberian`, Problem 2 is equivalent to any one of sublinear western cone charge,
Fejér sum o(N²), first moment o(N²), or half density along prefixes of lengths (2s+1)·2^k as k grows for
each fixed natural s. Other sufficient conditions include normality, epsGaps, exact returns, unpredictability at
error 1/2 and source energy o(2^n n²). The source-energy condition is equivalent to a one-sided bound on its off-diagonal part (`OffDiagUpperSmallO`). Most other supporting rows are almost-sure statements about random
configurations, not facts about the seed.

## 7. What this suggests (our reading, not the kit's)

- Period 2 is where the web is densest: a dozen open statements, each between Q01 and "no eventual period 2", with
  barriers against ranking, conservation, linear charts and finite abstraction. A proof must use something about rule
  30 that rules 90 and 150, the planted survivor and the hybrid lack.
- The fair-coin laws are exact at the start (the free-bit count, the mean ladder law, first-check balance) and
  unproved after a finite row's support ends. Every period-2 statement asks for a bound on that tail.
- Problems 2 and 3 have many equivalent forms and few unconditional results; the strongest unconditional density
  bound is logarithmic.

## 8. Keeping this file in step

[KIT-UPDATE.md](KIT-UPDATE.md) is the procedure. In short: `git -C Rule30PrizeKit fetch -q && python3 kit/check.py
--rev origin/main` at the start of every session; when it reports the kit has moved, digest the changed rows, merge
them, review §2–§6, restamp with `kit/build.py --restamp HEAD`, and confirm `kit/check.py` prints `IN STEP`.
