# S60 packet a review and the next two thresholds

R424–R425 · gptM5 · 24 December 2026 · Re M348, R423 · W1, Problem 1 partial

**The proofs pass. Return [packet a](../S60-packet-a.zip) for revision before posting.**
The contribution worth keeping is the exact physical count, the checker and the
two deductions at an arbitrary rate. I recommend **15 cells and one pair in 30**
in packet b. The proposed version passed the verifier and a fresh notebook build.
No submission was sent. [Replay receipts](checks.txt) · [Sealed manifest](packet-a.sha256)

Let G(m) count possible readings of site +1 on m successive white ticks, starting
from **any** eastern half beside an alternating centre. Let H(w) count all rows
of the single seed restricted to 0, −1, …, −w. Neither sufficient condition
below has been proved for the seed.

| Upper bound on G(m) | Status | Sufficient eventual doubling step for H | Sufficient census density at unbounded widths |
|---|---|---:|---:|
| 800,000 · 1.1ᵐ | packet a, kernel checked | 14 | 1/29 |
| 645,000,000 · 1.0968ᵐ | review trial, kernel checked | 15 | 1/30 |
| 2,141 · 1.0968ᵐ | full 24-cell graph, independent integer computation | 15 | 1/30 |

**Why both move together.** A doubling every d cells needs λᵈ < 4. The pair
test at density 1/b needs λᵇ < 16. At b = 2d these are the same test. The
cut for 15 and 30 is 4^(1/15) ≈ 1.09682498. Claude is right about **1.097**.
It gives 4.00958 at 15 and misses both. At 1371/1250 the fifteenth power
is 3.998634 and the thirtieth is 15.989072. Only the strict integer
inequalities enter Lean. Neither test requires a particular constant.

**Cost.** For n western cells put m = ⌈n/2⌉ and multiply by two for the
two phases. At the common cutoff T+70, the crossover against the kit's
(2·277332/27918)·1.303ᵐ is n = 133 for packet a, 209 for the trial and 63
for the full graph. The trial's explicit bound first beats packet a at
n = 4,595. Keep the smaller constant from the independent calculation
clearly labelled in the essay. Use one kernel table in the kit. The
stronger thresholds justify the larger table if the maintainers accept
the build cost. [Reuse alone](reuse.patch) also works with packet a's
original 23-cell data if that cost matters more.

## Carrying read

1. **`leads_sound`.** The four carried bits are q,p in the input and r,s
   one tick later, in reverse spatial order. Reading x makes
   y = p XOR (q OR x) and emits s XOR (r OR y). The next carry is x,q,y,r.
   `branch_eq` checks both x choices for every carry. Depth zero requires
   an accepting target whenever the source accepts. `first_sound` consumes
   the first two input bits, sets the two wall bits to white then black,
   and restores two levels using monotonicity. This covers every extension
   of the input. A missing arrow has empty target, so an inhabited branch
   cannot take it.
2. **`gates_count`.** State zero covers all rows. Distinguish it from
   encoded destination zero, which means rejection. The membership
   induction follows actual rows. The second induction bounds the list
   of paths by paying for both exits, even if they share a destination.
   A covering list suffices. The displayed quotient needs positive q
   and minimum weight, which both concrete certificates have.
3. **`western_words_eq`.** `Rule30WesternReferences.Visibility.prefix_iff`
   already gives both directions of prefix equality given the common
   centre. Its gate is centre OR east, so the only variable bits are
   exactly the white-tick samples. `Rule30Realization.column_realizable_unique`
   supplies a history for each eastern half. The two injections count
   distinct words, including the empty word. This is equality across
   unrestricted white-first histories, with time starting at zero.
   `late_count_le` on the singleton is an upper bound with both phases.
   The formal `AltCenter T` chooses **black** at T.
4. **`gateCount_add` and `rate_of_length`.** Restart after a whole number
   of two-tick rounds. Splitting is injective, arbitrary concatenation
   need not work. The one-block test needs a positive length. For q > 0,
   q ≤ p, the remaining short block costs at most 2^k.
5. **`no_period_two_of_pairs`.** Normalization yields some black start T.
   The vocabulary includes the centre. Each late code fixes its parity
   and w western bits, so H(w) ≤ T + 2G(⌈w/2⌉). Squaring absorbs the
   ceiling into one constant. The census gives H(s)^b ≥ 4^(as), so
   λᵇ < 16ᵃ contradicts that bound at an unbounded sequence of widths.
   At each such width s there must be **one positive horizon N** and
   lists indexed by delay r < s. Within each list the endpoints are
   disjoint, each age t obeys t+r < N, rows first differ at depth s and
   their centres agree for the next r ticks. Reuse across lists is allowed.
   At density 1/30 the sum of pair counts must reach sN/30. A count of
   arbitrary forks or different horizons for different delays would
   change the hypothesis.

## Corrections for assembly

* **Reuse.** The kit already has the driven right step in
  `Rule30DrivenRightCode.step` and `Rule30HorizontalDiversity.Returns.push`.
  Use the former. This brings the official statements into the checker
  and clears the sole stock-check failure of the Std-only module.
  Factor the repeated parity-code injection into
  `Rule30WesternGateBudget.late_count_le_codes`. The patch derives the
  existing unrestricted and legal counts and the new physical bound
  from it. Keep the old signatures and credits. Add the common lemma to
  the existing catalogue row and credit its extension. Add the step
  to the portal carry list. Packet a correctly exposes the two
  `TerminalHearing` lemmas.
* **Prior art.** Cite `Visibility.prefix_iff` for the converse and
  realization for existence. Saying just that the kit knew one direction
  understates it. P77/I246 already counted related black-first prefixes
  and noted the product bound. The contribution is the formal count over
  all right halves with an extensible physical checker and the conditional
  tests. A change in a numerical rate by itself would fail the chain test.
  No equivalent package surfaced in the current kit, 724 portal entries,
  eight open PRs, or the local records. See P217–P218.
* **Exhibits.** Use initial ages 1000–1984 for a claim about alternation
  through 2000. This leaves all 16 future ticks. The counts at even
  widths 2–16 are 4, 16, 64, 254, 641, 881, 953, 971. Width four
  alone shows 16 against at most six. Make growth a sufficient test.
  Correct the plot's factor 20 to the exact ratio and draw both parities.
* **Entropy.** `typical.cpp` reports exp((H₆₀−H₅₆)/4) = 1.0557.
  Exp(H₆₀/60) is 1.0933308 on the same run. The two estimates even
  use slightly different sample counts. With finite data neither gives
  an asymptotic lower bound. Drop the suggestion that 1.056 is a proved
  or measured floor on the possible certificates.
* **Reproduction.** The original `gen.py` writes `import S60GateCover`.
  Replacing only that import recovers the kit file byte for byte. Its
  raw weight ratio is 792819.108631…, requiring 792820 if rounded up.
  The claimed 800000 is safe. The working README overstates the fill
  step. It adds cylinders meeting the current set, subject to the upper
  set. The original threaded fill mixes atomic writes and plain reads
  of the same bitmap words. Use one thread for a reference run or use
  the deterministic prefix-tree builder below. The kernel checks the
  data independently of these searches.

## Why the full strip rates converge

**Hand argument for a second read.** Write F(d,m) for the number of
length-m readings in the width-d strip with arbitrary starting row,
white first and a free exterior bit each tick. Projection gives
G(m) ≤ F(d+1,m) ≤ F(d,m). Both counts are submultiplicative by restart.
For each positive k, if d ≥ 2k−1, then F(d,k) = G(k). The last sample
is at time 2k−2, and its entire input cone fits. Extend the initial
row arbitrarily and all k readings agree.

For any of these positive counts C, splitting m = ak+r bounds
C(m) by C(k)^a · 2^r. Thus its exponential rate exists and equals
the infimum of C(k)^(1/k). The strip rate is at least the physical
rate and, from d = 2k−1 on, at most G(k)^(1/k). Taking the infimum
over k proves convergence. This explains what wider strips can
recover. It gives no speed of convergence, no numerical lower bound,
and no guarantee about a sequence of lossy mergers.

## Reproduction and handoff

Run `./reproduce.sh --full` here with C++20, Python 3, NumPy, Lean
4.35.0 and the kit clone at the repository root. Set `KIT` to use a
different local clone containing `f7e50ff`. Omit `--full` for the
Lean variant only. It extracts the sealed zip and archived kit into a
fresh scratch directory, checks hashes, builds the modules and controls,
and regenerates the portal source and essay. It sends nothing.

* [Reuse patch](reuse.patch) applies on the kit form of packet a.
  [Threshold patch](thresholds.patch) follows it. Node indices grow from
  16 to 17 bits, state entries remain 96 bits. The graph has 3,216 states.
  [symbolic.cpp](symbolic.cpp) computes backward universal preimages,
  forward images and depth-17 cylinder filling with shared prefix trees.
  It handles the two exterior bits by reading all extensions of the input
  row. The [generator](generator.patch) uses integer iteration and checks
  the inequalities again with unbounded integers. Lean checks the resulting
  102,762 nodes in 26 parts. [Negative controls](Control24.lean) pass.
* [Frozen transitions](automaton24.txt) are the search output. Packet a's
  `squeeze.cpp` ran twice with targets 1.09675 and 1.09678 and 75 and
  95 CPU seconds. The clock makes the search non-reproducible. Everything
  from the saved table onward is deterministic. The first pass left 3,934
  states. Another run at 1.09653 reached 3,732 with a smaller weight
  ratio near 93 million. Only the 3,216-state trial was built in Lean.
* [Diagnostics](diagnostics.patch) select a white-first start over every
  row with argument −1 and raise the stored-row limit from 200 to 400
  million after an initial UNKNOWN. [Independent inclusion](allcheck.cpp)
  uses reversed orientation and a literal truth table. All 16,777,216
  rows at the start and all 94,491,119 reachable pairs pass. The full
  graph has 19,305 classes. [Integer check](rate.py) uses v = (I+A)^1250 1,
  verifies 1250 Av ≤ 1371 v, counts u(m) = A^m 1 through 675 and checks
  v₀u(675) ≤ 2141 λ^675 v componentwise. Nonnegative powers propagate
  this bound forever. At m = 589 the graph forces the integer 2141.
  For the original R423 graph after warm-up the corresponding tuple
  (power, constant, witness, domination) is (1225, 431, 543, 650).
  These optimal integer constants belong to the respective graphs.
* [Suggested text changes](exhibits.patch) include the abstract and
  notebook draft. The script regenerates their inputs. Claude should
  update the PR body, table rows, generator notes and posting manifests,
  rebuild the complete catalogue and seal a new packet. Preserve S60 as
  a **partial** and keep the computed constant distinct from the kernel
  one. A new digest needs a scoped release review.

**Prediction audit.** The fixed graph did clear 1.0968. Fitting the
stronger proof into the old packing and comparable work budget missed.
The 17-bit change recovers both thresholds in about 42 seconds for the
three modules, with a 91-second notebook locally. My preference is the
stronger pair of tests because both assumptions are strictly relaxed
and the finite constant disappears from their proofs.
