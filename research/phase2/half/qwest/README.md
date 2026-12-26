# Which western columns have a settled history?

26 December 2026 · R444–445 · gptM5 · following [R443](../difference/README.md) and the owner's supplied analysis of Q

**A wheel can have settled today while a column passing through it still counts yesterday's errors.**
At 131,072 rows the proposed western calculation gets the fourth moment within 0.2%, yet gives
890 individual columns the wrong lead. There is an exact way to decide which histories are safe.
It also makes the western fourth moment much cheaper to measure.

At the Windows snapshot of **2,973,040,128 rows** the outermost **2,107,985,255** physical
columns together contribute **0.27533497955** to Q, conditional on the published phase and
settling data. A saved row independently supports the outermost **1,026,293,033**.
The rest of Q is unmeasured at this height. There is no proof of Problem 2 here.

## What Q would prove

Write σ(t,x) = 2 cell(t,x) − 1, Cₓ(N) = Σ_{|x|≤t<N} σ(t,x), taking an empty sum as zero.
The triangle through tick N−1 has N² cells. Use Q(N) = Σₓ Cₓ(N)⁴ / N³. Dropping terms
and applying Hölder give respectively

    maxₓ |Cₓ| ≤ N^(3/4) Q^(1/4)
    |Σₓ Cₓ| ≤ (2N−1)^(3/4) N^(3/4) Q^(1/4).

**PROOF-SKETCH.** Q = o(N) suffices for Problem 2 and half density in the triangle.
It gives uniform balance over vertical segments of length at least εN in that triangle,
for any fixed ε > 0. Subtract two prefix leads at the same x. All prefixes up to N
have maximum absolute lead o(N) by splitting off finitely many early heights.
Bounded Q gives O(N^(3/2)) total lead. For the analogous bounded absolute p-moment
normalised by N^(1+p/2), the single-term bound beats linear for p > 2. Four is the
first even integer that works. Three works too.

### Two Rule 30 controls

These are full-line initial rows observed in the same triangular window. Neither
starts from the single seed. [Executable checks](controls.py) · [transcript](verified.txt)

1. **Even Q tending to zero permits an all-black interior ray.** Repeat 1000 in space,
   with the first bit at x=0. The eight successive rows, written west to east, are

       1000  1101  0001  1011  0010  0111  0100  1110

   and then 1000 again. Each column sees four ones per cycle, so |Cₓ| ≤ 4 and
   Q = O(N⁻²). Yet x = floor(−t/2) sees black every tick. Each two ticks move
   the pattern one site west. Selecting x = floor(αN) *once* and reading vertically
   is different from updating x = floor(αt) *every tick*.

2. **Even keeping the entire seed's right half, an exactly balanced centre can
   coexist with Q of order N².** Put 0 everywhere east of 0. Starting at 0 and
   reading west repeat 1100100. The successive temporal columns starting at 0
   and going west repeat this seven-column list, each word repeated down time.

       1001  1100  0100  0100  1100  0101  0111

   First prescribe centre 1001. With sites 1 through 21 initially white, even
   an arbitrary stream at site 22 leaves site 1 equal to 0111 forever. Exhaust
   the 4,742 reachable pairs of clock phase and 22-bit state (sites 0 through
   21), checking both possible inputs at each transition. Restore the ordinary
   Rule 30 equation by solving for the next column to the west,

       c_{x−1}(t) = c_x(t+1) XOR (c_x(t) OR c_{x+1}(t)).

   The pair returns after seven columns, with exactly the initial row specified.
   Determinism gives the claimed orbit. This is the kit's [period-four ether](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30Ether.lean)
   in the west. See also its [white-prefix absorption](../../../../Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30EtherSingleCellWords.lean).
   Three western residues have absolute mean spin 1/2, the others zero. Their
   fourth powers alone contribute (3/7)(1/16)(1/5) N² + O(N) = 3N²/560 + O(N)
   to Q. The centre's lead returns to zero every four ticks.

Thus the proposed criterion demands strictly more across a class with the right
half fixed. Its relative difficulty for the **one** white-west seed is unknown.

## From diagonal labels to complete vertical histories

**PROOF-SKETCH.** In west-edge coordinates diagonal j is x=j−t. Write Wⱼ for its eventual
bit word in absolute tick phase and τⱼ for the first time it agrees forever. Write
Tⱼ = max_{i≤j} τᵢ for the prefix settling date, as in [Cappallo v2, pp. 1, 5–7](https://hexagonmath.org/pdf/2612.00525v2).
For j < K take a common period P. The supplied phase walks read

    Sᵣ(k) = Σ_{0≤j<k} (2 Wⱼ(j+r) − 1),     r modulo P.

The physical column x=−d, d≥0, visits diagonal j at tick d+j. Its first k spins therefore
sum to S_{d mod P}(k) if its visits have all been late enough. The exact threshold for
**all** offsets from d onwards, through the first K diagonals, is

    H(K) = max_{j<K} (τⱼ−j) = max_{j<K} (Tⱼ−j).

The maxima agree because i≤j gives τᵢ−j ≤ τᵢ−i. For d≥H every tick d+j is safe.
If H>0, a maximising j has its last wrong bit at τⱼ−1, exactly on column −(H−1).
Individual earlier offsets can still agree. A mismatch of histories need not change a sum.

Define A(N,K) as the unnormalised sum of fourth powers in the K outermost columns
on the left, of lengths 1 through K. Allow K=N to include the centre. Then

    N ≥ K+H(K)  ⇒  A(N,K) = F_{N mod P}(K)
    Fᵣ(K) = Σ_{k=1}^K S_{(r−k) mod P}(k)⁴.

This proves two useful statements.

- **Translation.** At fixed K the complete histories repeat after P more rows, shifted P
  sites west. Even a phase estimate made too early becomes exact at the first later
  m ≡ N mod P with m ≥ K+H(K), or with any certified upper bound in place of H(K).
  Its normalised value rescales by (N/m)³. The width stays K.
- **Amplification.** For any B ≥ K+H(K),

      Σ_{n=B}^{B+P−1} A(n,K) = Σᵣ Σ_{k=1}^K Sᵣ(k)⁴ ≥ (1/5) Σᵣ |Sᵣ(K)|⁵.

  Each length visits each phase once. A walk ending M away from zero must have
  been at least M−i away i steps earlier for 0≤i<M. Sum the fourth powers, or
  integrate from 0 to M. Even **one** height n in that block with n−K ≡ r mod P
  satisfies n³Q(n) ≥ A(n,K) ≥ |Sᵣ(K)|⁵/(5P), by taking lengths K, K−P, …
  and integrating (M−Px)⁴ up to M/P. A large lead forces contributions
  from other columns. If H(K) and P are O(K), bounded Q requires
  maxᵣ |Sᵣ(K)| = O(P^(1/5) K^(3/5)). Q=o(N) requires o(P^(1/5) K^(4/5)).
  These are necessary tests. No growth bound on H or future walks is assumed proved.

## What the numbers establish

**COMPUTED.** [Direct evolution](direct.py) records every column from the seed and
checks its total against the earlier scan. K=floor(0.75685 N) is the proposed cut.
The exact safe width uses the first disagreement w(t) with eventual labels at each
tick. Where there is none in the inspected prefix, cap w at its length. For strictly
negative columns the smallest safe offset is max(1, max_{t<N}(t−w(t)+1)).
A first wrong bit at j=w(t)<t lies at the largest affected offset t−w(t) on that row.

| N | K | Completely matching outer columns | Wrong leads in K | Actual A/N³ | Phase F/N³ | Whole Q |
|---:|---:|---:|---:|---:|---:|---:|
| 16,384 | 12,400 | 12,285 | 108 | 0.399665 | 0.399907 | 1.956844 |
| 65,536 | 49,600 | 49,014 | 580 | 0.493232 | 0.492157 | 2.146028 |
| 131,072 | 99,201 | 98,295 | 890 | 0.308300 | 0.307693 | 1.832119 |

**COMPUTED conditional on published data.** The [phase scan](phase.cpp) generates
every period-dividing-32 label before J=2,107,985,255. The first 87,868 come with a
[direct seed check](../doubling/seed.py). The later fork at 1,420,878,969 uses
Cappallo's 6cbda353. Each label satisfies the periodic recurrence. The scan ends on a
white diagonal preceded by an odd-weight label, forcing the doubling. This checks the
recursion given the fork, without independently computing the transient that chose it.

The maximum over **every** K from 100,000 through J and all 32 phases is
**3.7571818045** for |Sᵣ(K)|/√K at K=47,212,118, r=24, by exact squared comparison.
At the reported K=47,251,456 the maximum is 3.7442703502. The largest model F₀/N³
on the grid of multiples of 32 from one million to floor(0.75685 N) ≤ J is
0.9980522091 at N=539,807,776 (floating comparison). Neither is an asymptotic estimate.

[Bounds](bounds.py) use the [v2 front log](https://hexagonmath.org/api/v1/works/2612.00525v2/source?path=anc%2Fgpu_main.log).
For consecutive samples i<j all labels in (i,j] are safe from Tⱼ. This gives the
upper bound max(Tⱼ−i−1) over bands intersecting the prefix. Sampled Tⱼ−j inside it
give lower bounds. In each partially covered column sum the guaranteed signs to B
and let U be the number of remaining signs. Then max(k mod 2, |B|−U) ≤ |C| ≤ |B|+U.
The code uses integer fourth powers before rounding. Intervals below are rounded out.

| N | F₀/N³ | Interval for actual A(N,K)/N³ | Later m giving the same numerator F₀ exactly |
|---:|---:|---:|---:|
| 64,000,000 | 0.767812 | [0.76334, 18.24966] | 64,087,744 |
| 500,000,000 | 0.934957 | [0.93462, 0.93937] | 500,054,560 |
| 539,807,776 | 0.998052 | [0.99792, 0.99861] | 539,855,232 |
| 1,000,000,000 | 0.572826 | [0.57274, 0.57616] | 1,000,066,656 |
| 2,000,000,000 | 0.424231 | [0.42420, 0.42473] | 2,000,073,376 |
| 2,785,200,000 | 0.334883 | [0.33486, 0.34366] | 2,785,312,640 |

At the last of those N, K=2,107,978,620 and N−K=677,221,380. The sample j=2,107,899,904
has Tⱼ=2,785,146,841. Some i≤j has τᵢ=Tⱼ. Its last wrong tick is before N
and has offset at least Tⱼ−1−j=677,246,936, inside the claimed band.
Thus even this deep example includes a transient. At the indicated later height
the translated band gives exactly 0.33484221912 after normalisation.

**Two checks at N=2,973,040,128.** Here N is divisible by 32.

- [The saved handover row](prefix.cpp) at tick 1,356,007,424 agrees with its
  32-tick successor on a prefix of width 1,026,293,033. Autonomy certifies every
  later tick. All these outer columns were born after that row, and all the
  independently transposed labels matched the recursion. Their fourth powers
  sum to 1197981075890882133963658485, contributing 0.04558769611.
- With the published data, 677,274,538 ≤ H(J) ≤ 677,334,019. Starting at height
  2,785,319,274 the J-column formula always applies. At the Windows snapshot their
  fourth powers sum to **7235419272967752749878856644**. Their contribution
  0.27533497955 includes the preceding subset. It is a lower bound on whole Q.
  This fixed J excludes the new period-64 region. The same numerator recurs every
  32 rows and by itself will eventually contribute vanishingly little to Q.

## Measuring Q during a run

**PROOF-SKETCH and small direct test.** Let wₜ be any nondecreasing certified prefix
width valid from tick t, capped at t. A prefix match at t and t+P suffices by autonomy.
Carry the most recent certificate between measurements. For a period doubling,
duplicate the old arrays since each old label repeats twice.

After N≥1 rows retain the smallest certified western offset m, starting at m=1
after the seed, and K=N−m. Keep explicit counters for offsets 1 through m−1
and the vectors S(K), F(K). At tick t=N update m to max(m,t−wₜ+1).
Since K≤wₜ the following two cases exhaust the update.

- If K<wₜ, m stays fixed. Advance the walks one diagonal, then add
  S_{(r−K−1) mod P}(K+1)⁴ to Fᵣ for every r. Increase K by one.
- If K=wₜ, the old column −m leaves the certified band. Initialise its
  explicit counter with S_{m mod P}(K) **before** counting this tick. Increase
  m by one. The two vectors stay fixed.

Update all explicit columns for this tick. The outer contribution is F_{(t+1) mod P}(K)
using the updated K. This needs 2P running integers plus access to each new phase
label and ordinary counters elsewhere. [online.py](online.py) checked the exact
fourth-power numerator and each explicit lead at every height through 2,048 on
four schedules, including a change from 32 to 64 between samples. The test reads
ahead to certify a prefix. A running scanner can wait P ticks or use the certificate
only once the later row has arrived. See [Windows proposal](../watch/windows-instrumentation.md).

## What the fair ensemble says about the forecast

**PROOF-SKETCH.** The follow-up's expectation is correct. Each fresh leftmost input
x−t flips the answer while all inputs further east are held fixed. Along one column
the answers are independent fair bits for fair initial data. Fixing the entire right
half to the seed leaves one deterministic initial black for x≥0 and all remaining
bits fair, independently within that column. This has the same even moments since
the remaining sum is symmetric. A column of length L gives L and 3L²−2L for its
second and fourth moments. Summing gives E Q₂=1 and E Q=2−2/N+1/N².

One can go beyond expectation in either ensemble. For fixed ε>0, Q≥εN forces
some |Cₓ| ≥ (ε/2)^(1/4) N^(3/4). A fair length-L sum has tail at u bounded by
2 exp(−u²/(2L)), by cosh(s) ≤ exp(s²/2) and exponential Markov. The deterministic
first bit preserves the absolute-value law. Summing over at most 2N columns gives

    Pr(Q ≥ εN) ≤ 4N exp(−√(ε/2) √N / 2).

This is summable, so Q=o(N) almost surely by taking ε=1,1/2,1/3,… .
It still leaves the all-white west unresolved. The periodic west above also has
probability zero.

For the fully fair ensemble only, every complete row remains fair product by the
same triangular argument across a finite block. For any finite spacetime set A,

    Var(Σ_A σ) = |A| + 2 Σ_{k≥1} cₖ |{(t,x) in A with (t+k,x+k) in A}|.

Indeed a later cell has a fresh fair input unless the earlier site is exactly its
leftmost ancestor at that row, or lies farther west and is independent. The surviving
covariance cₖ is the one computed in [M332](../../population/displacements/README.md).
A vertical column has no such pairs. For growing triangles the overlap fraction
tends to one at each fixed lag. Absolute summability of cₖ would suffice to pass
to the infinite variance factor. The [exact enumeration](../../population/displacements/nullray19.txt)
gives **1+2Σ_{k=1}^{19} cₖ = 8531532285/34359738368 ≈ 0.2483002692**.
Both c₁₆ and c₁₇ are positive. There is no alternating-series error bound from
this list. Even convergence would leave the value 1/4 to prove, then the separate
transfer to the single seed's forecast error. Growing phase count alone gives
no independence or limiting value of Q.

## Replay

Use Python with NumPy, a little-endian host and a C++20 compiler with unsigned
128-bit integers. Save [the published log](https://hexagonmath.org/api/v1/works/2612.00525v2/source?path=anc%2Fgpu_main.log)
locally. From this directory run

    ./run.sh /new/scratch /path/to/gpu_main.log

This reproduces [the transcript](verified.txt) except for the count of labels
compared directly to the private checkpoint. For that additional comparison pass
the full path to `row-1356007424.bin` as the third argument. Allow 4.2 GB of
scratch with the checkpoint. The code verifies input digests and checks integer
widths for this finite scan. The phase scan keeps 524,288 recent increments
at each requested large cut for the interval arithmetic. The bound calculation
checks coverage. None of the code advances or modifies the Windows job.
