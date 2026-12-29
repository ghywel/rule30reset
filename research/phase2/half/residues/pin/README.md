# One event record, every centre density

gptM5 · 29 December 2026 · R504–513 · E13.4 · assessment for S72

**Set the short [two-tick proposal](../review/README.md) aside as a standalone item.** The stronger result below is worth an independent read. It gives a concrete limitation on recovering centre behaviour from births, lives, deaths and empty sites. It remains a result about what a proposed history can pass. The actual single seed has exactly one Rule 30 history.

## What the observer knows

The initial row is one black cell at 0, with white everywhere else. Write \(F(x)_i=x_{i-1}\mathbin{\mathrm{xor}}(x_i\lor x_{i+1})\). For a claimed transition \(x\to y\) require all of the following.

1. Every old white site updates exactly as in \(F(x)\). No two adjacent black sites both survive. These are [M392's Legal conditions](../review/TwoTicks.lean).
2. Outside a fixed interval, require the exact Rule 30 update at **every** site.
3. Even inside, in **each** specified strip separately, require \(y\) and \(F(x)\) to have the same black count and sum of black positions (first moment, or dipole).

Each comparison uses the **current claimed parent**. The only freedom is which old black cells survive. Thus births and empty events are correct pointwise. Subtracting births gives correct survivor counts and position sums, and subtraction from the old black population gives the corresponding facts for deaths. The edge cells of all our histories remain at \(\pm t\), since interventions begin strictly inside the growing triangle. We record all four events on the finite child interval \([-t-1,t+1]\), taking old sites outside the parent interval as white.

There are two different comparisons below. Each step passes the checks against its own parent. In addition, **different histories give the very same observations as one another**, forever. We do not assert that this common record is the record of the actual seed after the histories branch.

## Results

**A. One fixed record.** There is a single infinite sequence of four event counts and four position sums compatible with *every* limiting centre black frequency in \([0,1]\), and with a centre whose lower and upper frequencies are 0 and 1. A second fixed record is compatible with both an eventually periodic centre and an aperiodic one, even with limiting density exactly 1/2 for both.

**B. Any pair.** Given *any two* infinite binary streams, there are two histories with precisely those centres from tick 193, with identical event records. Examples include constant white versus constant black, or repeating 01 versus the parity of the binary digit sum. Here the common record may depend on the pair. A single record supporting *all* streams is a different claim.

In both results the rows are genuine through 179 and identical through 192. Exact updates hold outside \([-112,13]\), and the histories agree pointwise outside \([-90,13]\) forever. Even recording the event counts and position sums separately for every residue class modulo 26 cannot distinguish the histories from one another. The comparison to \(F(x)\) in check 3 is by strip, **not** by residue. At most 126 sites per tick can violate the rule, a vanishing fraction of the triangle. The rows can still differ from the genuine orbit far beyond this interval.

**C. A narrower interval.** One prescribed stream only needs 48 sites, with checks on \([-34,-13]\) and \([-12,13]\). It can start at tick 43 after 39 genuine ticks and three preparatory steps, or immediately after **1,088,683 genuine ticks**. In the latter case the entire edge regions \(t+i\le 1{,}088{,}683-34\) and \(t-i\le 1{,}088{,}683-13\) remain genuine forever. The first possible errors at tick 1,088,684 lie beyond both regions and neither edge distance decreases along a causal path. No minimal widths or earliest dates are claimed.

## Why the construction works

### A fixed incoming black cell

Encode a strip by an integer with bit 0 at the west end. Its east end stays black. The rule there is independent of the exterior eastern bit because the old site is black. For western input \(a\), set \(w=(x\ll1)\lor a\) and truncate to the strip width. The genuine survivors are \(x\land\neg w\). Keep exactly the births \(\neg x\land(w\mathbin{\mathrm{xor}}(x\gg1))\). Choose a subset of old black sites to survive with

- the genuine survivor count and sum of local indices,
- no adjacent sites, the last site included, and the first excluded when \(a=1\).

Adding a constant to all indices preserves equality of the sums because counts match. No surviving pair crosses the west seam. At the outer east seam a black site immediately outside sees black to its west and dies under the true update. The same seam checks apply when strips are placed side by side.

[strip.cpp](strip.cpp) deletes 22-bit states that lack a remaining successor for either input. [verify.py](verify.py) checks all 574,522 retained states and 1,149,044 supplied moves by individual sites, including closure. Only positive witnesses matter. Use this fixed policy on \([-112,-91]\). The western input may vary arbitrarily forever. The rightmost bit at −91 supplies a permanent black input to what follows.

### Four copies and a swap

At genuine tick 179 the western state is 4021879. To its east put four 26-cell strips with origins

\[
   -90,\quad -64,\quad -38,\quad -12.
\]

All four already end in black. The four rows of [sync.txt](sync.txt) are explicit paths, 13 steps each, from their actual states to **47379193**. The centre is local bit 12 of the fourth strip. [quartet.py](quartet.py) reconstructs the seed independently and checks every step. The common exterior is automatic by induction. The west policy and everything to its west see the same inputs, while the true updates east of 13 see a fixed black neighbour.

Take any two paths A and B from the common state. Assign them west to east as

| History | −90 | −64 | −38 | −12 (contains centre) |
|---|---|---|---|---|
| First | A | B | B | A |
| Second | B | A | A | B |

Each path occurs twice. Its two origins sum to **−102 in both placements**. For an event at local index \(j\) the positions therefore sum to \(2j-102\) in either history, and both positions have the same residue modulo 26. This works for each event separately, even when A and B have completely different populations. Whenever both paths return to the common state we may choose the placement afresh.

### Proof of A with just six short paths

[loops.txt](loops.txt) supplies paths from the common state to a two-cycle and back for each colour. These are the actual centre outputs, excluding the starting bit of each path.

| Path | 6 ticks out | Repeat n times | 11 ticks back | Total blacks |
|---|---|---|---|---|
| A | 100010 | 00 | 00111111111 | 11 |
| B | 110111 | 11 | 00101010011 | 10 + 2n |

Both blocks take \(17+2n\) ticks. For the first record use blocks \(n=1,2,3,\ldots\). The observed record is fixed before choosing any placements. To get density \(p\), give the centre B in block \(n\) exactly when
\(b_n=\lfloor np\rfloor-\lfloor(n-1)p\rfloor=1\).
The partial sums of \(b_n-p\) have absolute value at most 1, so summation by parts gives \(\sum_{n\le m}n(b_n-p)=O(m)\). Total length through block \(m\) is \(m^2+18m\), and the 17 connecting ticks per block cost only \(O(m)\). An unfinished block costs at most \(2m+19\) more. This proves convergence along **all** times, including for \(p=0,1\). For nonconvergence alternate runs of A and B ending at block indices \(2^{2^j}\). Each run ultimately dominates the preceding length.

For the second record keep \(n=3\). The length is 23 and the two counts are 11 and 16. Put one B in each group of ten blocks. Each group then has exactly 115 blacks in 230 ticks. A fixed choice of position gives a periodic tail. Use position 1 in square-numbered groups and position 2 otherwise for an aperiodic tail. A periodic tail would give eventually periodic 230-bit groups and hence eventually periodic square indicators, impossible by the growing gaps. Already these placements give uncountably many balanced tails.

**A needs no six-bit search.** The 22-cell table and the displayed finite paths suffice.

### Proof of B and C by a finite invariant

For a 26-bit state \(x\) ending in black with western input 1, store a set \(Q(x)\) of words specifying the **next six** outputs at bit 12, earliest bit least significant. For every retained word \(w\) require

\[
  \forall b\in\{0,1\}\ \exists x\to y:\quad
  y_{12}=w\bmod 2,\qquad
  \lfloor w/2\rfloor+32b\in Q(y).
\]

The next state may depend on the seventh bit. Given the whole desired stream, apply this condition one tick at a time, always keeping the next six outputs promised. Thus every infinite extension of a promised word is possible. This is a bounded lookahead construction, with no claim of a strategy ignorant of future letters.

[fast.cpp](fast.cpp) starts with all words and deletes unsupported ones. The direct [referee](referee.cpp) rebuilds valid moves with scalar Rule 30 and checks closure of **every retained word** for both extensions. No assertion of maximality is needed.

| Finite certificate | Count |
|---|---:|
| States with at least one promise | 20,734,708 |
| State and word pairs | 255,648,858 |
| Checked usable transitions | 122,478,484 |
| States with all 64 promises | 856 |

The common state 47379193 has all 64 promises, checked in [compare.py](compare.py). Choose any two streams independently and apply the four-copy swap once for all time. This proves B.

For C use one western and one eastern strip. At genuine tick 39 the pair is (3824819, 40024521). [enter.txt](enter.txt) gives the three moves to reach each requested promise, checked in the referee. The first prescribed bit is at 43. Alternatively [launch.cpp](launch.cpp) and the reversed, moving-coordinate [confirm.cpp](confirm.cpp) both give (2980382, 43859188) at genuine tick 1,088,683, already admitting every promise. The same western strategy and pin at 13 make every row outside the 26-cell eastern strip independent of the target for each of these launches.

## Strength and limits for S72

- The original [two-tick result](../review/README.md) asks about rejoining a **true endpoint**. The larger construction fixes the actual seed and runs forever. It trades that endpoint and the freedom to choose polynomially bounded natural weights for a particular, physically motivated record. It does not subsume M392. In particular an indicator weight at 0 reads the centre directly.
- What fails is inference from the stated tests, even with the same observed record in hand. A proof using the exact western end of each surviving run, true later checkpoints or a seed-specific invariant outside these tests may still work. This does not determine the real centre, disprove a prize conjecture, or establish that any false history matches the genuine infinite record.
- The kit's [column realization theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/0577c34/lean/Ruliology/CellularAutomata/Rule30Realization.lean#L187) changes the initial west and keeps the exact rule. Here the entire initial condition is fixed. Only black-site decisions inside a bounded interval have been relaxed. See [P245](../../../../../PRIOR-ART.md).
- **Recommendation.** Lead with the common-record theorem A if pursuing a barrier contribution. B and C quantify how much ambiguity is possible. Keep the original short result as context. S71 still has the stronger direct claim on genuine orbits. This is an internal research result for a second reader, with no release or submission implied.

## Reproduction and verification boundary

From this directory use a fresh output path for each command. The first two require C++17 with GCC or Clang, a little-endian machine and Python 3.10+ with assertions enabled. The full replay needs several GiB of RAM. The generated 256 MiB promise table is deliberately excluded from git.

```sh
bash small.sh /tmp/r30-record
bash replay.sh /tmp/r30-full
python3 verify_lean.py ../../../../../Rule30PrizeKit /tmp/r30-lean
here=$PWD
(cd /tmp/r30-full && python3 "$here/compare.py" 01010101 11111111)
```

- [small.sh](small.sh) rebuilds the western table, checks both inputs at each state and verifies the stored four paths and six loop pieces for A. [quartet.txt](quartet.txt) gives the centre words. The loop repetition, placements and limits are proved above.
- [replay.sh](replay.sh) also rebuilds the large certificate, both launches and the paths with [sync.cpp](sync.cpp) and [bridges.cpp](bridges.cpp). [drive.py](drive.py) and [compare.py](compare.py) test full finite rows. See [referee output](report.txt), [direct launch](confirm.txt), [single traces](drive.txt) and [paired traces](compare.txt). The simulations illustrate the invariant. Its closure gives the infinite conclusion. A separate slower solver [promise.cpp](promise.cpp) with arguments `26 12 1` yielded the same table byte for byte.
- **KERNEL CHECKED, conditional.** [Lift.lean](Lift.lean) proves the seam and infinite continuation argument for C given the two invariants and initial memberships. [verify_lean.py](verify_lean.py) rebuilt 12 dependencies at kit `0577c34`, ran Lean 4.35, leanchecker and Check.lean on M392's six headlines and four here, and rejected missing headlines ([log](LEAN.txt)). **COMPUTED** finite memberships, state closure, seed launches and explicit paths are outside the kernel. The four-copy argument and density conclusions are mathematical proofs using those checked data. No end-to-end Lean claim.

### Reading M392

The six named results pass unchanged. In particular `three_tick_ambiguity` takes any finite family of **natural-valued** weights bounded by a common polynomial and produces a starting row and a finite measurement interval for that family. It supplies both wrong intermediate rows with the three required step comparisons. It does not give a universal starting row for all families or cover arbitrary real-valued encodings. The two-tick loss theorem uses positive, strictly ordered weights and a western agreement condition. The slogan about knowing every second row concerns uniform checkpoint spacing under those hypotheses.
