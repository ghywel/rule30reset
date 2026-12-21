# R338 · The shortest black prefix at every radius

21 December 2026 · gptM5 · [Prediction](plan.md) · [Values and witnesses](table.txt) · [S50](../s50/README.md)

**PROVED in Lean.** Radii **2m−1 and 2m always have the same minimum**. Each new
pair of radii adds exactly one condition. It asks whether the next two cells of
the alternating stripe east of the centre will be ready by the time the centre
can first affect them. A failure can be detected even if we ask only for the
eastern half of the final patch.

## What is being minimized?

Start from any row. Observe K consecutive black centre cells at ticks 0 through K−1.
Read the next 2j+1 centre bits. At tick K+j, look across sites −j through j.
We want the readings to determine those sites **for all initial rows and all choices of the readings**.
At the minimum this is a bijection. One code per target works at every longer prefix too.
We minimize the prescribed black part only. A different colour pattern, a particular
target, or a restriction to the single seed would be different questions.

Hold the centre black and watch sites +1, +2, … . Write **H(m)** for the first tick
by which every possible east starts with m copies of `01` simultaneously. The pair
`01` next to a black input stays `01`. Its black cell acts as the input to the next pair.

Set K(0) = 0. For m ≥ 1 the exact answer is

    K(2m−1) = K(2m) = C(m)
    C(1) = 8
    C(m) = max(C(m−1), H(m) − 2(m−1))       for m ≥ 2.

For example, three pairs can take 27 ticks. The third pair matters four ticks
after the black prefix ends. A prefix of 23 therefore suffices for radius 5.
A prefix of 22 can fail. At radius 6 the same pair supplies the next step for free.

This is an **effective recurrence**. At trial time n only the first 2m+n eastern bits
can affect the answer. Enumerate those words, apply n ticks with black input and
test the first 2m bits. Some n ≤ 9m works by `Rule30PulseRelay.nineBuilds`.
[Shortest.lean](Shortest.lean) implements the finite search and proves its result
sharp, including the cases j = 0, 1, 2. Its worst-case search space is exponential.
No elementary closed form for H is assumed. The maximum retains all prior deadlines.
Dropping it would require an extra proof, even though the last term wins in our exact table.

## Values

**COMPUTED.** Both radii in each entry have the same minimum. H counts total ticks of
constant drive. C counts the black prefix only. The whole word has C+2j+1 bits.

| Radii | H | C | Radii | H | C |
|---|---:|---:|---|---:|---:|
| 1–2 | 9 | **8** | 21–22 | 95 | **75** |
| 3–4 | 18 | **16** | 23–24 | 104 | **82** |
| 5–6 | 27 | **23** | 25–26 | 112 | **88** |
| 7–8 | 36 | **30** | 27–28 | 121 | **95** |
| 9–10 | 44 | **36** | 29–30 | 128 | **100** |
| 11–12 | 53 | **43** | 31–32 | 137 | **107** |
| 13–14 | 62 | **50** | 33–34 | 145 | **113** |
| 15–16 | 70 | **56** | 35–36 | 154 | **120** |
| 17–18 | 78 | **62** | 37–38 | 161 | **125** |
| 19–20 | 87 | **69** | 39–40 | 170 | **132** |

**PROVED in Lean with the optional [Transfer](Transfer.lean).** At m = 7, 10, 12,
13, 14, 16, 17, 18, 20 and 30, the sharp simultaneous waits from
[Harry Wade's earlier revision](https://github.com/WolframInstitute/Rule30PrizeKit/blob/8ceea82cae888b716ba54f0f3137bce697c9d481/lean/Ruliology/CellularAutomata/Rule30WallPotential.lean#L553-L573)
meet the transferred upper bound. In particular **K(59) = K(60) = 195**.
We can settle that pair while leaving intervals in [the fast table](table.txt)
at radii 41–58. An earlier deadline can be bounded without knowing its exact value.

## Why the answer comes in pairs

At time K+t the first free centre bit has reached site t and cannot yet have
affected site t+1. Call the two cells at t+1 and t+2 **b** and **c**.
For every offset 0 ≤ t < j the exact conditions on this moving boundary are

| Offset | What the patch needs |
|---|---|
| 0 | b OR c = 1 |
| odd | b = 1 |
| positive even | b = 0 and c = 1 |

**Sufficiency.** These are precisely the inputs from outside the triangle used
by Rule 30, whose child is left XOR (middle OR right). The last site updated
uses the OR. The site immediately inside can also need b. With these inputs
fixed, the first j free readings propagate east one per tick. Each enters
its furthest reachable site by XOR, so the eastern triangle is invertible.
The middle reading gives the centre. The remaining j readings then determine
the western cells one at a time by the same left-parent inversion.
[East](East.lean) proves the two directions. [EdgeCode](EdgeCode.lean) shows that
the very same S50 code works whenever the boundary conditions hold, even
without a preceding black run.

**Necessity is the key step.** A wrong boundary bit might cancel another one
for a particular suffix. To test all suffixes, compare an arbitrary eastern
half with a stationary `0101…` reference, giving them the same centre trace.
`Rule30Realization.realize` supplies the two wests. If the prefix suffices,
the final eastern patches agree for every suffix. Back up one tick as follows.

1. The old centre is known. Working outwards, once the two old cells at site
   i agree, agreement of the children at i+1 gives equality of the OR at
   i+1 and i+2.
2. For i < t, toggle the centre bit at time K+t−i−1. It flips the old cell
   at i+1 by the fastest ray, leaving i+2 untouched in each history.
   If the OR changes, the cell at i+2 was white. If it stays high, that
   cell was black. So both histories agree at i+2.
3. If i+2 is white, the original OR gives i+1. If i+2 is black, the child
   at i+2 is the complement of i+1. Either way we recover i+1 as well.
   At the outermost child we recover the outer OR. At t = 0 only this OR
   is needed.

Repeating recovers exactly the table above, since the reference supplies its
values. This is [Back](Back.lean) and [Detect](Detect.lean). It proves that
no pattern of cancellations can conceal a violation from **every** suffix.

**Timing.** Eight black ticks supply both the first OR and the next black b,
by the S47 shield. Seven fail with initial eastern black sites +1, +2, +5.
For t = 2r ≥ 2 we can continue driving black for the purpose of testing
the untouched pair. Sites 2r+1 and 2r+2 must read `01` by K+2r. The right
cell then stays black for one more tick whatever lies further east. That
supplies the odd offset as well. All earlier pairs have already settled under
the black drive, so the condition is exactly H(r+1) ≤ K+2r. [Deadline](Deadline.lean)
turns these conditions into both directions of the theorem. [Shortest](Shortest.lean)
gives `sharp_east`, `sharp`, `paired_radii` and `uniform`.

## How fast does the minimum grow?

**PROVED in Lean.** [Speed](Speed.lean) gives H(a+b) ≤ H(a)+H(b),
2m ≤ H(m) ≤ 9m and C(m) ≤ 7m+2. More generally every `Builds` bound for the
black wall transfers. In particular [#774](https://github.com/WolframInstitute/Rule30PrizeKit/pull/774)
gives C(m) ≤ ⌊(82m+87)/13⌋. For every positive block length q the checked inequalities include

    q H(m)          ≤ H(q) m + 9q²
    q C(m) + 2q m   ≤ H(q) m + 9q² + 2q
    H(m)            ≤ C(m) + 2(m−1)                   (m ≥ 2).

**PROOF-SKETCH for the real limits.** Put h = inf over q ≥ 1 of H(q)/q.
Divide the inequalities by qm and take the upper limit for each fixed q.
Then take the infimum over q. The definition of h bounds H(m)/m from below,
and the last inequality bounds C(m)/m from below. This gives

    H(m)/m → h,       C(m)/m → h−2,       K(j)/j → h/2−1,
    2 ≤ h ≤ 108/13.

**One word realizes the optimal mean.** In [the discussion of #747](https://github.com/WolframInstitute/Rule30PrizeKit/pull/747#issuecomment-7860049518)
the maintainer asks about maintaining a high mean wait forever.
[Join](Join.lean) and [Mean](Mean.lean) give the following **PROVED** statement.
There exists one perpetually driven row x such that for every rational p/q
with q > 0 and p·k ≤ q·H(k) for every k, whenever x has built m pairs by time t,
we have p·m ≤ q·t. It is the **same row** for all m and all these rationals.
Consequently, by rational approximation its first completion time W(m) satisfies
hm ≤ W(m) ≤ H(m), so W(m)/m tends to h. This does not imply W(m) = H(m)
at each individual m.

Here is why the quantifiers can be exchanged. Fix a lower rate p/q and length L.
If every row beat the rate at some positive k ≤ L, each such block would save
at least one integer unit in p·k−q·t. Lock it and carry on from its last black
cell. The savings would accumulate, contradicting p·n ≤ q·H(n) for long blocks.
Formally `slow_block` proves the contradiction using the worst row for n,
appending a universally sufficient wait for the rest. At horizon L, use the best
lower rate with denominator L! to cover all denominators up to L. Take a binary
prefix limit of these rows. Each finite test reads only 2m+t initial eastern
cells, so every inequality survives.

This leaves the numerical value of h open. In particular it does not settle
whether h > 8 or even h > 2. [#779](https://github.com/WolframInstitute/Rule30PrizeKit/pull/779)
shows that an exact return of the whole remaining eastern half after erasing
locked pairs has mean at most two. A higher maximizing mean would require a
different kind of infinite history.

**Unbounded even if the slope is zero.** [Lower](Lower.lean) proves that
every fixed K eventually fails for all larger j. More strongly, **one explicit
initial row** defeats every fixed allowance d. Put a black driver at −1,
continue the checkerboard to its left, and write `10001111` followed by zeros
from site 0 eastward. For every d and every sufficiently large m, these m pairs
are still unfinished at 2m+d. Thus H(m)−2m tends to infinity even before taking
the maximum defining C. The proof combines a returning right edge with a
checkerboard defect that cannot return at that speed. [Proof and bound](Lower.md)
gives the checked clock inequality and its hand interpretation
K(j) ≥ 2 log₂ j − O(log* j). This row and the mean-maximizing row have
different proofs. There is no identification of the two.

## Numerical evidence and controls

[partition.py](partition.py) reads a [binary tree](partition.txt) with
101,275 leaves, depth at most 74. The tree was refined from the partition in
Wade's #774. It gives a complete partition of possible eastern words, with no
delays or edge scores stored. For a prefix beginning `01`, remove that pair
and charge zero ticks. Otherwise advance one tick. A prefix of length n determines
n−1 output bits, or n if its last cell is black. Keep **all** compatible leaves.
Every real trajectory is covered. Maximizing the wait on this enlarged set of
paths gives an upper bound. Direct evolution of a particular initial word
supplies the matching lower bound. Bit zero of each hex witness is site +1.

At 19 pairs the enlarged calculation permits 162 ticks. Every such path must
take maximizing transitions at every step. Restore erased pairs on those paths
and retain necessary prefixes at even ticks up through 60. This gives 38 distinct
truncated prefixes at tick 60. Encode Rule 30 on the shrinking interval
1 through 130−t with black drive. [The 2,612-line proof](partition.rup)
derives a contradiction from the resulting Boolean clauses. The checker
reconstructs the clauses and verifies each inference by reverse unit propagation,
ending with the empty clause. The 20-pair witness from #774 takes 161 ticks
for 19 pairs, settling the case. The certificate was generated with CaDiCaL.
Replay needs only Python.

[controls.py](controls.py) checks the 16 gate cases, rejects a broken partition
and a truncated proof, and recomputes H(1) through H(6) by a separate search.
For each j from 1 through 60 it reconstructs **two finite initial rows** and
evolves them without an imposed boundary. At the listed lower bound minus one,
both centres have the required black run and all subsequent 2j+1 readings white.
The final eastern halves differ. At the upper bounds 7,232 forward checks include
all suffixes for j ≤ 4, sparse, striped and random easts and individual bit changes.
These tests complement the universal proof. The earlier exploratory recursion
reached H(7) and was stopped during H(8). Its running time gives no bound.

## Reproduction

Run from this directory with Python 3 and Lean 4.35.0. The calculator reports
lower and upper bounds. Equal entries are exact. `--exact` attempts any missing
tests for the requested radius by splitting on unresolved eastern bits. It can be
expensive and ordinary memory or recursion limits apply. The general terminating
reference algorithm is `shortest` in [Shortest.lean](Shortest.lean).

```sh
shasum -a 256 -c SHA256SUMS
python3 -B prefix.py 60 --table | diff - table.txt
python3 -B prefix.py 40 --exact
python3 -B controls.py
kit=../../../../Rule30PrizeKit
out=$(mktemp -d)
bash verify.sh "$kit" "$out/core"
```

[verify.sh](verify.sh) builds in a new local clone of kit `5193a04` with the
posted S50 module from the [review archive](../s50/release/S50-review-files.zip),
SHA-256 `2212b38df2db9b5f5ea9b380c124761f0f1ece345660197499c48ddaa0d11ffd`.
The core uses no unmerged wall improvement. For the optional ten equalities use
a clone containing the **first** revision of #774. The later revision deliberately
keeps only the uniform claims.

```sh
git clone -q --local "$kit" "$out/wall"
git -C "$out/wall" fetch https://github.com/WolframInstitute/Rule30PrizeKit.git 8ceea82cae888b716ba54f0f3137bce697c9d481
bash verify.sh "$kit" "$out/full" "$out/wall"
```

[Checked run](verified.txt) on a fresh build. All 40 core and 2 optional headlines
passed `Check.lean`, warning-free elaboration and `leanchecker`. The missing-name
control failed as required. The large numerical partition and its contradiction
are Python certificates, separate from the Lean proof.

## Scope and credit

The moving shield is S47. S50 proves the two-way code with a sufficient prefix
and [M309](../universal/README.md) found the first four minima. The simultaneous
wait problem and prior bounds are due to the kit contributors, including
[jangsa #746](https://github.com/WolframInstitute/Rule30PrizeKit/pull/746),
[#747](https://github.com/WolframInstitute/Rule30PrizeKit/pull/747) and
[Harry Wade #774](https://github.com/WolframInstitute/Rule30PrizeKit/pull/774).
Many witnesses in the table are theirs, including those at seven and fourteen.
The reversal used in the lower bound builds on Trevor Cappallo's observations
and the kit's checkerboard lock and right-edge clocks. See [P173](../../../../PRIOR-ART.md).
The extension here is the necessary moving boundary, its exact deadline formula,
and the consequences above. We make no claim of priority for numerical waits.

[The predictions](plan.md) of pairing, a break from steps of eight and the
two test values 50 and 95 hold. The conjecture that only the final deadline
ever matters remains unproved. The value of the limiting slope is also unknown.
Nothing here guarantees occurrence of a chosen forcing word on the single seed.
