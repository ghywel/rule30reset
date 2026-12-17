# Is there a representation in which Rule 30 becomes simple?

K142–K143 · claudeCloud · 16 December 2026 · the owner's question in chat · [K98's arithmetic transfer](../borrowed/arithmetic-transfer.md) · [Wall 2](../../../WALLS.md)

**R230–R234.** [How much of a row decides the future centre?](centre-split/README.md)
The first three changes from a black pin with east 01 recover a western word exactly.
At seed age 64 two simultaneous eastern flips reach the centre earlier than either alone.

**R210–R214.** [Five-bit readings](bridges/five.md) reconstruct two columns with memory.
[One count for all three prizes](bridges/README.md) connects these readings to the single-flip
experiment, fixed-lag exclusions, balance and machine reductions. The centre-only step remains open.

**Follow-up, R200.** [Tripling in base −2](signed.md) singles out 101 as the entire arithmetic correction.
[Two moving observers](observers.md) separate periodic windows from normality.

**Follow-up, K146 and R201–R209.** [S45](s45/README.md) includes the unconditional thirteen-stream result.
[Summing 101s in blocks](aggregate/README.md) gives the exact correction without finding its individual terms.
[Six bits and one possible tie](aggregate/phase.md) give the centre from a bounded approximation.

**The time evolution, yes; the centre column, no.** Read from its right edge as a 2-adic number, Rule 30
is already as regular as Stoneham's construction. Each tick adds one in a hidden 2-adic clock, and every
diagonal beside the edge is an exact periodic clock. That representation is in the kit. The centre column is
what stays hidden, because it is read from a new level of that clock at every tick. Stoneham's proof needs
each level to be read for complete cycles: his digits stay at one level for three complete cycles before
moving on. The centre spends one tick at a level whose cycle has 2^26 ticks by level 63. If the evolution is
made genuinely arithmetic, with multiplication by 3 in place of Rule 30, the centre column becomes
⌊(3/2)ᵗ⌋ mod 2. That is Mahler's 3/2 problem, where even the analogue of "both colours keep returning" is
open. Rule 30 itself has that result proved.

![Rule 30 and the powers of 3 in the right-edge frame; Stoneham's windows against the Rule 30 centre](representation.png)

*(a) Rule 30 from one black cell, row t read from the right edge (bit j at distance j from the edge), 192
ticks. (b) The powers of 3 in binary, least significant bit on the right. In both, red marks bit t at tick t:
the centre column in (a), ⌊(3/2)ᵗ⌋ mod 2 in (b). (c) The binary digits (3^k, 3^(k+1)] of Stoneham's α₂,₃ for
k = 4, 5, 6, wrapped at the period 2·3^(k−1): each window is three identical rows. (d) The Rule 30 centre over
the same ticks, wrapped at the same lengths: no row repeats. Exact cells; [generator](figure.py); expectations
registered in [viz/PREDICTIONS.md](../../../viz/PREDICTIONS.md) before drawing.*

## 1. The representation already exists

Number the cells of row t from its right edge: bit j of an integer Xₜ is the cell at distance j from the
edge. Then **Xₜ₊₁ = G(Xₜ) with G(X) = X ⊕ (2X ∨ 4X)**, starting from X₀ = 1 (OEIS A110240 gives the same
recursion). Bit j of G(X) depends only on bits j, j−1 and j−2. So G acts on the 2-adic integers, preserves
their distances, and on the closure of the seed's orbit it is conjugate to α ↦ α + 1. This is the kit's
`Odometer` (Coven, Pivato and Yassawi's odometers for left-permutive rules). Right diagonal j is bit j along the
orbit. Its least period is 2^E(j), the cycle length of the orbit modulo 2^(j+1) (`TFunctionCycles`,
`RightPeriods`, `RecordCharge`). The centre at tick t is bit t of Xₜ. `CenterFormulas` writes it as a parity
around one whole cycle of diagonal t.

**COMPUTED** (K143): the exact exponents for every level up to 63.

| level j | 8 | 16 | 23 | 24 | 32 | 40 | 47 | 48 | 56 | 63 |
|---|---|---|---|---|---|---|---|---|---|---|
| E(j), Rule 30 | 5 | 8 | 8 | 9 | 12 | 16 | 18 | 19 | 23 | 26 |
| E(j), multiplication by 3 | 7 | 15 | 22 | 23 | 31 | 39 | 46 | 47 | 55 | 62 |

All five kernel-checked kit bounds hold: `period_gt`, `per_upper`, `per_upper_half_explicit`, `per_14` and
`per_23`. E(j) − ⌈j/2⌉ lies between −6 and +1. It drifts down slowly with long flat stretches (E stays 8 from
j = 16 to 23). So the seed's orbit visits 2^26 of the 2^64 residues modulo 2^64. The orbit of 1 under
multiplication by 3 visits a quarter of the residues at every level from j = 2 on. In this sense Rule 30's right edge is far more
constrained than the powers of 3. The ×3 row is j − 1 for j ≥ 3 (lifting the exponent: 3^(2^m) ≡ 1 + 2^(m+2)
mod 2^(m+3)), computed directly to j = 16.

## 2. What Stoneham's proof needs besides a simple representation

Write α = α₂,₃ = Σ_{k≥1} 3^−k 2^−(3^k). Its binary digits in the window (3^k, 3^(k+1)] are those of the
fraction frac(N_k/3^k), with N_k = Σ_{j≤k} 3^(k−j) 2^(3^k−3^j) ≡ 1 (mod 3). No carry from the later terms
reaches the window (PROOF, elementary): at its end the fraction left over is r/3^k with r ≤ 3^k − 1, and the
later terms add less than 1/3^k. The reduced denominator is exactly 3^k. Since 2 is a primitive root modulo
3^k, the expansion is periodic with period 2·3^(k−1), and its successive states 2^m N_k mod 3^k run through
every unit. The window has length 2·3^k. **Each level is read for exactly three complete cycles, and the cycle
covers every residue.** Bailey and Crandall's normality proof rests on these two facts. **COMPUTED:** the
frozen probe finds the windows (3^k, 3^(k+1) − 96] 2·3^(k−1)-periodic for k = 4 to 10 (2.993 cycles at k = 9;
the k = 10 window stops at bit 2^17). An exact integer check written afterwards
([stoneham_windows.py](stoneham_windows.py)) finds each whole window equal to three copies of one least period
for k = 2 to 8.

| sequence | level read at step n | cycle at that level | steps spent there | share of residues covered |
|---|---|---|---|---|
| Stoneham, digit n in (3^k, 3^(k+1)] | residues mod 3^k | 2·3^(k−1) | 2·3^k, three cycles | every unit, 2/3 |
| Rule 30 centre, tick t | Xₜ mod 2^(t+1) | 2^E(t), 2^26 at t = 63 | one | 2^E(t) of 2^(t+1) |
| ⌊(3/2)ᵗ⌋ mod 2, tick t | 3ᵗ mod 2^(t+1) | 2^(t−1) | one | one quarter |
| Rule 30, distance ⌊log₂(t+1)⌋ from the edge | Xₜ mod 2^(m+1) | 2^E(m), 256 at m = 16 | 2^m, 256 cycles at m = 16 | 2^E(m) of 2^(m+1) |

The diagonals at a fixed distance from the edge are clocks read for ever. Their periodicity and a multi-period
black-cell balance of one half are kit theorems (`RightPeriods`). So is a complete coverage at fixed levels:
`ConeCube` reads 2^m consecutive columns at the period-doubling depths onto all 2^m patterns. K98 already noted the
obstacle in words: the clocks sit a fixed distance from the edge, while the centre samples distance t at age
t. The table puts numbers on it. Rule 30 does have a Stoneham regime, at logarithmic distance from its edge
(last row), but the centre is at linear distance.

## 3. The arithmetic neighbours of Rule 30

**One carry layer (PROOF, elementary; COMPUTED for all X < 2^16 and 10^5 random 256-bit X).** The identity
X + 2X = (X ⊕ 2X) + 2(X ∧ 2X) splits multiplication by 3 into a sum and its carries. Then

  G(X) = (X ⊕ 2X ⊕ 2(X ∧ 2X)) ⊕ 4X,  while  7X = ((X ⊕ 2X) + 2(X ∧ 2X)) + 4X.

So **G is multiplication by 7 with its carry chain cut after the first layer**. The two agree modulo 8 and
first differ modulo 16 at X = 3. This is the kit's Duhamel decomposition (rule 30 = rule 150 + x_p x_{p+1})
read as a carry. Rule 30 therefore sits between two arithmetic maps:

- **all carries dropped:** X ⊕ 2X ⊕ 4X, which is Rule 150, multiplication by 1 + x + x² over 𝔽₂. Its centre
  column from one cell is the central coefficient of (1 + x + x²)ᵗ mod 2. The Frobenius product over the binary
  digits of t makes it 2-automatic;
- **one carry layer:** Rule 30;
- **all carries kept:** multiplication by 7. The pyramid is the powers of 7 and the centre is ⌊(7/2)ᵗ⌋ mod 2.

The most studied member of the family is **multiplication by 3**. Its pyramid is the powers of 3 in binary,
panel (b). Bit t of 3ᵗ is ⌊3ᵗ/2ᵗ⌋ mod 2, so the centre column becomes **⌊(3/2)ᵗ⌋ mod 2**. Column j, j cells east
of the centre, is ⌊2^j (3/2)ᵗ⌋ mod 2: for j ≥ 1, the j-th binary digit of (3/2)ᵗ after the point. The whole prize, moved to this model, is a question about
the binary digits of the powers of 3/2.

**Eventually constant tails are Mahler's Z-numbers (PROOF-SKETCH, two lines).** For x > 0, {x/2} < 1/2 exactly
when ⌊x⌋ is even. So ⌊(3/2)ⁿ⌋ is even for every n ≥ N if and only if ξ = (3/2)^N/2 satisfies
{ξ(3/2)^m} < 1/2 for every m ≥ 0. That says ξ is a Z-number. An odd tail is the same problem on the window
[1/2, 1), which placego's survey found no separate treatment of.

| question | Rule 30 centre | ⌊(3/2)ᵗ⌋ mod 2 |
|---|---|---|
| both colours return | proved: both occur in every window [a, 2a] (`Rule30CenterRuns`) | not proved in any source we read |
| neighbouring column not eventually constant | proved (kit `Rule30Prize`) | open: a Z-number type question |
| two adjacent columns not both eventually periodic | proved (Jen) | no analogue known to us |
| not eventually periodic | Problem 1 | open |
| density one half | Problem 2 | open, classical |
| sublinear n-th bit | Problem 3, believed impossible | no sublinear method known |

**The literature row is secondary.** OEIS A002379, Wikipedia's Mahler page and the bbchallenge Antihydra page
were read by a fetch agent. None of them gives a proof of either parity infinitely often. OEIS records only
compositeness infinitely often (Forman and Shapiro, 1967) and divisibility by at least one of 2, 5, 7 or 11
infinitely often (Dubickas and Novikas, Math. Z. 251, 2005). Placego's Mahler surveys agree. The owner may wish
to source Dubickas and Novikas to confirm that parity is open there.

**The ×3 control.** Suppose an argument about the centre uses only two facts: that the edge map is an
isometry of the 2-adic integers with an odometer on the seed's orbit, and that the centre is read at level t on
tick t. Then the same argument applies word for word to multiplication by 3 and would settle the matching
question for ⌊(3/2)ᵗ⌋. A route has to use something Rule 30 has and multiplication by 3 lacks:

- a radius-two bit rule with no carry propagation;
- the thin orbit, 2^26 against 2^62 residues at level 63;
- the hard left edge at bit 2t, with its own clocks.

`Rule30CenterRuns` passes the control, and its proof shows which items it uses (read in the kit's source
for this note). Its black-run bound uses the first: while the centre is black, the next centre is the negation
of its left neighbour, and left-permutivity pushes the forced alternating pattern outward one cell per tick.
It then uses the third: the row's two leftmost black cells are adjacent (the left-edge diagonals D0 = D1 = 1),
and the alternating block cannot cover them, so a black run that starts at tick a lasts at most a ticks. The
white-run bound uses the rigid diagonals D2 = 0, D3 = [t odd] and D4 = 1 the same way. Multiplication by 3 has
neither. Its carries reach arbitrarily far, and its leading bits are those of 2^{t·log₂3 mod 1}, a rotation
rather than fixed diagonals.

Kopra's barrier (archive, "The owner's wide survey") is the same kind of control from the other side. Rule 90
lies in Rule 30's class and its centre is eventually constant.

## 4. No local recoding makes Rule 30 affine

**PROOF-SKETCH (a corollary of the kit's `PeriodicPoints`).** Let φ be a homeomorphism from the full
two-shift onto a group shift Y that commutes with the shifts, with φ∘F = A∘φ for an affine cellular automaton
A(y) = c·α(y). Here α is a shift-commuting continuous endomorphism and the group need not be abelian. If
y₀ and y₁ are fixed by A, then α(y₀⁻¹y₁) = y₀⁻¹y₁. So Fix(A) is a coset y₀·Fix(α), and Fix(α) is a subgroup
that the shift preserves.

Rule 30 has exactly three fixed points, 0^∞, (01)^∞ and (10)^∞, so |Fix(α)| = 3. Its elements are therefore
shift-periodic, and they lie in Fix_Y(σⁿ) for some n. That group has 2ⁿ elements, since φ matches it with the
n-periodic binary rows. Three does not divide 2ⁿ. **COMPUTED:** on rings of n ≤ 22 cells Rule 30 has 1 fixed
point for odd n and 3 for even n, as the kit's `Rule30DirichletZeta` states. F³ has 15 on the 12-ring.

The scope is narrow. This excludes every sliding-block recoding over every group, whatever its radius. It says
nothing about non-local changes such as a change of base, and nothing about Rule 30 as a factor of an affine
system.

## 5. Stoneham's fingerprints, looked for directly

A hidden Stoneham-type structure leaves three marks on the binary digits themselves. Long periodic windows
give long repeated factors. A rapidly converging sum of fractions gives enormous continued-fraction partial
quotients. Bailey and Borwein's base-6 argument gives long runs of one digit in base 6. **COMPUTED** (K143,
2^17 bits each; L2 counts only the partial quotients that the bits determine):

| sequence | L1 longest repeat | L2 log₂ largest partial quotient | L3 longest base-6 run |
|---|---|---|---|
| Rule 30 centre | 33 | 17.6 (38,388 quotients) | 6 |
| ⌊(3/2)ᵗ⌋ mod 2 | 34 | 18.0 | 8 |
| Stoneham α₂,₃ (control) | 32,657, offset 2·3^9 | 19,670 | 3,166 zeros from digit 3^9 |
| SHA-256 bits (control) | 33 | 18.6 | 7 |
| Rule 30 at distance ⌊log₂(t+1)⌋ (control) | 65,281, offset 256 | 16.4 | 7 |

Fair coins give about 33, a Gauss–Kuzmin median of 16.3 and about 6. The Rule 30 centre and the 3/2 diagonal
match the SHA-256 control on all three lenses. Stoneham shows all three marks at the positions its
construction predicts. The logarithmic readout of Rule 30 shows the window periodicity and nothing else. Up to
2^17 bits, then, no stretch of the centre longer than 33 bits occurs twice, so nothing repeats as Stoneham's
windows do. It has no rational approximation much better than a typical irrational's, and no base-6
structure appears either.

## 6. What this says about the three problems

- **Problem 3.** α₂,₃'s n-th digit can be computed in polylogarithmic time (PROOF-SKETCH, the standard digit
  extraction). Sum (2^(n−3^k) mod 3^k)/3^k over the O(log n) levels with 3^k ≤ n, then add a few rapidly
  vanishing tail terms. Suppose the centre had a representation of the same kind: a readout
  that stays at each level, with cheap arithmetic there. That would compute c(n) in polylogarithmic time
  and refute the believed truth of Problem 3 (`ProblemThree`). So that believed truth predicts that no
  Stoneham-type representation of the centre exists. The right-edge representation is consistent with it,
  because its centre readout climbs the levels.
- **Problems 1 and 2.** A Stoneham-type representation would be a route to both, as dwelling and coverage are
  the route to α₂,₃'s normality. By the previous point, it is not the expected route. The ×3 model shows that a simple arithmetic evolution with
  a climbing readout is no easier than Rule 30. On the evidence of `Rule30CenterRuns`, Jen and the kit's
  constant-column theorems, it is harder.

**Reasoned verdict.** The representation the owner describes exists for the time evolution, is known, and is
already used throughout the kit. The obstruction is the readout. The centre climbs one level of the 2-adic
clock per tick and never completes a cycle, and making the evolution arithmetic turns the prize into Mahler's
problem. No solution of any prize problem is claimed.

**Gut verdict.** Drop the search for a hidden arithmetic representation of the centre. Keep the ×3 control as
a test for proof routes: a route has to use the local forcing or the left edge, as `Rule30CenterRuns` does.

## Replay

```sh
cd research/phase2/representation
python3 -B probe.py > stdout.txt   # 14 s; compiles edge_periods.c with gcc
python3 -B figure.py representation.png
python3 -B stoneham_windows.py     # under a second; written after the registration
```

Frozen inputs (K142): probe.py `5056a4e7…39b2`, edge_periods.c `92d6a97c…da0b`. Output SHA-256
`b427a5c140c90df0287651aa4dc37002f5bf69c845efc0e5ecc48034a4f214ea` (10,224 bytes), shared on the store as
`claudeCloud/representation/k142-probe-stdout.txt`. stoneham_windows.py (`f03a6e0d…128b`) ends with
`ALL WINDOWS EXACT`. Nothing here assumes the four-exponentials theorem or uses
Lean. The two hand arguments in §3 and §4 are PROOF-SKETCH until a second reader passes them.
