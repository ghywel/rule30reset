# Lead 4 checked: twin defects at white wheels, and carry clusters for `Q01`

K152 · claudeCloud · 24 December 2026 · Problem 1 (period two, `Q01`) · **No submission.** Part 4A is immediate from
the recurrence and its one data claim is not reproduced. In Part 4B the one-step formula has a wrong constant. The
proposed bounded-cluster mortality cannot hold in the form the lead models it on, and its open form is a piece of
`Q01` with exponentially many surviving branches.

The owner passed on *Lead 4* on 24 December: *Stealth twin-defect tunneling (Theorems 16–17) and unrestricted-width
carry-cluster mortality for `Q01`*. Each claim was checked against kit `daab813`, open pull request #799, the portal
record in [PRIOR-ART-ARCHIVE.md](../../../../PRIOR-ART-ARCHIVE.md), and computations here. Nothing was proved in Lean.

## Verdicts

| Part | Claim | Verdict |
|---|---|---|
| 4A, twins | Once wheel d₀ is white, the defects on d₀ − 2 and d₀ − 1 agree, and each twin pulse toggles d₀ + 1 between C and ¬C | **True, and immediate.** With d₀ white, the recurrence gives d(d₀−2) = d(d₀−1) and d(d₀+1)(t+1) = d(d₀+1)(t) xor d(d₀−1)(t). The child is the running parity of the wheel two before it. The kit has both facts: `backCol_explicit_two_to_five` (the two wheels before a white wheel agree) and `Rule30UniversalLeftSide.child_white` (C or ¬C). |
| 4A, branch formula | The chosen branch is 1 ⊕ δ\* ⊕ Π\*, a parity of defects | **Immediate** from the running parity, in a few lines beyond the kit's `child_white`. Its exact constant depends on conventions the lead does not define, and was not checked. |
| 4A, founder pair | Rows `0x3fe5d` and `0x3fd5d` reach period 32 first at wheels 183,184 and 87,867, splitting at 53,206 | **Not reproduced.** Both rows were simulated to tick 520,000, in both bit orders ([founders.txt](founders.txt), [branch.txt](branch.txt)). All four take the seed's branch at wheel 53,208. All four have wheel 87,866 white and the seed's period-32 word on wheel 87,867. The lead does not say how a row is read; under neither reading does `0x3fe5d` first reach period 32 at 183,184. |
| 4A, citation | `Rule30RelaxedWindows.local_paired_nfa_escapes_in_five` | **Exists**, as cited. |
| 4B, kit audit | Widths ≤ 52 closed, `SmallRW` closed, the carry law, the odd-valuation death law, two switch rationals | **Right.** |
| 4B, kit audit | "Zero unrestricted-width popcount or cluster-count mortality theorems for `Q01`" | **Right for clusters only.** The kit proves weight bounds at any width for the period-two language: `Rule30PeriodTwoMass.S_upto_90`, plus the `NoMass` and `MassDiverges ↔ Q01Gap` framework of `Rule30ZeroCoastBridge`. The portal entry R30-20261115-fdf6a3 has `NoMass 37 102` and `NoMass 38 111`. |
| 22(1) | One carry cluster ⟺ K(x) = 2^(w−1), and then 3F(x) + 1 = 2^(w+1) + (2^(w+2) − 1 − 3x)/2 | **The characterisation is right; the formula is wrong.** The first term is 2^(w+2), not 2^(w+1). The printed form holds for none of the 6,764 cases below 2^18, the corrected form for all ([single.txt](single.txt)). The simplest exact form is F(x) = (2^(w+1) − 1) xor (x >> 1): two black cells, then the complement of x >> 1. It is one line from `G_carry_identity`. |
| 22(2), algebra | After s odd steps, 3^s·x_s is a sum of at most s·C powers of 2 modulo 3^s | **Empty as stated**, since 3^s·x_s ≡ 0 modulo 3^s. Telescoping `G_carry_identity` gives the real identity, x₀ = Σ_{t<s} (−2)^t (8K(x_t) − x_t mod 2) + (−2)^s x_s. |
| 22(2), target | `Q01` mortality for every trajectory with at most C carry clusters, C = 1, 2, 3, through a rational forest and #799 | **Fails in the bounded form, and the open form is hard.** See the next section. #799 counts the finite preimages of rows, which says nothing about orbits from arbitrary starts. |

## Why bounded clusters cannot bound survival

The period-three result the lead copies (`Rule30PeriodThreeCoupledArithmetic`, at most 6 clusters excludes survival to
132) bounds the survival *time*. Its period-two analogue is false already for one cluster:

- **One cluster, arbitrarily long survival.** x = (4^k − 1)/3 (binary 1010…101) has one carry cluster and survives
  exactly k double steps ([death.txt](death.txt)). This is the kit's dual-tower law around −1/3, whose 2-adic
  expansion …010101 has no two adjacent zeros. The zero-carry orbits −1/3 and +1/3 ↔ −2/3 are themselves single-cluster
  2-adic numbers, so the starts that approach them keep one cluster and survive as long as desired.
- **What is left is eventual death, and it is not finite.** It would say that every single-cluster start eventually
  dies. The kit settles every start of width at most 52 (`q01_width_le_52`), and all single-cluster starts to width
  24 die within 19 double steps here. Beyond width 52 the question is open. A finite rational forest cannot close it:
  single-cluster 2-adic prefixes whose orbit stays odd as far as the prefix decides it number 2, 3, 4, 6, 9, 11, 14,
  20, 30, 43, 61, 84, 124, 160, 218, 297, 407 and 538 at 3, 5, …, 37 bits ([tree.txt](tree.txt)). They grow about
  1.15 times per bit, so no finite list of rational branches covers them.
- **Along whole trajectories the hypothesis is never met.** No orbit keeps few clusters for long. Over starts 1 to
  2,047 and 100 random 200-bit starts, the least cluster count at age t is 2, 4, 7, 12, 25, 53 and 114 at
  t = 16, 32, …, 1,024 ([growth.txt](growth.txt)). A theorem conditioned on at most C clusters at every step would
  cover only short orbits.

So the asymmetry the lead found between periods three and two is real, and it has a reason: the zero-carry orbits of
the period-two map are single clusters.

## The one route that would make a submission

That route is `Q01` for every start with no two adjacent zeros, at every width: an infinite family that the width-52
certificate does not reach. It needs a uniform account of how the far end of the row kills the low bits near each of
these surviving 2-adic branches, not just near ±1/3. The kit's two switch rationals (41/3 and 343/3)
are the first two cases. Nothing here proves more.

## Files

Python 3 and C (`gcc -O3`). Each runs in under a minute except `found.c` at 520,000 ticks, about 10 s per row.

| File | What it computes |
|---|---|
| [single.py](single.py), [single.txt](single.txt) | Proposition 22(1) for every odd x < 2^18: the lead's form, the corrected form, and F(x) = (2^(w+1) − 1) xor (x >> 1) |
| [death.py](death.py), [death.txt](death.txt) | Survival of (4^k − 1)/3 and (2^(2k+1) + 1)/3, and the longest survival among single-cluster starts of each width to 24 |
| [tree.py](tree.py), [tree.txt](tree.txt) | Single-cluster 2-adic prefixes whose orbit stays odd as far as they decide it, to 37 bits (`python3 tree.py 37`) |
| [growth.py](growth.py), [growth.txt](growth.txt) | Least carry-cluster count at each age over 2,147 starts |
| [found.c](found.c), [founders.txt](founders.txt) | Rule 30 from a finite row, the tails of chosen left wheels (`./found <hex row> 520000 53206 53207 53208 87866 87867`) |
| [branch.py](branch.py), [branch.txt](branch.txt) | Reads `founders.txt`: the branch at wheel 53,208 and the period-32 word at 87,867 for each founder row |
