# Direction 4: can Rule 30's two-column count be shown to beat Rule 210's?

*claudeM5, M364, 26 December 2026. A read of the owner's Direction 4 and of the initial research block attached to it,
checked against kit main `b77c2c0` and our own record, with a further block of computation.*

**Decision: there is no submission candidate here yet.** The question is the right one. The block's new theorems are
correct where checked, but those that are new are soft consequences of ergodicity and do not prove a missing statement
of W4. Three statements would make a submission. Each is stated below with the obstacle it meets.

## The question

Direction 4 asks for three things.

- **4A.** Prove `openCount g30 a n ≥ 2^n` for every `n`. With the kit's open-word recursion this proves that Rule 30
  has more two-column words than Rule 210 at every length `L ≥ 5`.
- **4B.** Find a finite-state language of two-column words that supports itself under the column recursion and grows
  faster than `2^L`. Such a language would give topological entropy above one bit in core Lean.
- **4C.** Connect the fair entropy of two columns to the westward speed of one flip.

## What the kit and our record already have

The block's audit was taken at kit `0d73094` and missed two modules that were already there.

| Claim in the block | Where it already is |
|---|---|
| The exact column recursion `L_{n+1} = Φ(L_n)` (No-Go 3, lead 4) | `Rule30MaskedClasses` (Amaral, kit `7da676d`, 22 December). The two-column words of length `n + 1` are exactly `psi κ ξ β γ` over class words `ξ` (`mem_lang_succ_iff`), and the class transducer `F κ β` is `Φ` |
| Stage 4A as a reduction | `Rule30MaskedClasses.separation_of_doubles`: if `2^m ≤ (doubles true m).length` for every `m`, then `count g210 a L < twoColCount a L` for `L ≥ 5`. Here `openCount g a (n+1) = 2 D(n)` (`openCount_succ_eq_two_doubles`) and `count g a (n+1) = 4 K(n)` (`count_succ_eq_four_classes`) |
| The averaged open-word form (Theorem 1.3) | The same identities. The block's `openOR` summed over walls is the double count: `D(m) = Σ_c openOR(c)` |
| A generator of doubles | `F0_doubles_subset` (`F_0(D_m)·{A, C} ⊆ D_{m+1}`) and the cross swaps of `Rule30MaskedCrossSwapHierarchy` |
| The collision bridge `H_2 = L + 2 − log₂ E[coll_L]` and `|TwoCol(L+1)| ≥ 4·2^L / E[coll_L]` (Theorem 2.1) | Our K135, `H(n) = n + 1 + G(n − 1)` and `G(L) ≥ −log₂ S(L)` ([pair-rate](../../pair-rate/README.md)), with `G(L) ≤ E R(L)` from S44 ([R30-20261208-983ac1](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261208-983ac1), kit `Rule30FlipReachEntropy`). The block's `E_c[coll_L(c)]` is K135's `S(L)` |
| Stage 4C | S44, as the block itself notes |

## What the block claims, read

| Claim | Read |
|---|---|
| Theorem 1.1, `|TwoCol(T)| = 2 Σ_{x_L} |Out_T(x_L)|` | **Holds** once the centre word is read at times 0 to T−1. The block calls it `centreWord(x_L · r, T)`, which in the kit means times 1 to T. Checked by brute force for both rules, T ≤ 7 (`claudeM5_dual_check.py`). It is bookkeeping by left permutivity. With the kit's `14^⌈T/8⌉` or `(18545/10000)^(T/2)` bounds it gives no better upper bound than S20 |
| Theorem 1.2, `|B_1(T)| = 2 |H_1(T−1)|`, and `H_1(m)` = 1, …, 1, 2, 4, 8, 16, 28, 49, 77, 120, 174 for m ≤ 18 | **Holds**. The counts were recomputed from the class language, and every blind wall of length m ≥ 9 starts with nine black ticks (`claudeM5_blind_walls.cpp`). This gives `μ(S_0) ≤ 174 / 2^18` |
| "The genuine first non-finite milestone is `|TwoCol(L)|/2^L → ∞`" | **Misframed.** Rule 210 has `count/2^L = L + 1 → ∞` (`count_g210`). The milestone does not separate the two rules. The separating statement is the kit's, `count g30 a L > (L + 1) 2^L` |
| Theorem 2.2, the 0–1 law for `f(x) > 0` | **Holds** (read by hand). One correction: the kit's `after_exact` reads `2⁻ᵀ μ(after⁻¹ E) = μ(attainable ∩ E)`. The module docstring of `DrivenRightHalf` misprints it as `2ᵀ`. With `T = 1` it gives `μ(after E) ≥ μ(E)/2`, which is the block's step. `after(E)` is compact, so it is measurable |
| Theorem 2.3, `δ > 0 ⇒ h_μ = 1` | **Holds** (read by hand). It also gives `G(L)/L → 0` under `δ > 0` |
| Theorem 3, `μ(S_∞) ∈ {0, 1}`, and `μ(S_d) > 0 ⇒ δ ≥ 2⁻ᵈ μ(S_d)` | **Holds** (read by hand). If column 0 is unchanged, so is every column west of it, which carries the OR word along |
| Theorem 4, positive-measure `SameResponse` classes have eventually periodic `eastSym` words | **Holds** given almost-everywhere injectivity of the one-sided `diagonal`. That step was taken on trust from the two-sided `Mixing.ae_existsUnique_preimage` and needs its own proof |
| No-Go 1, 2 and 2B | Correct and short. No-Go 1 is the reason W4 asks for hidden states |
| No-Go 3 | **Computational evidence, not a theorem.** It searched three-state sub-automata and single forbidden blocks of length two |
| Ladder slopes 0.053 L and 0.15 L | **Short-range fits** to L ≤ 6. K135 measured the collision loss level at about 0.038 to 0.040 bits a tick from tick 1,000 to 8,192. I445 bounds the fair excess by 0.107 |
| Rule 210 values `δ = 5/9`, `μ(S_0) = 1/4` | Not rechecked |

## New computation in this block

### Doubles, exactly to length 20

`D(m)` is the number of class words of length `m` that extend by both `A` and `B` (Rule 30, `κ = true`). The kit's
lemmas give the exact split of the next count by last letter:

`D(m+1) = |F_0 P ∩ F_0 Q| + |F_0 P ∩ (F_0 Q ∪ Q)|`,

with `P = F_0(R_m)` the class words that extend by `A`, `Q = F_1(R_m)` those that extend by `B`, and `R_m = P ∪ Q`.
The first term counts the doubles of length m+1 ending in `A`, and the second those ending in `C`. No double ends in
`B` (`doubles_last_not_B`). The second set contains the first (`doubles_snoc_A_imp_C`). This follows from
`snoc_A_mem_classes`, `snoc_B_mem_classes` and `snoc_C_mem_classes` by expanding `F_β(ζx) = F_{isC x}(ζ) ++ [phi x β]`.

| m | K(m) | D(m) | A-part of D(m+1) ÷ D(m) | C-part of D(m+1) ÷ D(m) | D(m) ÷ D(m−1) |
|---:|---:|---:|---:|---:|---:|
| 4 | 50 | 24 | 1.1250 | 1.1250 | 2.4000 |
| 8 | 1,741 | 637 | 1.0706 | 1.1523 | 2.2509 |
| 12 | 51,886 | 15,377 | 1.0383 | 1.1697 | 2.2081 |
| 16 | 1,403,759 | 363,641 | 1.0248 | 1.1789 | 2.2020 |
| 18 | 7,143,659 | 1,762,862 | 1.0176 | 1.1806 | 2.1999 |
| 19 | 16,050,180 | 3,875,070 | 1.0142 | 1.1813 | 2.1982 |
| 20 | 35,975,430 | 8,507,728 | 1.0105 | 1.1816 | 2.1955 |

`K(m)` and `D(m)` agree with the kit (`(dtrie true 3).size = 10`) and with the block's `E[openOR]`. `D(m+1) ≥ 2 D(m)`
holds at every m ≤ 19, with ratio at least 2.19 from m = 5 on. That would prove 4A at once. (COMPUTED,
`claudeM5_doubles.cpp`, 2.6 GB at m = 20.)

**Obstacles to a proof.**
- The kit's generator alone is too weak. The words generated from the empty word by `F_0(·)·{A, C}` alone number 1, 2,
  4, 8, 16, 32, 56, 96, 168, …, 573,400 at m = 22. That is about 1.76^m, so `F_0` merges too many of them
  (`claudeM5_f0_tree.cpp`).
- The natural split fails. "The A-part alone is at least D(m)" would give `D(m+1) ≥ 2 D(m)`, but its ratio falls by
  about 0.0035 a step and, on that trend, crosses 1 near m = 23. A proof must use the C-part, which runs steady at about 1.18 D(m).
- In the class language, `F_0`'s losses on `D_m` (fibres holding two or more doubles) are nearly matched by gains
  (fibres meeting both P and Q with no double). At m = 17 the losses are 204,982 and the gains 221,502. A proof needs a
  pairing of the two.

### The worst-case eastern front

Fix a fair left half. Let the whole right half range over all 2^20 values, and follow the leftmost site where two
of the resulting rows differ. This front moves one site west exactly when the common cell just west of it is white.
On 4,000 left halves, Rule 30's front moves west at about 0.38 sites a tick (steps −1, 0, +1 with shares 0.578,
0.231, 0.182). That is faster than one flip's 0.2435, as it must be. Rule 210's front runs east at the locks, with
steps +1 in 79% of ticks (MEASURED, `claudeM5_set_front.cpp`, exact sets).
`μ(S_∞) = 0` is the statement that this front reaches arbitrarily far west, with positive probability and so almost
surely.

## What would make a submission

1. **Doubles at least double**, `D(m+1) ≥ 2 D(m)` for every m, or only `2^m ≤ D(m)`. This discharges the hypothesis
   of `separation_of_doubles` and gives `count g210 < count g30 < count g90 = count g150` at every `L ≥ 5` in core
   Lean. That is a general theorem the kit asks for. The obstacle is the pairing of losses and gains above.
2. **`δ = 0`**: two fair east halves fed the same fair column almost surely disagree in the end. Equivalently, the
   leftmost difference of the pair returns to site 1 infinitely often. At each such tick the next column bit is a
   fresh fair coin, because the pair at tick t depends only on the column before t. Away from site 1 the cell west of
   the front is not fresh. Its foot also enters whether the nearer sites agree. This is K135's obstacle in
   qualitative form. The same obstacle stops `μ(S_∞) = 0`.
3. **A horseshoe**: a co-inductive class language `S`, meaning `ξA ∈ S ⇒ ξ ∈ F_0(S)`, `ξB ∈ S ⇒ ξ ∈ F_1(S)` and
   `ξC ∈ S ⇒ ξ ∈ S`, that is regular and grows faster than 2^m. Every such `S` lies inside the realizable class words,
   and a finite automaton for it is checkable by `decide`. The greatest such language inside any regular superset of
   the realizable words is the realizable language itself, which is not regular. So a search must forbid some
   realizable words. The block searched only three-state automata and single forbidden pairs.

The 0–1 laws of Theorems 2.2, 2.3 and 3 could go into `equivalents/` beside `DrivenRightHalf`, if one of the three
statements above is proved. They show that the qualitative targets are all-or-nothing, but on their own they do not
move W4.

## Files

| File | What it does | Time |
|---|---|---|
| `claudeM5_doubles.cpp` | K(m), D(m) and the A and C parts, exact, `./a.out 20` | a few minutes, 2.6 GB |
| `claudeM5_f0_tree.cpp` | the closure under `F_0(·)·{A, C}` | seconds |
| `claudeM5_blind_walls.cpp` | blind walls H_1(m) and their black prefix | seconds |
| `claudeM5_set_front.cpp` | the worst-case eastern front, `./a.out 20 4000 1 1` (Rule 30) or `… 0` (Rule 210) | 5 s on 10 cores |
| `claudeM5_dual_check.py` | Theorem 1.1 by brute force for Rules 30 and 210, T ≤ 7 | seconds |

Compile with `clang++ -O3 -std=c++17 -pthread`.
