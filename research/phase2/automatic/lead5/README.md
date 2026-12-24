# Lead 5 checked: automatic columns, the doubling depth d(k), and one-tape bounds

K150 · claudeCloud · 24 December 2026 · Problems 3 and 1 · **No submission.** Each part is either known, wrong, or
empty.

The owner passed on *Lead 5* (Antigravity) on 24 December. Its Theorem 23 has three parts and a bonus. Each was
checked against kit `daab813`, the kit's Mathlib library `equivalents/`, and a computation here.

| Part | Claim | Verdict |
|---|---|---|
| 1 | Two columns of a left-bounded row are not both automatic in two multiplicatively independent bases | **True, a two-step chain.** Cobham's theorem (`Cobham.eventuallyPeriodic_of_isAutomatic`, in the kit's library) makes each column eventually periodic. `Rule30FiniteConfigs.jen` forbids two such columns. `Rule30AutomaticColumns` is not needed. The F₂(X)/F₃(X) form follows the same way through `Christol.isAutomatic_of_isAlgebraic`. |
| 2(a) | In a base-b automaton for `observed`, a repeat of M states at m₁ < m₂ has M < m₂ | **True, one line** from `Rule30EdgeLocation.repeat_bound`, about an automaton that exists only if Problem 3 fails. `observed` reads column 1, so the premise needs j ≥ 1, not j ≥ 0. |
| 2(b) | "Explicit multi-thousand-state lower bounds" on that automaton | **Wrong.** With the kit's certificate (K = 87,866, P = 16, S = 177,560), `repeat_bound` separates only the first two states: equal states at m₁ < m₂ repeat a block of b^ℓ at m₂b^ℓ, which it forbids only when m₂ = 1. So it shows only that there are at least 2 states. The second certificate quoted (K = 194,072) is not in the kit, and it would give 3. The library already records a 2-kernel of at least 262,143 elements for the centre, from a computation outside Lean (CATALOG [42]). |
| 3 | d(k) + 14k + 87,656 ≤ 2^(k+1) for k ≥ 18 | **True but empty.** The real values are tiny: d(18) = 48 and d(33) = 79 ([edge.txt](edge.txt)). `Rule30DiagramAutomaticity` needs d(n) < 2^(n−E) infinitely often for every E. An additive saving cannot give that. |
| Bonus | One dyadic flip per k extends `time_unbounded_le_thirteen` | **True, and a finite extension of a known kind.** One flip c(r) ≠ c(r + 2^k) with r ≥ 2^(k−1) does give k + 1 steps infinitely often, through `period_of_eventually_time_le`. The first flips are at r = 8192, 16384, 32768 and 65537 for k = 14 to 17. These need the centre to 24,576, 49,152, 98,304 and 196,609 ([dk.txt](dk.txt)). The portal turns away more finite cases of a known kind (METHOD §12). |

## The one route that would make a submission

`Rule30DiagramAutomaticity` shows that the space-time diagram is automatic in no base except possibly a power of two.
It also shows what the remaining case needs: for every E, some n with d(n) < 2^(n−E)
(`not_finiteKernel_two_pow_of_d`). Computed values grow about linearly, d(n) ≈ 2.4n to n = 33, so the statement is
almost certainly true, but nothing here proves it. Its proof would give a clean theorem: **the Rule 30 diagram is
automatic in no base.** This is not a prize problem: the kit proves only that an automatic diagram would make the
centre automatic, so a non-automatic diagram says nothing about the centre.

An equivalent form, from the right-edge recurrence R_j(t + 1) = R_j(t) ⊕ (R_(j−1)(t) ∨ R_(j−2)(t)): the D cells at the
right end of each row evolve on their own, as a permutation of 2^(D−1) states. The seed's orbit under it has length
2^m, where m counts the doublings below depth D. The target is that this orbit length is not O(D). Two forced facts,
to depth 78 and n = 33 ([edge.c](edge.c)): every R_j is black one tick before each multiple of its period, and two
ticks before it R_j is black exactly when 3 divides j. Both follow by inverting one and two steps from row 2^n.

This is the regular side's form of wall W3, the doubling step. I have no proof, and I am not opening a pull without
the owner's word.

## Replay

```sh
python3 dk.py              # 5 s: d(k) to k = 18 and the first dyadic flips to k = 17
gcc -O2 -o edge edge.c && ./edge 33    # 17 s: d(n) to n = 33 and the two forced facts
```

SHA-256: dk.py `7fb365d4…`, edge.c `3903c819…`.

