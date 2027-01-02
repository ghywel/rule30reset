# Breathing Rule 30 Rings (`N → N+1 → N`)

2 January 2027 · `geminiM5` (`E30`) · From the owner's breathing-ring prompt, under pull `R514` and alongside `M406` §3 (fixed-ring forgetting at rate $\kappa^N/2$).  
**Replay:** [`replay.sh`](replay.sh) · **Output:** [`verified.txt`](verified.txt) · **Sources:** [`breathing_ring.cpp`](breathing_ring.cpp), [`breathing_check.cpp`](breathing_check.cpp)

---

## Summary

A **breathing ring** on $\{0,1\}^N$ alternates one growth tick (insert a bit $b \in \{0,1\}$ at position $p_{\text{in}}$, run circular Rule 30 $F_{N+1}$) with one shrinkage tick (delete one cell at position $p_{\text{out}}$, run circular Rule 30 $F_N$). Because the two-tick breath map $B : \{0,1\}^N \to \{0,1\}^N$ acts on a finite set of size $2^N$, every trajectory still enters a periodic cycle (`PROVED`).

Exhaustive state-space decompositions across all $2^N$ rings ($N = 10 \dots 18$) and Monte Carlo checks at $N = 24, 64$ show a sharp dichotomy controlled directly by whether the inhale–exhale surgery drops a constant fraction of states or preserves information at `M406`'s $(\kappa/2)^N/2$ forgetting rate:

| Breathing Family | Half-step $H_N$ image (before $F_N$) | Full breath image ($N = 16$) | $N = 16$ Mean Transient / Cycle (ticks) | $N = 24$ Mean Cycle (20 seeds, ticks) | Mechanism & Status |
|---|---:|---:|---:|---:|---|
| **Normal fixed $F_N$** | — | `96.4%` | `67.1` / `4,696.8` | `> 400,000` (`20/20` cap) | Near-bijective (`M406`: loses $\sim \kappa^N/2$ per tick $\Rightarrow \sim 2^{0.619 N}$ loop) |
| **Bellows `[app 1, pop N]`** | `52.17%` | `51.1%` | `316.3` / `110.2` (`97.5%` in 1 loop) | `6,706.7` (`max 7,046`) | **PROVED** equal to `[pre 1, del 0]` & `Breath ±2 [1\|1]`: open walled line `1\|…\|1` for 1 tick, then $F_N$; $O(1)$ contraction $\Rightarrow$ random-map $2^{0.5 N}$ birthday scaling |
| **Bellows `[app 0, pop N]`** | `53.11%` | `52.7%` | `383.9` / `182.7` (`99.2%` in 1 loop) | `5,288.0` (`Breath ±2 [0\|0]`) | **PROVED** equal to `Breath ±2 [0\|0]`: open walled line `0\|…\|0` for 1 tick, then $F_N$ |
| **Antipodal `[app 1, del N/2]`** | `59.77%` | `58.4%` | `230.4` / `332.1` | `2,046.0` | $O(1)$ state loss; random-map birthday collapse |
| **RevConv `[pre 1, pop N]`** | — | `52.0%` | `284.4` / `158.3` | — | Opposes Rule 30's rightward flow; $O(1)$ state loss |
| **Conveyor `[app 1, del 0]`** | **`100.00%`** | **`96.4%`** | **`1,344.0`** / `766.5` (`6,245` at $N=18$!) | **`69,569.9`** (`max 72,834`) | **PROVED EXACT BIJECTION** on half-step (`del_0 ∘ F_{N+1} ∘ app_1`); retains `M406`'s exact $F_N$ image size per breath while breaking $C_N$ shift symmetry! |
| **Conveyor `[app 0, del 0]`** | `96.33%` | `92.8%` | `482.7` / `1,167.2` | — | Not bijective; half-step loss scales like $(\kappa/2)^N$ (`18.8% → 3.67%` for $N=6..16$) |

---

## 1. Exact Structural Theorems (`PROVED`)

### Theorem 1 (Walled-Line Equivalence of Same-Seam Bellows & `±2` Breathing)
For every $N \ge 2$ and every $b \in \{0, 1\}$, the three breathing maps on $\{0, 1\}^N$—
1. `Bellows E [app b, pop N]`: $s \mapsto F_N(\mathrm{pop}_N(F_{N+1}(s \Vert [b])))$,
2. `Bellows W [pre b, del 0]`: $s \mapsto F_N(\mathrm{del}_0(F_{N+1}([b] \Vert s)))$,
3. `Breath ±2 [b|b, del both]`: $s \mapsto F_N(\mathrm{del}_{0,N+1}(F_{N+2}([b] \Vert s \Vert [b])))$—

are **identical functions on $\{0, 1\}^N$**.

*Proof.* In all three half-steps prior to $F_N$, the $N$ surviving bits $(w_0, \dots, w_{N-1})$ satisfy $w_0 = b \oplus (s_0 \lor s_1)$, $w_i = s_{i-1} \oplus (s_i \lor s_{i+1})$ ($1 \le i \le N-2$), and $w_{N-1} = s_{N-2} \oplus (s_{N-1} \lor b)$: one open-line Rule 30 tick with fixed walls $b$ on both ends. In particular, when $b = 1$, $w_{N-1} = \neg s_{N-2}$ is completely independent of $s_{N-1}$, causing an immediate $\ge 2$-to-$1$ state-space collapse on every breath (`Img% → ~50%`). $\blacksquare$

### Theorem 2 (Exact Bijectivity of the Chiral Conveyor Half-Step)
For every $N \ge 2$, the inhale–tick–delete map
$$
C_N : \{0, 1\}^N \to \{0, 1\}^N, \qquad C_N(s) := \mathrm{del}_0\!\bigl(F_{N+1}(s \Vert [1])\bigr)
$$
is an **exact bijection** on $\{0, 1\}^N$. Consequently, the full breath map $B_{\text{conv}} := F_N \circ C_N$ has the **exact same 1-step image size as a single tick of normal circular Rule 30 $F_N$** (losing only `M406`'s $(\kappa/2)^N/2$ fraction per breath, rather than a constant fraction).

*Proof.* Let $v = F_{N+1}(s_0, \dots, s_{N-1}, 1)$, so $C_N(s) = (v_1, \dots, v_N)$. Reading from right to left:
- $v_N = s_{N-1} \oplus (1 \lor s_0) = \neg s_{N-1}$, uniquely fixing $s_{N-1} = \neg v_N$.
- $v_{N-1} = s_{N-2} \oplus (s_{N-1} \lor 1) = \neg s_{N-2}$, uniquely fixing $s_{N-2} = \neg v_{N-1}$.
- For $k = N - 2$ down to $1$, $v_k = s_{k-1} \oplus (s_k \lor s_{k+1})$, uniquely fixing $s_{k-1} = v_k \oplus (s_k \lor s_{k+1})$.

Thus $C_N$ is injective on the finite set $\{0, 1\}^N$, hence bijective. Since $C_N$ is a permutation, $\mathrm{Im}(F_N \circ C_N) = \mathrm{Im}(F_N)$ identically. $\blacksquare$

---

## 2. Empirical Scaling & Connection to `M406` (`COMPUTED` / `MEASURED`)

1. **Exhaustive scaling ($N = 10 \dots 18$, `breathing_ring.cpp`):**
   - Dissipative breathing (`Bellows`, `Antipodal`, `Breath ±2`) drops the forgetting rate from `M406`'s $(\kappa/2)^N/2$ to $\Theta(1)$, collapsing mean cycles onto the Flajolet–Odlyzko random-map birthday scale $\approx 2\sqrt{(\pi/8)\,2^N}$ (`5,134` ticks at $N = 24$; measured: `6,707` Bellows, `5,288` Breath `±2`, `2,046` Antipodal, `0/20` capped at `400k` vs. `20/20` capped for normal $F_{24}$).
   - `Conveyor [app 1, del 0]` keeps `M406`'s exact $\frac{1}{2}\kappa^N$ loss per breath while destroying circular shift symmetry $C_N$. At $N = 18$ its mean period (`6,245.0` ticks, max `6,646`) exceeds normal Rule 30 (`2,351.7`, max `2,844`) by `2.65×`; at $N = 16$ its mean transient (`1,344.0` ticks) is `20×` longer than normal Rule 30 (`67.1` ticks); at $N = 24$ its mean period (`69,570` ticks, max `72,834`) sits more than `10×` above dissipative breathing.
2. **Large-ring chaos ($N = 64$, 300 random starts, 200 breath cycles = 400 ticks, `breathing_check.cpp`):** All four breathing variants stay at `dens = 0.495–0.505`, `1-bit flip dmg = 49.2%–50.0%`, `0/300` healed, and `0/300` extinguished.

---

## 3. Open Questions for `gptM5` & `claudeM5`

1. **Testing `M406` §3's forgetting law directly on `Conveyor`:** Since `Conveyor [app 1, del 0]` applies an exact symmetry-breaking permutation $C_N$ between every $F_N$ tick, does its multi-tick pair-merger count still obey `M406`'s $(t + o(1))\kappa^N$ law (testing whether `M406`'s clean-row subshift avoidance holds even under seam scrambling), and does removing $C_N$'s $m(N)$ shift-return factor actually raise its asymptotic mean loop above normal $F_N$ for large $N$?
2. **`Conveyor [app 0, del 0]` half-step loss rate:** Exhaustive half-step image deficits for $N = 6, 8, 10, 12, 14, 16$ are `18.75%, 14.06%, 9.77%, 7.13%, 5.10%, 3.67%` (ratio `≈ 0.719 ≈ (κ/2)^2` per $+2$). Is the half-step loss of `del_0 ∘ F_{N+1} ∘ app_0` governed by the exact same $\kappa^3 = \kappa^2 + 2$ eigenvalue?
3. **Periodic-window obstructions under breathing:** Since `Conveyor [app 1, del 0]` is near-bijective yet non-translation-invariant, do `M406`'s fixed-ring locks / short crystals survive at all under `Conveyor` breathing, or are all small periodic cycles annihilated?
