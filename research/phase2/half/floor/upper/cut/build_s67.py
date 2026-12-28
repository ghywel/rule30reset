"""Build the streamlined S67 kit cut from stock Rule30PrizeKit (d21a0ec) and the R458/R459 tables.

Generates two files in this directory:
  1. `lower_patch.diff` — minimal patch to `Rule30BulkLowerDensity.lean` that generalizes
     `patch_bound` into `patchSum` + `patch_sum_bound` (preserving `patch_bound` verbatim)
     and exposes its existing wave/edge/noZeroRun helpers for reuse.
  2. `Rule30BulkDensityPrices.lean` — standalone core-Lean 4.35 module importing only
     `Rule30BulkLowerDensity`, containing all 20 public theorems of S67:
     - Exact single-row and 2D conservation + zero-table 1/2 upper prices (`1001`, `111`).
     - Sharp nine-white lower price (`13/28` + `36 Z(0^9)`), `outsideBoth` stability, cap 8,
       and period-5 column pairs (via the fast zero-match `Nat.sub` accumulator).
     - Cap-9 floor `17/38`, direct stability (`cap9_stability`), and `wave38Row` attaining
       both `cap9` and `nine_window_balance` (`wave38_nine_windows`).
     - Molina `3/5` stability (`molina_stability`) and strict drops for both vertically
       periodic (`molina_strict_of_not_dvd_five`) and moving-diagonal periodic / settled
       western strips (`molina_strict_of_diag_period`).
     - Sharp `11100` upper price (`bulk_upper_11100_price`, `bulk_upper_no_11100`) and
       attaining 1-tick wave `ring17Row` (`ring17_no_11100`, `ring17_attains`).
"""
from difflib import unified_diff
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
UPPER = HERE.parent
CAPS = UPPER.parent / "caps"
REPO = HERE.parents[5]
KIT_LOWER = REPO / "Rule30PrizeKit/lean/Ruliology/CellularAutomata/Rule30BulkLowerDensity.lean"

sys.path.insert(0, str(CAPS))
import check as ck  # type: ignore
import price as pr  # type: ignore


def make_lower_patched():
    src = KIT_LOWER.read_text()

    old_pb_start = "/-- Integer potentials on patches of two rows bound the black count from below."
    old_pb_end = "/-- No `L` adjacent zeros among the low `W` bits of `r`. -/"
    i0 = src.index(old_pb_start)
    i1 = src.index(old_pb_end)

    new_pb = """/-- Total weight of two-row patches of width `W + 1` whose top-left cells lie in the
`K × N` rectangle `[p, p + K) × [S, S + N)`. -/
def patchSum (W : Nat) (w : Nat → Nat → Nat) (x : Int → Bool) (p : Int)
    (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => patchSum W w x p S K n + sumBelow (fun i =>
      w (encRowAt x (S + n) (p + i - 1) (W + 1))
        (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) K

/-- General two-row patch telescoping bound. A patch is a word `r` of `W + 1` cells and the
word below it, `stripStep (W + 1) a z r`, for the outside parents `a` and `z`. `h` is charged
to each word, and `g` to the two `W`-cell words that neighbouring patches share. Any
inequality `lhs + h + g_west ≤ rhs + h_next + g_east` on every allowed patch telescopes across
the `K × N` rectangle with boundary error at most `T * K + U * N`. -/
theorem patch_sum_bound (W T U : Nat) (lhs rhs : Nat → Nat → Nat)
    (allowed : Nat → Bool) (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), allowed r.val = true → ∀ a z : Bool,
      allowed (stripStep (W + 1) a z r.val) = true →
        h (stripStep (W + 1) a z r.val) ≤ T ∧
        g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
        lhs r.val (stripStep (W + 1) a z r.val) +
          h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
        rhs r.val (stripStep (W + 1) a z r.val) +
          h (stripStep (W + 1) a z r.val) +
          g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (seen : ∀ n ≤ N, ∀ i < K, allowed (encRowAt x (S + n) (p + i - 1) (W + 1)) = true) :
    patchSum W lhs x p S K N ≤ patchSum W rhs x p S K N + T * K + U * N := by
  let row (n i : Nat) := encRowAt x (S + n) (p + i - 1) (W + 1)
  let edge (n i : Nat) := encRowAt x (S + n) (p + i - 1) W
  have enc (n i : Nat) : EncAt x (W + 1) (S + n) (p + i - 1) (row n i) := encAt_encRowAt ..
  have low (n i : Nat) : row n i % 2 ^ W = edge n i := by
    refine encAt_unique (x := x) (t := S + n) (j := p + i - 1) (K := W)
      ⟨Nat.mod_lt _ (Nat.two_pow_pos W), fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_mod_two_pow, (enc n i).2 k (by omega)]; simp [hk]
  have high (n i : Nat) : row n i / 2 = edge n (i + 1) := by
    refine encAt_unique (x := x) (t := S + n) (j := p + (i + 1 : Nat) - 1) (K := W)
      ⟨by have := (enc n i).1; rw [Nat.pow_succ] at this; omega, fun k hk => ?_⟩ (encAt_encRowAt ..)
    rw [Nat.testBit_div_two, (enc n i).2 (k + 1) (by omega)]; congr 1; omega
  have cell (n i : Nat) (hn : n < N) (hi : i < K) :
      h (row (n + 1) i) ≤ T ∧ g (edge n (i + 1)) (edge (n + 1) (i + 1)) ≤ U ∧
      lhs (row n i) (row (n + 1) i) + h (row n i) + g (edge n i) (edge (n + 1) i) ≤
        rhs (row n i) (row (n + 1) i) + h (row (n + 1) i) +
          g (edge n (i + 1)) (edge (n + 1) (i + 1)) := by
    have next := encAt_unique (encAt_step (enc n i)) (enc (n + 1) i)
    have := checked ⟨row n i, (enc n i).1⟩ (seen n (by omega) i hi) _ _ (by
      rw [next]; exact seen (n + 1) (by omega) i hi)
    simp only [next] at this
    rwa [low, low, high, high] at this
  have line (n : Nat) (hn : n < N) (k : Nat) (hk : k ≤ K) :
      sumBelow (fun i => lhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row n i)) k + g (edge n 0) (edge (n + 1) 0) ≤
      sumBelow (fun i => rhs (row n i) (row (n + 1) i)) k +
        sumBelow (fun i => h (row (n + 1) i)) k + g (edge n k) (edge (n + 1) k) := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell n k hn (by omega)).2.2
      simp only [sumBelow]; omega
  rcases K with _ | K
  · have hz (f : Nat → Nat → Nat) (n : Nat) : patchSum W f x p S 0 n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [patchSum, sumBelow, ih]
    simp [hz]
  have total (n : Nat) (hn : n ≤ N) :
      patchSum W lhs x p S (K + 1) n + sumBelow (fun i => h (row 0 i)) (K + 1) ≤
      patchSum W rhs x p S (K + 1) n + sumBelow (fun i => h (row n i)) (K + 1) + U * n := by
    induction n with
    | zero => simp [patchSum]
    | succ n ih =>
      have := ih (by omega); have := line n (by omega) (K + 1) (Nat.le_refl _)
      have := (cell n K (by omega) (by omega)).2.1
      simp only [patchSum, row, Nat.mul_succ] at *; omega
  rcases N with _ | N
  · simp [patchSum]
  have last (k : Nat) (hk : k ≤ K + 1) : sumBelow (fun i => h (row (N + 1) i)) k ≤ T * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih =>
      have := ih (by omega); have := (cell N k (by omega) (by omega)).1
      simp only [sumBelow, Nat.mul_succ]; omega
  have := total (N + 1) (Nat.le_refl _); have := last (K + 1) (Nat.le_refl _)
  omega

/-- Constant patch weight sums to `c * (K * N)`. -/
theorem patchSum_const (W c : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun _ _ => c) x p S K N = c * (K * N) := by
  have hrow (k : Nat) : sumBelow (fun _ => c) k = c * k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ih => rw [sumBelow, ih, Nat.mul_succ]
  induction N with
  | zero => simp [patchSum]
  | succ n ih => rw [patchSum, ih, hrow, Nat.mul_succ, Nat.mul_add]

/-- The least-significant patch bit sums to `pooled`. -/
theorem patchSum_black (W : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => r % 2) x p S K N = pooled x p S K N := by
  have hbit (n i : Nat) :
      encRowAt x (S + n) (p + i - 1) (W + 1) % 2 = (evol x (S + n) (p + i)).toNat := by
    have h0 := (encAt_encRowAt x (W + 1) (S + n) (p + i - 1)).2 0 (by omega)
    rw [Nat.testBit_zero, show p + (i : Int) - 1 + 1 + (0 : Nat) = p + i by omega] at h0
    rw [← h0]
    rcases Nat.mod_two_eq_zero_or_one (encRowAt x (S + n) (p + i - 1) (W + 1)) with e | e <;>
      simp [e]
  have hrow (n k : Nat) :
      sumBelow (fun i => encRowAt x (S + n) (p + i - 1) (W + 1) % 2) k =
        score (fun j => evol x (S + n) (p + j)) k := by
    induction k with
    | zero => rfl
    | succ k ihk => rw [sumBelow, score, ihk, hbit]
  induction N with
  | zero => rfl
  | succ n ih => rw [patchSum, pooled, ih, hrow]

/-- Pointwise addition of patch weights distributes over `patchSum`. -/
theorem patchSum_add (W : Nat) (f g : Nat → Nat → Nat) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    patchSum W (fun r s => f r s + g r s) x p S K N =
      patchSum W f x p S K N + patchSum W g x p S K N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [patchSum, patchSum, patchSum, ih]
    have hrow (k : Nat) :
        sumBelow (fun i =>
          f (encRowAt x (S + n) (p + i - 1) (W + 1))
            (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1)) +
          g (encRowAt x (S + n) (p + i - 1) (W + 1))
            (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) k =
        sumBelow (fun i =>
          f (encRowAt x (S + n) (p + i - 1) (W + 1))
            (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) k +
        sumBelow (fun i =>
          g (encRowAt x (S + n) (p + i - 1) (W + 1))
            (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) k := by
      induction k with
      | zero => rfl
      | succ k ihk => simp only [sumBelow, ihk]; omega
    rw [hrow]; omega

/-- Scaling a patch weight factors out of `patchSum`. -/
theorem patchSum_scale (W c : Nat) (f : Nat → Nat → Nat) (x : Int → Bool) (p : Int)
    (S K N : Nat) :
    patchSum W (fun r s => c * f r s) x p S K N = c * patchSum W f x p S K N := by
  have hrow (n k : Nat) :
      sumBelow (fun i =>
        c * f (encRowAt x (S + n) (p + i - 1) (W + 1))
          (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) k =
      c * sumBelow (fun i =>
        f (encRowAt x (S + n) (p + i - 1) (W + 1))
          (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ihk => rw [sumBelow, sumBelow, ihk, Nat.mul_add]
  induction N with
  | zero => simp [patchSum]
  | succ n ih => rw [patchSum, patchSum, ih, hrow, Nat.mul_add]

/-- Integer potentials on patches of two rows bound the black count from below. A patch is a word
`r` of `W + 1` cells and the word below it, `stripStep (W + 1) a z r`, for the outside parents `a`
and `z`. `h` is charged to each word, and `g` to the two `W`-cell words that neighbouring patches
share. Only words that satisfy `allowed` are checked, so `allowed` must hold for every word of the
padded rectangle. -/
theorem patch_bound (W P Q T U : Nat) (allowed : Nat → Bool) (h : Nat → Nat) (g : Nat → Nat → Nat)
    (checked : ∀ r : Fin (2 ^ (W + 1)), allowed r.val = true → ∀ a z : Bool,
      allowed (stripStep (W + 1) a z r.val) = true →
        h (stripStep (W + 1) a z r.val) ≤ T ∧ g (r.val / 2) (stripStep (W + 1) a z r.val / 2) ≤ U ∧
        P + h r.val + g (r.val % 2 ^ W) (stripStep (W + 1) a z r.val % 2 ^ W) ≤
          Q * (r.val % 2) + h (stripStep (W + 1) a z r.val) +
            g (r.val / 2) (stripStep (W + 1) a z r.val / 2))
    (x : Int → Bool) (p : Int) (S K N : Nat)
    (seen : ∀ n ≤ N, ∀ i < K, allowed (encRowAt x (S + n) (p + i - 1) (W + 1)) = true) :
    P * (K * N) ≤ Q * pooled x p S K N + T * K + U * N := by
  have hb := patch_sum_bound W T U (fun _ _ => P) (fun r _ => Q * (r % 2))
    allowed h g checked x p S K N seen
  rwa [patchSum_const, patchSum_scale, patchSum_black] at hb

"""
    src = src[:i0] + new_pb + src[i1:]

    expose = [
        ("private def noZeroRun ", "def noZeroRun "),
        ("private theorem noZeroRun_of_noWhiteRunOn ", "theorem noZeroRun_of_noWhiteRunOn "),
        ("private def edgeIndex ", "def edgeIndex "),
        ("private theorem sumBelow_cycle ", "theorem sumBelow_cycle "),
        ("private theorem site_add ", "theorem site_add "),
        ("private def wave ", "def wave "),
        ("private theorem wave_shift ", "theorem wave_shift "),
        ("private theorem wave_evol ", "theorem wave_evol "),
        ("private theorem wave_no_white_run ", "theorem wave_no_white_run "),
        ("private theorem wave_pooled ", "theorem wave_pooled "),
        ("private theorem paired_columns_no_white_run ", "theorem paired_columns_no_white_run "),
    ]
    for old, new in expose:
        assert src.count(old) == 1, f"expected 1 occurrence of {old!r}, got {src.count(old)}"
        src = src.replace(old, new)

    return src


def pack_chunks(vals, bits, chunk):
    assert min(vals) >= 0 and max(vals) < (1 << bits)
    return [
        sum(val << (i * bits) for i, val in enumerate(vals[s : s + chunk]))
        for s in range(0, len(vals), chunk)
    ]


def match_tree(chunks, var, lo, hi, indent="  "):
    if hi - lo == 1:
        return f"0x{chunks[lo]:x}"
    mid = (lo + hi) // 2
    return (
        f"(match Nat.blt {var} {mid} with\n"
        f"{indent}| true => {match_tree(chunks, var, lo, mid, indent + '  ')}\n"
        f"{indent}| false => {match_tree(chunks, var, mid, hi, indent + '  ')})"
    )


def id_tree(arr, var="x", indent="  "):
    if len(arr) == 1:
        return f"(Nat.beq {var} {arr[0]})"
    m = len(arr) // 2
    return (
        f"(match Nat.blt {var} {arr[m]} with\n"
        f"{indent}| true => {id_tree(arr[:m], var, indent + '  ')}\n"
        f"{indent}| false => {id_tree(arr[m:], var, indent + '  ')})"
    )


def make_prices_lean():
    toks9 = list(map(int, (CAPS / "nine.txt").read_text().split()))
    v9 = toks9[2 : 2 + 65536]
    h9 = toks9[2 + 65536 : 2 + 65536 + 131072]
    assert len(v9) == 65536 and len(h9) == 131072
    assert max(v9) <= 3734 < 4096 and max(h9) <= 4890 < 8192

    good_pairs = pr.dictionary()
    good_ids = sorted(ck.edge(r, s) for r, s in good_pairs)
    good_rs = sorted({ck.num(r) for r, _ in good_pairs})
    assert len(good_ids) == 104 and len(good_rs) == 104
    good_r_mask = sum(1 << r for r in good_rs)

    vc4 = pack_chunks(v9, 12, 4096)
    hc4 = pack_chunks(h9, 13, 4096)

    block_thms = []
    block_proofs = []
    for b in range(32):
        lo = b * 2048
        hi = lo + 2048
        g_in = [g for g in good_rs if lo <= g < hi]
        gaps = []
        c = lo
        for g in g_in:
            if g > c:
                gaps.append((c, g - c))
            c = g + 1
        if c < hi:
            gaps.append((c, hi - c))
        fn = "stepHi" if lo >= 32768 else "stepLo"
        snd = "foldBin_stepHi_sound" if lo >= 32768 else "foldBin_stepLo_sound"
        parts = [f"foldBin {fn} 11 {st} {ln} 0" for st, ln in gaps]
        parts += [f"stepGood {g} 0" for g in g_in]
        expr = parts[0]
        for pt in parts[1:]:
            expr = f"Nat.lor\n    ({expr})\n    ({pt})"
        block_thms.append(
            f"private theorem nineBlk_{b} :\n  ({expr}) = 0 := by decide +kernel"
        )
        plines = [
            f"private theorem nineBlockOK_{b} (r : Nat) (h1 : {lo} ≤ r) (h2 : r < {hi}) :",
            "    validNine r := by",
            f"  have h := nineBlk_{b}",
        ]
        n_parts = len(parts)
        for k in range(n_parts - 1, 0, -1):
            plines.append(f"  obtain ⟨h, hp_{k}⟩ := lor_eq_zero h")
        plines.append("  have hp_0 := h")
        idx = 0
        for st, ln in gaps:
            plines.append(f"  by_cases hg : {st} ≤ r ∧ r < {st + ln}")
            plines.append(f"  · exact {snd} hp_{idx} (by omega) (by omega) r hg.1 hg.2")
            idx += 1
        for g in g_in:
            plines.append(f"  by_cases hg : r = {g}")
            plines.append(f"  · subst hg; exact stepGood_sound hp_{idx}")
            idx += 1
        plines.append("  omega")
        block_proofs.append("\n".join(plines))

    nine_dispatch = "\n".join(
        f"  | {b} => exact nineBlockOK_{b} r (by omega) (by omega)" for b in range(32)
    )

    # cap9.txt (w = 12, 4096 v, 8192 h, P = 459, Q = 1026, T = 8607, U = 9206)
    k9, m9, a9, b9 = ck.tables(9)
    assert (k9, m9, len(a9), len(b9)) == (27, 3, 4096, 8192)
    assert max(a9) == 8607 and max(b9) == 9206
    good9 = ck.phases(9)
    mask9 = sum(1 << ck.edge(r, s) for r, s in good9)
    v9c = pack_chunks(a9, 14, 4096)[0]
    h9c0, h9c1 = pack_chunks(b9, 14, 4096)

    cap9_blks = "\n".join(
        f"private theorem cap9Blk_{b} : foldBin stepCap9 9 {b * 512} 512 0 = 0 := by decide +kernel"
        for b in range(8)
    )
    cap9_dispatch = "\n".join(
        f"  | {b}, _ => exact foldBin_stepCap9_sound cap9Blk_{b} (by decide) (r % 512) (by omega)"
        for b in range(8)
    )

    hMol5 = [
        9, 2, 7, 1, 6, 1, 7, 1, 9, 1, 3, 0, 4, 1, 4, 2,
        9, 2, 7, 0, 9, 4, 7, 3, 9, 1, 4, 0, 9, 4, 4, 2,
    ]
    gMol5 = [
        10, 11, 10, 11, 9, 2, 6, 2, 10, 3, 5, 3, 7, 1, 6, 0,
        11, 7, 8, 7, 6, 0, 6, 0, 8, 1, 5, 0, 7, 0, 7, 0,
        0, 0, 11, 11, 0, 0, 3, 0, 0, 0, 8, 5, 0, 0, 8, 0,
        11, 6, 0, 0, 6, 1, 0, 0, 11, 5, 0, 0, 7, 0, 0, 0,
    ]
    hZ11100 = [
        10, 0, 5, 0, 10, 3, 5, 3, 11, 1, 2, 0, 8, 2, 4, 2,
        11, 1, 5, 0, 11, 5, 5, 3, 11, 1, 2, 0, 9, 5, 4, 2,
    ]
    gZ11100 = [
        10, 9, 9, 9, 5, 1, 3, 1, 10, 7, 9, 7, 4, 0, 4, 0,
        10, 8, 7, 8, 7, 0, 7, 0, 7, 4, 6, 4, 10, 0, 9, 0,
        0, 0, 10, 10, 0, 0, 3, 1, 0, 0, 9, 7, 0, 0, 10, 0,
        10, 8, 0, 0, 7, 0, 0, 0, 10, 5, 0, 0, 10, 0, 0, 0,
    ]
    p_hMol5 = pack_chunks(hMol5, 4, 32)[0]
    p_gMol5 = pack_chunks(gMol5, 4, 64)[0]
    p_hZ11100 = pack_chunks(hZ11100, 4, 32)[0]
    p_gZ11100 = pack_chunks(gZ11100, 4, 64)[0]

    tmpl = """module

public import Ruliology.CellularAutomata.Rule30BulkLowerDensity

/-!
# What white and black runs cost in the black density of Rule 30

Two-sided bulk density bounds and sharp word prices on arbitrary `K × N` spacetime rectangles
`[p, p + K) × [S, S + N)` of any Rule 30 evolution. `B` denotes `pooled x p S K N`, and
`countWord W pat x p S K N` counts starts of the `W`-cell pattern `pat` in that rectangle.

1. Exact conservation and zero-table `1/2` upper prices (`row_imbalance_exact`,
   `bulk_imbalance_exact`, `bulk_upper_1001_price`, `bulk_upper_three_blacks_price`): a
   16-case four-cell identity shows `2 B + Z(0000) = K N + Z(1001)` up to `K + 2 N`, giving
   sharp upper density `1/2` without `1001` or `111` with no finite table.
2. Sharp nine-white lower price (`nine_window_price`, `nine_window_balance`,
   `bulk_lower_no_nine_whites`, `paired_columns_period_five`): unconditionally,
   `13 K N ≤ 28 B + 36 Z(0^9) + 63 K + 82 N`, attained by both `ether7Row` and `wave38Row`,
   sharpening the `13/28` floor from cap 7 to cap 8 and to period-5 column pairs.
3. Threshold drop at nine whites (`cap9_stability`, `bulk_lower_no_ten_whites`,
   `wave38_no_ten_whites`, `wave38_attains`, `wave38_nine_windows`): excluding ten adjacent
   whites gives the sharp floor `17/38` with direct patch stability around `wave38Row`.
4. Molina `3/5` stability and non-5-divisible period drops (`molina_stability`,
   `molina_strict_of_not_dvd_five`, `molina_strict_of_diag_period`): every width-5 patch outside
   the `11100` wave pays `1/15`, forcing strict ceiling drops `< 3/5 - 1/(15 P)` on vertically
   `P`-periodic strips and `< 3/5 - 1/(30 P)` on moving-diagonal `P`-periodic strips whenever
   `5 ∤ P` (in particular for every dyadic period `P = 2^e`).
5. Sharp `11100` upper price and `9/17` ceiling (`bulk_upper_11100_price`,
   `bulk_upper_no_11100`, `ring17_no_11100`, `ring17_attains`): unconditionally,
   `17 B ≤ 9 K N + 6 Z(11100) + 11 K + 10 N`; excluding `11100` drops the ceiling from `3/5`
   to the sharp `9/17`, attained by the travelling wave `ring17Row`.

None of these area inequalities settles the balance of a single column or the sign of the
western bias.
-/

public section

namespace Ruliology.CellularAutomata.Rule30BulkDensityPrices

set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_mul_right)
open Rule30ParametricStripCertificates (EncAt encAt_step encRowAt encAt_encRowAt testBit_encRowAt)
open Rule30BulkStationaryDensity (score pooled score_congr score_append score_upper)
open Rule30PaddedWords (encAt_unique)
open Rule30PairedColumnRuns (PerAll)
open Rule30BulkLowerDensity
  (NoWhiteRun NoWhiteRunOn patchSum patch_sum_bound patchSum_const patchSum_black
   patchSum_add patchSum_scale noZeroRun noZeroRun_of_noWhiteRunOn edgeIndex
   sumBelow_cycle site_add wave wave_shift wave_evol wave_no_white_run wave_pooled
   paired_columns_no_white_run)

/-! ### Word counts and shared utilities -/

/-- Count of occurrences of the `W`-cell pattern `pat` (`pat < 2^W`) starting inside the
`K × N` rectangle `[p, p + K) × [S, S + N)`. -/
@[expose] def countWord (W pat : Nat) (x : Int → Bool) (p : Int) (S K : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countWord W pat x p S K n + sumBelow (fun i =>
      if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) K

/-- No `W`-cell window starting in `[p, p + K) × [S, S + N)` equals `pat`. -/
@[expose] def NoWordOn (W pat : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) : Prop :=
  ∀ n < N, ∀ i < K, encRowAt x (S + n) (p + i - 1) W ≠ pat

private theorem encRowAt_mod_eq (x : Int → Bool) (t : Nat) (j : Int) (W V : Nat) (hVW : V ≤ W) :
    encRowAt x t j W % 2 ^ V = encRowAt x t j V := by
  refine encAt_unique (x := x) (t := t) (j := j) (K := V)
    ⟨Nat.mod_lt _ (Nat.two_pow_pos V), fun k hk => ?_⟩ (encAt_encRowAt ..)
  rw [Nat.testBit_mod_two_pow, (encAt_encRowAt x W t j).2 k (by omega)]
  simp [hk]

private theorem patchSum_word (W V pat mul : Nat) (hVW : V ≤ W + 1)
    (x : Int → Bool) (p : Int) (S K N : Nat) :
    patchSum W (fun r _ => if r % 2 ^ V = pat then mul else 0) x p S K N =
      mul * countWord V pat x p S K N := by
  induction N with
  | zero => simp [patchSum, countWord]
  | succ n ih =>
    rw [patchSum, countWord, ih, Nat.mul_add]
    congr 1
    clear ih
    induction K with
    | zero => simp [sumBelow]
    | succ k ihk =>
      rw [sumBelow, sumBelow, ihk, Nat.mul_add,
          encRowAt_mod_eq x (S + n) (p + k - 1) (W + 1) V hVW]
      split <;> simp

private theorem countWord_eq_zero_of_noWordOn {W pat : Nat} {x : Int → Bool} {p : Int}
    {S K N : Nat} (h : NoWordOn W pat x p S K N) : countWord W pat x p S K N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have h1 : countWord W pat x p S K n = 0 := ih (fun m hm => h m (by omega))
    have h2 : ∀ k ≤ K, sumBelow (fun i =>
        if encRowAt x (S + n) (p + i - 1) W = pat then 1 else 0) k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [sumBelow, ihk (by omega)]
        have hne := h n (by omega) k (by omega)
        simp [hne]
    simp [countWord, h1, h2 K (Nat.le_refl _)]

private theorem lor_eq_zero {a b : Nat} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := by
  have hb : ∀ i, a.testBit i = false ∧ b.testBit i = false := by
    intro i
    have hi := congrArg (fun n => n.testBit i) h
    change (a ||| b).testBit i = (0 : Nat).testBit i at hi
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    exact hi
  exact ⟨Nat.eq_of_testBit_eq fun i => by rw [(hb i).1, Nat.zero_testBit],
         Nat.eq_of_testBit_eq fun i => by rw [(hb i).2, Nat.zero_testBit]⟩

private theorem nat_land_eq_mod (x k : Nat) : Nat.land x (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hc) h

private def foldBin (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, r, n, acc =>
    match Nat.beq n 0 with
    | true => acc
    | false => f r acc
  | d + 1, r, n, acc =>
    match Nat.beq n 0 with
    | true => acc
    | false =>
      match Nat.beq n 1 with
      | true => f r acc
      | false =>
        let h := Nat.shiftRight n 1
        foldBin f d (Nat.add r h) (Nat.sub n h) (foldBin f d r h acc)

private theorem foldBin_sound (f : Nat → Nat → Nat) (P : Nat → Prop) (lo hi : Nat)
    (hstep : ∀ r, lo ≤ r → r < hi → ∀ acc, f r acc = 0 → acc = 0 ∧ P r) :
    ∀ d r n acc, n ≤ 2 ^ d → lo ≤ r → r + n ≤ hi → foldBin f d r n acc = 0 →
      acc = 0 ∧ ∀ j < n, P (r + j) := by
  intro d
  induction d with
  | zero =>
    intro r n acc hn hlo hhi h
    unfold foldBin at h
    by_cases h0 : n = 0
    · subst h0; rw [show Nat.beq 0 0 = true by decide] at h
      exact ⟨h, fun _ hj => by omega⟩
    · have h1 : n = 1 := by omega
      subst h1; rw [show Nat.beq 1 0 = false by decide] at h
      obtain ⟨ha, hp⟩ := hstep r hlo (by omega) acc h
      refine ⟨ha, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hp
  | succ d ih =>
    intro r n acc hn hlo hhi h
    unfold foldBin at h
    by_cases h0 : n = 0
    · subst h0; rw [show Nat.beq 0 0 = true by decide] at h
      exact ⟨h, fun _ hj => by omega⟩
    · rw [nat_beq_false h0] at h
      by_cases h1 : n = 1
      · subst h1; rw [show Nat.beq 1 1 = true by decide] at h
        obtain ⟨ha, hp⟩ := hstep r hlo (by omega) acc h
        refine ⟨ha, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hp
      · rw [nat_beq_false h1] at h
        have hhalf : Nat.shiftRight n 1 = n / 2 := by
          change n >>> 1 = n / 2; rw [Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
        have hn1 : Nat.shiftRight n 1 ≤ 2 ^ d := by rw [hhalf]; omega
        have hn2 : Nat.sub n (Nat.shiftRight n 1) ≤ 2 ^ d := by
          change n - Nat.shiftRight n 1 ≤ 2 ^ d; rw [hhalf]; omega
        obtain ⟨hmid, hright⟩ := ih (Nat.add r (Nat.shiftRight n 1))
          (Nat.sub n (Nat.shiftRight n 1)) (foldBin f d r (Nat.shiftRight n 1) acc)
          hn2 (by change lo ≤ r + Nat.shiftRight n 1; omega)
          (by change r + Nat.shiftRight n 1 + (n - Nat.shiftRight n 1) ≤ hi; rw [hhalf]; omega) h
        obtain ⟨ha, hleft⟩ := ih r (Nat.shiftRight n 1) acc hn1 hlo
          (by rw [hhalf]; omega) hmid
        refine ⟨ha, fun j hj => ?_⟩
        by_cases hjh : j < Nat.shiftRight n 1
        · exact hleft j hjh
        · have hj2 : j - Nat.shiftRight n 1 < Nat.sub n (Nat.shiftRight n 1) := by
            change j - Nat.shiftRight n 1 < n - Nat.shiftRight n 1; omega
          have := hright (j - Nat.shiftRight n 1) hj2
          rwa [show Nat.add r (Nat.shiftRight n 1) + (j - Nat.shiftRight n 1) = r + j by
            change r + Nat.shiftRight n 1 + (j - Nat.shiftRight n 1) = r + j; omega] at this

/-! ### 1. Exact conservation and zero-table `1/2` upper prices -/

private theorem cell_exact (b c d e : Bool) :
    (rule b c d).toNat + c.toNat + (!b && !c && !d && !e).toNat +
      (b || (!c && !d)).toNat =
    1 + (b && !c && !d && e).toNat + (c || (!d && !e)).toNat := by
  revert b c d e; decide

private theorem pair_to_three (a b c d e : Bool) (h : (a && !b && !c && d) = true) :
    (rule a b c && rule b c d && rule c d e) = true := by
  revert a b c d e; decide

private theorem encRowAt_four_eq (x : Int → Bool) (t : Nat) (q : Int) :
    encRowAt x t (q - 1) 4 =
      (evol x t q).toNat + 2 * (evol x t (q + 1)).toNat +
      4 * (evol x t (q + 2)).toNat + 8 * (evol x t (q + 3)).toNat := by
  have hbit (k : Nat) (hk : k < 4) : (encRowAt x t (q - 1) 4).testBit k = evol x t (q + k) := by
    have := (encAt_encRowAt x 4 t (q - 1)).2 k hk
    rwa [show q - 1 + 1 + (k : Int) = q + k by omega] at this
  have h0 : (encRowAt x t (q - 1) 4).testBit 0 = evol x t q := by
    simpa using hbit 0 (by decide)
  have h1 : (encRowAt x t (q - 1) 4).testBit 1 = evol x t (q + 1) := by
    simpa using hbit 1 (by decide)
  have h2 : (encRowAt x t (q - 1) 4).testBit 2 = evol x t (q + 2) := by
    simpa using hbit 2 (by decide)
  have h3 : (encRowAt x t (q - 1) 4).testBit 3 = evol x t (q + 3) := by
    simpa using hbit 3 (by decide)
  have hlt := (encAt_encRowAt x 4 t (q - 1)).1
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 4
  · match k, hk with
    | 0, _ => rw [h0]; cases evol x t q <;> cases evol x t (q + 1) <;>
        cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide
    | 1, _ => rw [h1]; cases evol x t q <;> cases evol x t (q + 1) <;>
        cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide
    | 2, _ => rw [h2]; cases evol x t q <;> cases evol x t (q + 1) <;>
        cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide
    | 3, _ => rw [h3]; cases evol x t q <;> cases evol x t (q + 1) <;>
        cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 4 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hp)]
    have hsum : (evol x t q).toNat + 2 * (evol x t (q + 1)).toNat +
        4 * (evol x t (q + 2)).toNat + 8 * (evol x t (q + 3)).toNat < 16 := by
      cases evol x t q <;> cases evol x t (q + 1) <;>
        cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsum hp)]

private theorem encRowAt_eq_zero4 (x : Int → Bool) (t : Nat) (q : Int) :
    (if encRowAt x t (q - 1) 4 = 0 then 1 else 0) =
      (!evol x t q && !evol x t (q + 1) && !evol x t (q + 2) && !evol x t (q + 3)).toNat := by
  rw [encRowAt_four_eq]
  cases evol x t q <;> cases evol x t (q + 1) <;>
    cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide

private theorem encRowAt_eq_nine4 (x : Int → Bool) (t : Nat) (q : Int) :
    (if encRowAt x t (q - 1) 4 = 9 then 1 else 0) =
      (evol x t q && !evol x t (q + 1) && !evol x t (q + 2) && evol x t (q + 3)).toNat := by
  rw [encRowAt_four_eq]
  cases evol x t q <;> cases evol x t (q + 1) <;>
    cases evol x t (q + 2) <;> cases evol x t (q + 3) <;> decide

private theorem encRowAt_eq_seven3 (x : Int → Bool) (t : Nat) (q : Int) :
    (if encRowAt x t (q - 1) 3 = 7 then 1 else 0) =
      (evol x t q && evol x t (q + 1) && evol x t (q + 2)).toNat := by
  have hbit (k : Nat) (hk : k < 3) : (encRowAt x t (q - 1) 3).testBit k = evol x t (q + k) := by
    have := (encAt_encRowAt x 3 t (q - 1)).2 k hk
    rwa [show q - 1 + 1 + (k : Int) = q + k by omega] at this
  have h0 : (encRowAt x t (q - 1) 3).testBit 0 = evol x t q := by
    simpa using hbit 0 (by decide)
  have h1 : (encRowAt x t (q - 1) 3).testBit 1 = evol x t (q + 1) := by
    simpa using hbit 1 (by decide)
  have h2 : (encRowAt x t (q - 1) 3).testBit 2 = evol x t (q + 2) := by
    simpa using hbit 2 (by decide)
  have hlt := (encAt_encRowAt x 3 t (q - 1)).1
  have hrec : encRowAt x t (q - 1) 3 =
      (evol x t q).toNat + 2 * (evol x t (q + 1)).toNat + 4 * (evol x t (q + 2)).toNat := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 3
    · match k, hk with
      | 0, _ => rw [h0]; cases evol x t q <;> cases evol x t (q + 1) <;>
          cases evol x t (q + 2) <;> decide
      | 1, _ => rw [h1]; cases evol x t q <;> cases evol x t (q + 1) <;>
          cases evol x t (q + 2) <;> decide
      | 2, _ => rw [h2]; cases evol x t q <;> cases evol x t (q + 1) <;>
          cases evol x t (q + 2) <;> decide
    · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 3 ≤ k by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hp)]
      have hsum : (evol x t q).toNat + 2 * (evol x t (q + 1)).toNat +
          4 * (evol x t (q + 2)).toNat < 8 := by
        cases evol x t q <;> cases evol x t (q + 1) <;> cases evol x t (q + 2) <;> decide
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsum hp)]
  rw [hrec]
  cases evol x t q <;> cases evol x t (q + 1) <;> cases evol x t (q + 2) <;> decide

/-- Exact single-row conservation law: blacks on row `t` and row `t + 1` over `[p, p + K)` plus
`#0000` on `[p - 1, p - 1 + K)` equal `K + #1001` up to one `{0, 1}` term at each end. -/
theorem row_imbalance_exact (x : Int → Bool) (t : Nat) (p : Int) (K : Nat) :
    score (fun i => evol x (t + 1) (p + i)) K + score (fun i => evol x t (p + i)) K +
      sumBelow (fun i => if encRowAt x t (p - 1 + i - 1) 4 = 0 then 1 else 0) K +
      (evol x t (p - 1) || (!evol x t p && !evol x t (p + 1))).toNat =
    K + sumBelow (fun i => if encRowAt x t (p - 1 + i - 1) 4 = 9 then 1 else 0) K +
      (evol x t (p - 1 + K) || (!evol x t (p + K) && !evol x t (p + K + 1))).toNat := by
  induction K with
  | zero => simp [score, sumBelow]
  | succ k ih =>
    simp only [score, sumBelow]
    rw [encRowAt_eq_zero4, encRowAt_eq_nine4, evol_succ]
    have hc := cell_exact (evol x t (p - 1 + k)) (evol x t (p + k))
      (evol x t (p + k + 1)) (evol x t (p + k + 2))
    rw [show p + (k : Int) - 1 = p - 1 + k by omega,
        show p - 1 + (k : Int) + 1 = p + k by omega,
        show p - 1 + (k : Int) + 2 = p + k + 1 by omega,
        show p - 1 + (k : Int) + 3 = p + k + 2 by omega,
        show p - 1 + ((k + 1 : Nat) : Int) = p + k by omega,
        show p + ((k + 1 : Nat) : Int) + 1 = p + k + 2 by omega,
        show p + ((k + 1 : Nat) : Int) = p + k + 1 by omega]
    omega

private theorem sumBelow_shift_eq (f : Int → Nat) (q : Int) (K : Nat) :
    sumBelow (fun i => f (q + i)) K + f (q + K) =
      f q + sumBelow (fun i => f (q + 1 + i)) K := by
  induction K with
  | zero => simp [sumBelow]
  | succ k ih =>
    simp only [sumBelow]
    rw [show q + 1 + (k : Int) = q + ((k + 1 : Nat) : Int) by omega]
    omega

/-- Exact two-sided 2D bulk conservation law for arbitrary Rule 30 rectangles:
`2 B + Z(0000)` and `K N + Z(1001)` differ by at most `K + 2 N`. -/
theorem bulk_imbalance_exact (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N + countWord 4 0 x p S K N ≤
      K * N + countWord 4 9 x p S K N + K + 2 * N ∧
    K * N + countWord 4 9 x p S K N ≤
      2 * pooled x p S K N + countWord 4 0 x p S K N + K + 2 * N := by
  have hsc_eq (y : Int → Bool) (q : Int) :
      score (fun i => y (q + i)) K = sumBelow (fun i => (y (q + i)).toNat) K := by
    induction K with
    | zero => rfl
    | succ k ihk => rw [score, sumBelow, ihk]
  have hrow_diff (t : Nat) :
      score (fun i => evol x (t + 1) (p + i)) K + score (fun i => evol x t (p + i)) K +
        sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 0 then 1 else 0) K ≤
      K + sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 9 then 1 else 0) K + 2 ∧
      K + sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 9 then 1 else 0) K ≤
      score (fun i => evol x (t + 1) (p + i)) K + score (fun i => evol x t (p + i)) K +
        sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 0 then 1 else 0) K + 2 := by
    have hr := row_imbalance_exact x t (p + 1) K
    have hcomb (q : Int) :
        (evol x (t + 1) q).toNat + (evol x t q).toNat ≤
          (evol x t q || (!evol x t (q + 1) && !evol x t (q + 2))).toNat + 1 ∧
        (evol x t q || (!evol x t (q + 1) && !evol x t (q + 2))).toNat ≤
          (evol x (t + 1) q).toNat + (evol x t q).toNat + 1 := by
      rw [evol_succ]
      cases evol x t (q - 1) <;> cases evol x t q <;>
        cases evol x t (q + 1) <;> cases evol x t (q + 2) <;> decide
    have hz1 := sumBelow_shift_eq (fun q => (evol x (t + 1) q).toNat) p K
    have hy1 := sumBelow_shift_eq (fun q => (evol x t q).toNat) p K
    rw [← hsc_eq (evol x (t + 1)) p, ← hsc_eq (evol x (t + 1)) (p + 1)] at hz1
    rw [← hsc_eq (evol x t) p, ← hsc_eq (evol x t) (p + 1)] at hy1
    have hc0 := hcomb p; have hcK := hcomb (p + K)
    rw [show p + 1 + 1 = p + 2 by omega, show p + 1 + (K : Int) + 1 = p + K + 2 by omega,
        show p + 1 + (K : Int) = p + K + 1 by omega, show p + 1 - 1 = p by omega] at hr
    omega
  have htot : ∀ n,
      2 * pooled x p S K n + score (fun i => evol x (S + n) (p + i)) K +
        countWord 4 0 x p S K n ≤
      score (fun i => evol x S (p + i)) K + K * n + countWord 4 9 x p S K n + 2 * n ∧
      score (fun i => evol x S (p + i)) K + K * n + countWord 4 9 x p S K n ≤
      2 * pooled x p S K n + score (fun i => evol x (S + n) (p + i)) K +
        countWord 4 0 x p S K n + 2 * n := by
    intro n
    induction n with
    | zero => simp [pooled, countWord]
    | succ n ih =>
      have hr := hrow_diff (S + n)
      simp only [pooled, countWord, Nat.mul_succ, show S + (n + 1) = S + n + 1 by omega]
      omega
  have hN := htot N
  have hsc0 : score (fun i => evol x S (p + i)) K ≤ K := score_upper _ K
  have hscN : score (fun i => evol x (S + N) (p + i)) K ≤ K := score_upper _ K
  omega

/-- Unconditional sharp upper price for isolated white pairs (`1001`):
`2 B ≤ K N + Z(1001) + K + 2 N`. Without `1001`, the limiting black density is at most `1/2`. -/
theorem bulk_upper_1001_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N ≤ K * N + countWord 4 9 x p S K N + K + 2 * N := by
  have h := (bulk_imbalance_exact x p S K N).1
  omega

/-- Unconditional sharp upper price for three consecutive blacks (`111`):
`2 B ≤ K N + Z(111) + 2 K + 3 N`. Derived from `bulk_upper_1001_price` via the fact that every
`1001` becomes `111` one tick later, with no finite table. -/
theorem bulk_upper_three_blacks_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * pooled x p S K N ≤ K * N + countWord 3 7 x p S K N + 2 * K + 3 * N := by
  have hstep (t : Nat) (q : Int) :
      (if encRowAt x t (q - 1) 4 = 9 then 1 else 0) ≤
        (if encRowAt x (t + 1) (q + 1 - 1) 3 = 7 then 1 else 0) := by
    rw [encRowAt_eq_nine4, encRowAt_eq_seven3]
    cases h9 : (evol x t q && !evol x t (q + 1) && !evol x t (q + 2) && evol x t (q + 3)) with
    | false => simp
    | true =>
      have hp := pair_to_three (evol x t q) (evol x t (q + 1)) (evol x t (q + 2))
        (evol x t (q + 3)) (evol x t (q + 4)) h9
      rw [evol_succ, evol_succ, evol_succ]
      rw [show q + 1 + 1 + 1 = q + 3 by omega, show q + 1 + 1 - 1 = q + 1 by omega,
          show q + 1 + 2 - 1 = q + 2 by omega, show q + 1 + 2 + 1 = q + 4 by omega,
          show q + 1 - 1 = q by omega, show q + 1 + 1 = q + 2 by omega,
          show q + 1 + 2 = q + 3 by omega, hp]
      decide
  have hrow (t : Nat) :
      sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 9 then 1 else 0) K ≤
        sumBelow (fun i => if encRowAt x (t + 1) (p + i - 1) 3 = 7 then 1 else 0) K + 1 := by
    have hle : sumBelow (fun i => if encRowAt x t (p + i - 1) 4 = 9 then 1 else 0) K ≤
        sumBelow (fun i => if encRowAt x (t + 1) (p + 1 + i - 1) 3 = 7 then 1 else 0) K := by
      induction K with
      | zero => exact Nat.le_refl 0
      | succ k ih =>
        simp only [sumBelow]
        have hs := hstep t (p + k)
        rw [show p + (k : Int) + 1 - 1 = p + 1 + (k : Int) - 1 by omega] at hs
        omega
    have hsh := sumBelow_shift_eq
      (fun q => if encRowAt x (t + 1) (q - 1) 3 = 7 then 1 else 0) p K
    have hbK : (if encRowAt x (t + 1) (p + K - 1) 3 = 7 then 1 else 0) ≤ 1 := by
      split <;> decide
    omega
  have hleK (t k : Nat) :
      sumBelow (fun i => if encRowAt x t (p + i - 1) 3 = 7 then 1 else 0) k ≤ k := by
    induction k with
    | zero => simp [sumBelow]
    | succ k ihk => simp only [sumBelow]; split <;> omega
  have htot : ∀ n, countWord 4 9 x p S K n ≤ countWord 3 7 x p S K n + K + n := by
    intro n
    have hshift_t : countWord 4 9 x p S K n ≤ countWord 3 7 x p (S + 1) K n + n := by
      induction n with
      | zero => simp [countWord]
      | succ m ih =>
        have hr := hrow (S + m)
        simp only [countWord, show S + 1 + m = S + m + 1 by omega]
        omega
    have ht_eq : ∀ m, countWord 3 7 x p (S + 1) K m +
        sumBelow (fun i => if encRowAt x S (p + i - 1) 3 = 7 then 1 else 0) K =
        countWord 3 7 x p S K m +
        sumBelow (fun i => if encRowAt x (S + m) (p + i - 1) 3 = 7 then 1 else 0) K := by
      intro m
      induction m with
      | zero => simp [countWord]
      | succ m ihm =>
        simp only [countWord, show S + 1 + m = S + m + 1 by omega,
          show S + (m + 1) = S + m + 1 by omega]
        omega
    have h1 := ht_eq n; have h2 := hleK (S + n) K
    omega
  have hu := bulk_upper_1001_price x p S K N
  have h9 := htot N
  omega

/-! ### 2. Sharp nine-white lower price (`13/28` + `36 Z(0^9)`) -/

private def vNineChunk (i : Nat) : Nat :=
  @V_NINE_TREE@

private def hNineChunk (i : Nat) : Nat :=
  @H_NINE_TREE@

private def vNinePair (s : Nat) : Nat :=
  Nat.shiftRight (vNineChunk (Nat.shiftRight s 12)) (Nat.mul (Nat.land s 4095) 12)

private def hNinePair (e : Nat) : Nat :=
  Nat.shiftRight (hNineChunk (Nat.shiftRight e 12)) (Nat.mul (Nat.land e 4095) 13)

private def vNine (r : Nat) : Nat := Nat.land (vNinePair r) 4095

private def hNine (e : Nat) : Nat := Nat.land (hNinePair e) 8191

private def nineGoodRMask : Nat := 0x@GOOD_R_MASK@

private def nineInBoth (x : Nat) : Bool :=
  @GOOD_IDS_TREE@

/-- Indicator of a width-16 two-row patch outside the two attaining waves (`ether7Row` and
`wave38Row`). -/
def outsideBoth (r s : Nat) : Nat :=
  match Nat.beq (Nat.land (Nat.shiftRight nineGoodRMask r) 1) 0 with
  | true => 1
  | false =>
    match nineInBoth (edgeIndex 16 r s) with
    | true => 0
    | false => 1

private theorem outsideBoth_le_one (r s : Nat) : outsideBoth r s ≤ 1 := by
  unfold outsideBoth
  split
  · decide
  · split <;> decide

private def stepLo (r acc : Nat) : Nat :=
  let vr := Nat.land (vNinePair r) 4095
  let base := Nat.add 781 vr
  let rhs0 := Nat.add (Nat.mul 1680 (Nat.land r 1)) (Nat.mul 2160 (Nat.sub 1 (Nat.land r 511)))
  let s00 := Nat.land (Nat.xor (Nat.shiftLeft r 1) (Nat.lor r (Nat.shiftRight r 1))) 65535
  let glBase := Nat.add (Nat.shiftLeft r 2)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight s00 14) 1) 1)
  let glP := Nat.land (hNinePair glBase) 67108863
  let glE := Nat.land glP 8191
  let glO := Nat.shiftRight glP 13
  let grBase := Nat.add (Nat.shiftLeft (Nat.shiftRight r 1) 2)
    (Nat.land (Nat.shiftRight s00 1) 1)
  let grP := Nat.land (hNinePair grBase) 549755813887
  let gr0 := Nat.land grP 8191
  let gr1 := Nat.shiftRight grP 26
  let s0 := Nat.land s00 32766
  let vp0 := Nat.land (vNinePair s0) 16777215
  let vp1 := Nat.land (vNinePair (Nat.add s0 32768)) 16777215
  let r0 := Nat.add rhs0 gr0
  let r1 := Nat.add rhs0 gr1
  let e1 := Nat.lor (Nat.sub vr 3734) (Nat.lor (Nat.sub gr0 4890) (Nat.sub gr1 4890))
  let e2 :=
    Nat.lor (Nat.sub (Nat.add base glE) (Nat.add r0 (Nat.land vp0 4095)))
    (Nat.lor (Nat.sub (Nat.add base glO) (Nat.add r0 (Nat.shiftRight vp0 12)))
    (Nat.lor (Nat.sub (Nat.add base glE) (Nat.add r1 (Nat.land vp1 4095)))
             (Nat.sub (Nat.add base glO) (Nat.add r1 (Nat.shiftRight vp1 12)))))
  Nat.lor acc (Nat.lor e1 e2)

private def stepHi (r acc : Nat) : Nat :=
  let vr := Nat.land (vNinePair r) 4095
  let base := Nat.add 781 vr
  let rhs0 := Nat.add (Nat.mul 1680 (Nat.land r 1)) (Nat.mul 2160 (Nat.sub 1 (Nat.land r 511)))
  let s00 := Nat.land (Nat.xor (Nat.shiftLeft r 1) (Nat.lor r (Nat.shiftRight r 1))) 65535
  let glBase := Nat.add (Nat.shiftLeft (Nat.land r 32767) 2)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight s00 14) 1) 1)
  let glP := Nat.land (hNinePair glBase) 67108863
  let glE := Nat.land glP 8191
  let glO := Nat.shiftRight glP 13
  let grIdx := Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight r 1) 2)
    (Nat.shiftLeft (Nat.shiftRight s00 15) 1)) (Nat.land (Nat.shiftRight s00 1) 1)
  let gr := Nat.land (hNinePair grIdx) 8191
  let sBase := Nat.land s00 65534
  let vp := Nat.land (vNinePair sBase) 16777215
  let r0 := Nat.add rhs0 gr
  let e1 := Nat.lor (Nat.sub vr 3734) (Nat.sub gr 4890)
  let e2 := Nat.lor (Nat.sub (Nat.add base glE) (Nat.add r0 (Nat.land vp 4095)))
                    (Nat.sub (Nat.add base glO) (Nat.add r0 (Nat.shiftRight vp 12)))
  Nat.lor acc (Nat.lor e1 e2)

private def stepGood (r acc : Nat) : Nat :=
  let vr := vNine r
  let rhs0 := Nat.add (Nat.mul 1680 (Nat.land r 1)) (Nat.mul 2160 (Nat.sub 1 (Nat.land r 511)))
  let chk (a z : Bool) : Nat :=
    let s := stripStep 16 a z r
    let gl := hNine (edgeIndex 15 (r % 32768) (s % 32768))
    let gr := hNine (edgeIndex 15 (r / 2) (s / 2))
    let c := outsideBoth r s
    Nat.lor (Nat.sub (vNine s) 3734) (Nat.lor (Nat.sub gr 4890)
      (Nat.sub (Nat.add (Nat.add (Nat.add 780 c) vr) gl)
               (Nat.add (Nat.add rhs0 (vNine s)) gr)))
  Nat.lor acc (Nat.lor (chk false false) (Nat.lor (chk false true)
    (Nat.lor (chk true false) (chk true true))))

private def validNine (r : Nat) : Prop :=
  ∀ a z : Bool,
    vNine (stripStep 16 a z r) ≤ 3734 ∧
    hNine (edgeIndex 15 (r / 2) (stripStep 16 a z r / 2)) ≤ 4890 ∧
    780 + outsideBoth r (stripStep 16 a z r) + vNine r +
      hNine (edgeIndex 15 (r % 32768) (stripStep 16 a z r % 32768)) ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) +
      vNine (stripStep 16 a z r) +
      hNine (edgeIndex 15 (r / 2) (stripStep 16 a z r / 2))

private def stepVMax (r acc : Nat) : Nat := Nat.lor acc (Nat.sub (vNine r) 3734)

private theorem vMax_check : foldBin stepVMax 16 0 65536 0 = 0 := by decide +kernel

private theorem vNine_le_3734 (s : Nat) (hs : s < 65536) : vNine s ≤ 3734 := by
  have h := (foldBin_sound stepVMax (fun r => vNine r ≤ 3734) 0 65536
    (fun r _ _ acc h0 => by
      obtain ⟨ha, hv⟩ := lor_eq_zero h0
      exact ⟨ha, Nat.le_of_sub_eq_zero hv⟩)
    16 0 65536 0 (by decide) (by decide) (by decide) vMax_check).2 s hs
  simpa using h

private theorem vNinePair_lo (s : Nat) :
    Nat.land (Nat.land (vNinePair s) 16777215) 4095 = vNine s := by
  unfold vNine
  apply Nat.eq_of_testBit_eq; intro i
  change ((vNinePair s &&& (2 ^ 24 - 1)) &&& (2 ^ 12 - 1)).testBit i =
    (vNinePair s &&& (2 ^ 12 - 1)).testBit i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 12 <;> simp [hi, show i < 12 → i < 24 by omega]

private theorem vNinePair_hi (s : Nat) (heven : s % 2 = 0) :
    Nat.shiftRight (Nat.land (vNinePair s) 16777215) 12 = vNine (s + 1) := by
  have hsh : Nat.shiftRight (s + 1) 12 = Nat.shiftRight s 12 := by
    change (s + 1) >>> 12 = s >>> 12
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  have hlo : Nat.land (s + 1) 4095 = Nat.land s 4095 + 1 := by
    rw [nat_land_eq_mod (s + 1) 12, nat_land_eq_mod s 12]; omega
  unfold vNine vNinePair
  rw [hsh, hlo]
  apply Nat.eq_of_testBit_eq; intro i
  change (((vNineChunk (s >>> 12) >>> (Nat.land s 4095 * 12)) &&& (2 ^ 24 - 1)) >>> 12).testBit i =
    ((vNineChunk (s >>> 12) >>> ((Nat.land s 4095 + 1) * 12)) &&& (2 ^ 12 - 1)).testBit i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 12
  · have h24 : 12 + i < 24 := by omega
    simp only [hi, h24, decide_true, Bool.and_true]
    congr 1; omega
  · have h24 : ¬ (12 + i < 24) := by omega
    simp [hi, h24]

private theorem hNinePair_lo (e : Nat) :
    Nat.land (Nat.land (hNinePair e) 67108863) 8191 = hNine e := by
  unfold hNine
  apply Nat.eq_of_testBit_eq; intro i
  change ((hNinePair e &&& (2 ^ 26 - 1)) &&& (2 ^ 13 - 1)).testBit i =
    (hNinePair e &&& (2 ^ 13 - 1)).testBit i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 13 <;> simp [hi, show i < 13 → i < 26 by omega]

private theorem hNinePair_hi (e : Nat) (heven : e % 2 = 0) :
    Nat.shiftRight (Nat.land (hNinePair e) 67108863) 13 = hNine (e + 1) := by
  have hsh : Nat.shiftRight (e + 1) 12 = Nat.shiftRight e 12 := by
    change (e + 1) >>> 12 = e >>> 12
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  have hlo : Nat.land (e + 1) 4095 = Nat.land e 4095 + 1 := by
    rw [nat_land_eq_mod (e + 1) 12, nat_land_eq_mod e 12]; omega
  unfold hNine hNinePair
  rw [hsh, hlo]
  apply Nat.eq_of_testBit_eq; intro i
  change (((hNineChunk (e >>> 12) >>> (Nat.land e 4095 * 13)) &&& (2 ^ 26 - 1)) >>> 13).testBit i =
    ((hNineChunk (e >>> 12) >>> ((Nat.land e 4095 + 1) * 13)) &&& (2 ^ 13 - 1)).testBit i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 13
  · have h26 : 13 + i < 26 := by omega
    simp only [hi, h26, decide_true, Bool.and_true]
    congr 1; omega
  · have h26 : ¬ (13 + i < 26) := by omega
    simp [hi, h26]

private theorem hNinePair_gr0 (e : Nat) :
    Nat.land (Nat.land (hNinePair e) 549755813887) 8191 = hNine e := by
  unfold hNine
  apply Nat.eq_of_testBit_eq; intro i
  change ((hNinePair e &&& (2 ^ 39 - 1)) &&& (2 ^ 13 - 1)).testBit i =
    (hNinePair e &&& (2 ^ 13 - 1)).testBit i
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 13 <;> simp [hi, show i < 13 → i < 39 by omega]

private theorem hNinePair_gr1 (e : Nat) (hmod4 : e % 4 < 2) :
    Nat.shiftRight (Nat.land (hNinePair e) 549755813887) 26 = hNine (e + 2) := by
  have hsh : Nat.shiftRight (e + 2) 12 = Nat.shiftRight e 12 := by
    change (e + 2) >>> 12 = e >>> 12
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  have hlo : Nat.land (e + 2) 4095 = Nat.land e 4095 + 2 := by
    rw [nat_land_eq_mod (e + 2) 12, nat_land_eq_mod e 12]; omega
  unfold hNine hNinePair
  rw [hsh, hlo]
  apply Nat.eq_of_testBit_eq; intro i
  change (((hNineChunk (e >>> 12) >>> (Nat.land e 4095 * 13)) &&& (2 ^ 39 - 1)) >>> 26).testBit i =
    ((hNineChunk (e >>> 12) >>> ((Nat.land e 4095 + 2) * 13)) &&& (2 ^ 13 - 1)).testBit i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 13
  · have h39 : 26 + i < 39 := by omega
    simp only [hi, h39, decide_true, Bool.and_true]
    congr 1; omega
  · have h39 : ¬ (26 + i < 39) := by omega
    simp [hi, h39]

private theorem rhs0_eq (r : Nat) :
    Nat.add (Nat.mul 1680 (Nat.land r 1)) (Nat.mul 2160 (Nat.sub 1 (Nat.land r 511))) =
      1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) := by
  have h1 : Nat.land r 1 = r % 2 := nat_land_eq_mod r 1
  have h512 : Nat.land r 511 = r % 512 := nat_land_eq_mod r 9
  change 1680 * Nat.land r 1 + 2160 * (1 - Nat.land r 511) = _
  rw [h1, h512]
  by_cases hz : r % 512 = 0
  · simp [hz]
  · have hge : 1 - r % 512 = 0 := by omega
    simp [hz, hge]

private theorem stripStep16_lt (a z : Bool) (r : Nat) : stripStep 16 a z r < 65536 := by
  unfold stripStep
  exact Nat.mod_lt _ (by decide)

private theorem stripStep16_s00_eq (r : Nat) :
    Nat.land (Nat.xor (Nat.shiftLeft r 1) (Nat.lor r (Nat.shiftRight r 1))) 65535 =
      stripStep 16 false false r := by
  change (((r <<< 1) ^^^ (r ||| (r >>> 1))) &&& (2 ^ 16 - 1)) = stripStep 16 false false r
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold stripStep
  simp

private theorem stripStep16_mid_bits (a z : Bool) (r i : Nat) (h1 : 1 ≤ i) (h14 : i ≤ 14) :
    (stripStep 16 a z r).testBit i = (stripStep 16 false false r).testBit i := by
  unfold stripStep
  simp only [Nat.testBit_mod_two_pow, show i < 16 by omega, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, show ¬ (15 ≤ i) by omega,
    decide_false, Bool.false_and, Bool.or_false]
  have ha : a.toNat.testBit i = false := by
    cases a
    · simp
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) h1))
  simp [ha]

private theorem stripStep16_bit15_hi (a z : Bool) (r : Nat) (hhi : 32768 ≤ r) (hlt : r < 65536) :
    (stripStep 16 a z r).testBit 15 = (stripStep 16 false false r).testBit 15 := by
  have hr15 : r.testBit 15 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
  unfold stripStep
  simp only [Nat.testBit_mod_two_pow, show 15 < 16 by decide, decide_true, Bool.true_and,
    Nat.testBit_xor, Nat.testBit_or, hr15, Bool.true_or]
  have ha : a.toNat.testBit 15 = false := by cases a <;> decide
  simp [ha]

private theorem nat_land_32766 (n : Nat) : Nat.land n 32766 = 2 * ((n % 32768) / 2) := by
  apply Nat.eq_of_testBit_eq; intro k
  change (n &&& 32766).testBit k = _
  rw [Nat.testBit_and]
  by_cases hk : k < 15
  · by_cases h0 : k = 0
    · subst h0; simp [Nat.testBit_zero]
    · have h32 : (32766 : Nat).testBit k = true := by
        match k, hk, h0 with
        | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _
        | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ => decide
        | _ + 15, h, _ => omega
      rw [h32, Bool.and_true]
      cases k with
      | zero => omega
      | succ k' =>
        have hrhs : (2 * (n % 32768 / 2)).testBit (k' + 1) = (n % 32768).testBit (k' + 1) := by
          rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← Nat.testBit_succ]
        rw [hrhs, show (32768 : Nat) = 2 ^ 15 by decide, Nat.testBit_mod_two_pow]
        simp [hk]
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 15 ≤ k by omega)
    have h1 : (32766 : Nat).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 32766 < 2 ^ 15) hp)
    have h2 : (2 * ((n % 32768) / 2)).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2 * ((n % 32768) / 2) < 2 ^ 15) hp)
    simp [h1, h2]

private theorem nat_land_65534 (n : Nat) (hn : n < 65536) : Nat.land n 65534 = 2 * (n / 2) := by
  apply Nat.eq_of_testBit_eq; intro k
  change (n &&& 65534).testBit k = _
  rw [Nat.testBit_and]
  by_cases hk : k < 16
  · by_cases h0 : k = 0
    · subst h0; simp [Nat.testBit_zero]
    · have h65 : (65534 : Nat).testBit k = true := by
        match k, hk, h0 with
        | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _
        | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ =>
          decide
        | _ + 16, h, _ => omega
      rw [h65, Bool.and_true]
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 16 ≤ k by omega)
    have h1 : (65534 : Nat).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 65534 < 2 ^ 16) hp)
    have h2 : (2 * (n / 2)).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 2 * (n / 2) < 2 ^ 16) hp)
    simp [h1, h2]

private theorem stripStep16_decomp_lo (a z : Bool) (r : Nat) :
    let s := stripStep 16 a z r
    let s0 := Nat.land (stripStep 16 false false r) 32766
    s = s0 + (if s / 32768 = 0 then 0 else 32768) + s % 2 := by
  intro s s0
  have hslt := stripStep16_lt a z r
  have hmid_eq : (s % 32768) / 2 = (stripStep 16 false false r % 32768) / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 14
    · rw [← Nat.testBit_succ, ← Nat.testBit_succ]
      have hmod1 : (s % 32768).testBit (k + 1) = s.testBit (k + 1) := by
        have : (32768 : Nat) = 2 ^ 15 := by decide
        rw [this, Nat.testBit_mod_two_pow]; simp [show k + 1 < 15 by omega]
      have hmod2 : (stripStep 16 false false r % 32768).testBit (k + 1) =
          (stripStep 16 false false r).testBit (k + 1) := by
        have : (32768 : Nat) = 2 ^ 15 := by decide
        rw [this, Nat.testBit_mod_two_pow]; simp [show k + 1 < 15 by omega]
      rw [hmod1, hmod2]
      exact stripStep16_mid_bits a z r (k + 1) (by omega) (by omega)
    · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 14 ≤ k by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : (s % 32768) / 2 < 2 ^ 14) hp),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
            (by omega : (stripStep 16 false false r % 32768) / 2 < 2 ^ 14) hp)]
  have hs0 : s0 = 2 * ((stripStep 16 false false r % 32768) / 2) := nat_land_32766 _
  rw [hs0, ← hmid_eq]
  split <;> omega

private theorem stripStep16_decomp_hi (a z : Bool) (r : Nat) (hhi : 32768 ≤ r) (hlt : r < 65536) :
    stripStep 16 a z r = Nat.land (stripStep 16 false false r) 65534 + stripStep 16 a z r % 2 := by
  have hslt := stripStep16_lt a z r
  have hs00lt := stripStep16_lt false false r
  have hdiv_eq : stripStep 16 a z r / 2 = stripStep 16 false false r / 2 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [← Nat.testBit_succ, ← Nat.testBit_succ]
    by_cases hk : k < 14
    · exact stripStep16_mid_bits a z r (k + 1) (by omega) (by omega)
    · by_cases hk14 : k = 14
      · subst hk14; exact stripStep16_bit15_hi a z r hhi hlt
      · have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) (show 16 ≤ k + 1 by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hslt hp),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs00lt hp)]
  rw [nat_land_65534 _ hs00lt, ← hdiv_eq]
  omega

private theorem edgeLeft_eq (a z : Bool) (r : Nat) :
    edgeIndex 15 (r % 32768) (stripStep 16 a z r % 32768) =
      Nat.add (Nat.shiftLeft (Nat.land r 32767) 2)
        (Nat.shiftLeft (Nat.land (Nat.shiftRight (stripStep 16 false false r) 14) 1) 1) +
      stripStep 16 a z r % 2 := by
  have h14 := stripStep16_mid_bits a z r 14 (by decide) (by decide)
  have hbit14 : (stripStep 16 a z r % 32768) >>> 14 =
      Nat.land (Nat.shiftRight (stripStep 16 false false r) 14) 1 := by
    rw [Nat.shiftRight_eq_div_pow, nat_land_eq_mod _ 1]
    change (stripStep 16 a z r % 32768) / 16384 = (stripStep 16 false false r >>> 14) % 2
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h14
    have hl : (stripStep 16 a z r % 32768) / 16384 = (stripStep 16 a z r / 16384) % 2 := by omega
    rw [hl]
    have hlt1 : (stripStep 16 a z r / 16384) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt2 : (stripStep 16 false false r / 16384) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases e1 : (stripStep 16 a z r / 16384) % 2 = 1 <;>
      by_cases e2 : (stripStep 16 false false r / 16384) % 2 = 1 <;> simp_all
  unfold edgeIndex
  rw [hbit14, nat_land_eq_mod r 15]
  change 4 * (r % 32768) + 2 * _ + (stripStep 16 a z r % 32768) % 2 =
    ((r % 32768) <<< 2 + (_ <<< 1)) + stripStep 16 a z r % 2
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

private theorem edgeRight_eq (a z : Bool) (r : Nat) :
    edgeIndex 15 (r / 2) (stripStep 16 a z r / 2) =
      Nat.add (Nat.shiftLeft (Nat.shiftRight r 1) 2)
        (Nat.land (Nat.shiftRight (stripStep 16 false false r) 1) 1) +
      2 * (stripStep 16 a z r / 32768) := by
  have h1 := stripStep16_mid_bits a z r 1 (by decide) (by decide)
  have hbit1 : (stripStep 16 a z r / 2) % 2 =
      Nat.land (Nat.shiftRight (stripStep 16 false false r) 1) 1 := by
    rw [nat_land_eq_mod _ 1]
    change (stripStep 16 a z r / 2) % 2 = (stripStep 16 false false r >>> 1) % 2
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h1
    have hlt1 : (stripStep 16 a z r / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt2 : (stripStep 16 false false r / 2) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases e1 : (stripStep 16 a z r / 2) % 2 = 1 <;>
      by_cases e2 : (stripStep 16 false false r / 2) % 2 = 1 <;> simp_all
  unfold edgeIndex
  rw [hbit1]
  change 4 * (r / 2) + 2 * ((stripStep 16 a z r / 2) >>> 14) + _ =
    ((r >>> 1) <<< 2 + _) + 2 * (stripStep 16 a z r / 32768)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hdiv15 : (stripStep 16 a z r / 2) / 2 ^ 14 = stripStep 16 a z r / 32768 := by omega
  rw [hdiv15]
  omega

private theorem stepLo_sound {r acc : Nat} (h : stepLo r acc = 0) (hr : r < 32768) :
    acc = 0 ∧ validNine r := by
  unfold stepLo at h
  dsimp only at h
  obtain ⟨ha, he⟩ := lor_eq_zero h
  obtain ⟨he1, he2⟩ := lor_eq_zero he
  obtain ⟨_, hgr⟩ := lor_eq_zero he1
  obtain ⟨hgr0, hgr1⟩ := lor_eq_zero hgr
  obtain ⟨hi0, hi123⟩ := lor_eq_zero he2
  obtain ⟨hi1, hi23⟩ := lor_eq_zero hi123
  obtain ⟨hi2, hi3⟩ := lor_eq_zero hi23
  refine ⟨ha, fun a z => ?_⟩
  rw [stripStep16_s00_eq] at hgr0 hgr1 hi0 hi1 hi2 hi3
  let s00 := stripStep 16 false false r
  let glBase := Nat.add (Nat.shiftLeft r 2) (Nat.shiftLeft (Nat.land (Nat.shiftRight s00 14) 1) 1)
  let grBase := Nat.add (Nat.shiftLeft (Nat.shiftRight r 1) 2) (Nat.land (Nat.shiftRight s00 1) 1)
  let s0 := Nat.land s00 32766
  have hglEven : glBase % 2 = 0 := by
    change ((r <<< 2) + ((Nat.land (s00 >>> 14) 1) <<< 1)) % 2 = 0
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  have hgrMod4 : grBase % 4 < 2 := by
    change (((r >>> 1) <<< 2) + Nat.land (s00 >>> 1) 1) % 4 < 2
    rw [Nat.shiftLeft_eq, nat_land_eq_mod _ 1]; omega
  have hs0Even : s0 % 2 = 0 := by
    change (s00 &&& 32766) % 2 = 0
    have hbit : (s00 &&& 32766).testBit 0 = false := by rw [Nat.testBit_and]; simp
    simp only [Nat.testBit_zero] at hbit
    have : (s00 &&& 32766) % 2 ≠ 1 := by intro heq; simp [heq] at hbit
    omega
  have hs1Even : (Nat.add s0 32768) % 2 = 0 := by change (s0 + 32768) % 2 = 0; omega
  have hglE : Nat.land (Nat.land (hNinePair glBase) 67108863) 8191 = hNine glBase := hNinePair_lo _
  have hglO : Nat.shiftRight (Nat.land (hNinePair glBase) 67108863) 13 = hNine (glBase + 1) :=
    hNinePair_hi _ hglEven
  have hgr0E : Nat.land (Nat.land (hNinePair grBase) 549755813887) 8191 = hNine grBase :=
    hNinePair_gr0 _
  have hgr1E : Nat.shiftRight (Nat.land (hNinePair grBase) 549755813887) 26 = hNine (grBase + 2) :=
    hNinePair_gr1 _ hgrMod4
  have hvp0L : Nat.land (Nat.land (vNinePair s0) 16777215) 4095 = vNine s0 := vNinePair_lo _
  have hvp0H : Nat.shiftRight (Nat.land (vNinePair s0) 16777215) 12 = vNine (s0 + 1) :=
    vNinePair_hi _ hs0Even
  have hvp1L : Nat.land (Nat.land (vNinePair (Nat.add s0 32768)) 16777215) 4095 =
      vNine (s0 + 32768) := vNinePair_lo _
  have hvp1H : Nat.shiftRight (Nat.land (vNinePair (Nat.add s0 32768)) 16777215) 12 =
      vNine (s0 + 32768 + 1) := vNinePair_hi _ hs1Even
  rw [hgr0E] at hgr0 hi0 hi1
  rw [hgr1E] at hgr1 hi2 hi3
  rw [hglE] at hi0 hi2; rw [hglO] at hi1 hi3
  rw [hvp0L] at hi0; rw [hvp0H] at hi1; rw [hvp1L] at hi2; rw [hvp1H] at hi3
  have hle_gr0 := Nat.le_of_sub_eq_zero hgr0
  have hle_gr1 := Nat.le_of_sub_eq_zero hgr1
  have hle0 := Nat.le_of_sub_eq_zero hi0
  have hle1 := Nat.le_of_sub_eq_zero hi1
  have hle2 := Nat.le_of_sub_eq_zero hi2
  have hle3 := Nat.le_of_sub_eq_zero hi3
  have hrhs := rhs0_eq r
  rw [hrhs] at hle0 hle1 hle2 hle3
  change 781 + vNine r + hNine glBase ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine grBase + vNine s0 at hle0
  change 781 + vNine r + hNine (glBase + 1) ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine grBase + vNine (s0 + 1) at hle1
  change 781 + vNine r + hNine glBase ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine (grBase + 2) + vNine (s0 + 32768)
    at hle2
  change 781 + vNine r + hNine (glBase + 1) ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine (grBase + 2) +
    vNine (s0 + 32768 + 1) at hle3
  dsimp only [glBase, grBase, s0, s00] at hle0 hle1 hle2 hle3
  have hgl_eq := edgeLeft_eq a z r
  have hr_mod : Nat.land r 32767 = r := by rw [nat_land_eq_mod r 15]; exact Nat.mod_eq_of_lt hr
  rw [hr_mod] at hgl_eq
  have hgr_eq := edgeRight_eq a z r
  have hs_dec := stripStep16_decomp_lo a z r
  dsimp only at hs_dec
  have hslt := stripStep16_lt a z r
  have hv_bnd := vNine_le_3734 (stripStep 16 a z r) hslt
  have hcost := outsideBoth_le_one r (stripStep 16 a z r)
  have hdiv : stripStep 16 a z r / 32768 < 2 := by omega
  have hmod : stripStep 16 a z r % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hgl_eq, hgr_eq]
  by_cases hd : stripStep 16 a z r / 32768 = 0
  · rw [hd, Nat.mul_zero, Nat.add_zero]
    simp only [hd, ite_true, Nat.add_zero] at hs_dec
    refine ⟨hv_bnd, hle_gr0, ?_⟩
    by_cases hm : stripStep 16 a z r % 2 = 0
    · rw [hm, Nat.add_zero] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega
    · have hm1 : stripStep 16 a z r % 2 = 1 := by omega
      rw [hm1] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega
  · have hd1 : stripStep 16 a z r / 32768 = 1 := by omega
    rw [hd1, show 2 * 1 = 2 by decide]
    simp only [hd1, Nat.one_ne_zero, ite_false] at hs_dec
    refine ⟨hv_bnd, hle_gr1, ?_⟩
    by_cases hm : stripStep 16 a z r % 2 = 0
    · rw [hm, Nat.add_zero] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega
    · have hm1 : stripStep 16 a z r % 2 = 1 := by omega
      rw [hm1] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega

private theorem stepHi_sound {r acc : Nat} (h : stepHi r acc = 0)
    (h1 : 32768 ≤ r) (h2 : r < 65536) : acc = 0 ∧ validNine r := by
  unfold stepHi at h
  dsimp only at h
  obtain ⟨ha, he⟩ := lor_eq_zero h
  obtain ⟨he1, he2⟩ := lor_eq_zero he
  obtain ⟨_, hgr⟩ := lor_eq_zero he1
  obtain ⟨hi0, hi1⟩ := lor_eq_zero he2
  refine ⟨ha, fun a z => ?_⟩
  rw [stripStep16_s00_eq] at hgr hi0 hi1
  let s00 := stripStep 16 false false r
  let glBase := Nat.add (Nat.shiftLeft (Nat.land r 32767) 2)
    (Nat.shiftLeft (Nat.land (Nat.shiftRight s00 14) 1) 1)
  let grIdx := Nat.add (Nat.add (Nat.shiftLeft (Nat.shiftRight r 1) 2)
    (Nat.shiftLeft (Nat.shiftRight s00 15) 1)) (Nat.land (Nat.shiftRight s00 1) 1)
  let sBase := Nat.land s00 65534
  have hglEven : glBase % 2 = 0 := by
    change (((Nat.land r 32767) <<< 2) + ((Nat.land (s00 >>> 14) 1) <<< 1)) % 2 = 0
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  have hsEven : sBase % 2 = 0 := by
    change (s00 &&& 65534) % 2 = 0
    have hbit : (s00 &&& 65534).testBit 0 = false := by rw [Nat.testBit_and]; simp
    simp only [Nat.testBit_zero] at hbit
    have : (s00 &&& 65534) % 2 ≠ 1 := by intro heq; simp [heq] at hbit
    omega
  have hglE : Nat.land (Nat.land (hNinePair glBase) 67108863) 8191 = hNine glBase := hNinePair_lo _
  have hglO : Nat.shiftRight (Nat.land (hNinePair glBase) 67108863) 13 = hNine (glBase + 1) :=
    hNinePair_hi _ hglEven
  have hvpL : Nat.land (Nat.land (vNinePair sBase) 16777215) 4095 = vNine sBase := vNinePair_lo _
  have hvpH : Nat.shiftRight (Nat.land (vNinePair sBase) 16777215) 12 = vNine (sBase + 1) :=
    vNinePair_hi _ hsEven
  rw [hglE] at hi0; rw [hglO] at hi1; rw [hvpL] at hi0; rw [hvpH] at hi1
  have hle_gr : hNine grIdx ≤ 4890 := Nat.le_of_sub_eq_zero hgr
  have hle0 := Nat.le_of_sub_eq_zero hi0
  have hle1 := Nat.le_of_sub_eq_zero hi1
  have hrhs := rhs0_eq r
  rw [hrhs] at hle0 hle1
  change 781 + vNine r + hNine glBase ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine grIdx + vNine sBase at hle0
  change 781 + vNine r + hNine (glBase + 1) ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) + hNine grIdx + vNine (sBase + 1) at hle1
  dsimp only [glBase, grIdx, sBase, s00] at hle0 hle1
  have hgl_eq := edgeLeft_eq a z r
  have hgr_eq := edgeRight_eq a z r
  have h15 := stripStep16_bit15_hi a z r h1 h2
  have hslt := stripStep16_lt a z r
  have hs00lt := stripStep16_lt false false r
  have hdiv15 : stripStep 16 a z r / 32768 = Nat.shiftRight s00 15 := by
    change stripStep 16 a z r / 32768 = s00 >>> 15
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h15
    have hlt1 : stripStep 16 a z r / 32768 < 2 := by omega
    have hlt2 : s00 / 32768 < 2 := by omega
    by_cases e1 : stripStep 16 a z r / 32768 = 1 <;>
      by_cases e2 : s00 / 32768 = 1 <;> simp_all <;> omega
  have hgr_eq' : edgeIndex 15 (r / 2) (stripStep 16 a z r / 2) = grIdx := by
    rw [hgr_eq, hdiv15]
    change ((r >>> 1) <<< 2 + Nat.land (s00 >>> 1) 1) + 2 * (s00 >>> 15) =
      ((r >>> 1) <<< 2 + ((s00 >>> 15) <<< 1)) + Nat.land (s00 >>> 1) 1
    rw [Nat.shiftLeft_eq]; omega
  have hs_dec := stripStep16_decomp_hi a z r h1 h2
  have hv_bnd := vNine_le_3734 (stripStep 16 a z r) hslt
  have hcost := outsideBoth_le_one r (stripStep 16 a z r)
  have hmod : stripStep 16 a z r % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [hgl_eq, hgr_eq']
  refine ⟨hv_bnd, hle_gr, ?_⟩
  dsimp only [grIdx, s00]
  by_cases hm : stripStep 16 a z r % 2 = 0
  · rw [hm, Nat.add_zero] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega
  · have hm1 : stripStep 16 a z r % 2 = 1 := by omega
    rw [hm1] at hs_dec ⊢; rw [hs_dec] at hcost ⊢; omega

private theorem stepGood_sound {r acc : Nat} (h : stepGood r acc = 0) :
    validNine r := by
  unfold stepGood at h
  dsimp only at h
  obtain ⟨_, hall⟩ := lor_eq_zero h
  obtain ⟨hff, hrest⟩ := lor_eq_zero hall
  obtain ⟨hft, hrest⟩ := lor_eq_zero hrest
  obtain ⟨htf, htt⟩ := lor_eq_zero hrest
  have hrhs := rhs0_eq r
  intro a z
  have hcase : Nat.lor (Nat.sub (vNine (stripStep 16 a z r)) 3734)
      (Nat.lor (Nat.sub (hNine (edgeIndex 15 (r / 2) (stripStep 16 a z r / 2))) 4890)
        (Nat.sub (Nat.add (Nat.add (Nat.add 780 (outsideBoth r (stripStep 16 a z r))) (vNine r))
          (hNine (edgeIndex 15 (r % 32768) (stripStep 16 a z r % 32768))))
        (Nat.add (Nat.add (Nat.add (Nat.mul 1680 (Nat.land r 1))
          (Nat.mul 2160 (Nat.sub 1 (Nat.land r 511)))) (vNine (stripStep 16 a z r)))
          (hNine (edgeIndex 15 (r / 2) (stripStep 16 a z r / 2)))))) = 0 := by
    cases a <;> cases z
    · exact hff
    · exact hft
    · exact htf
    · exact htt
  obtain ⟨hv, hrest2⟩ := lor_eq_zero hcase
  obtain ⟨hgr, hineq⟩ := lor_eq_zero hrest2
  have h1 := Nat.le_of_sub_eq_zero hv
  have h2 := Nat.le_of_sub_eq_zero hgr
  have h3 := Nat.le_of_sub_eq_zero hineq
  rw [hrhs] at h3
  change 780 + outsideBoth r (stripStep 16 a z r) + vNine r +
      hNine (edgeIndex 15 (r % 32768) (stripStep 16 a z r % 32768)) ≤
    1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0) +
      vNine (stripStep 16 a z r) +
      hNine (edgeIndex 15 (r / 2) (stripStep 16 a z r / 2)) at h3
  exact ⟨h1, h2, h3⟩

private theorem foldBin_stepLo_sound {st ln acc : Nat} (h : foldBin stepLo 11 st ln acc = 0)
    (hln : ln ≤ 2048) (hbnd : st + ln ≤ 32768) :
    ∀ r, st ≤ r → r < st + ln → validNine r := by
  have hall := (foldBin_sound stepLo validNine 0 32768
    (fun r _ hr acc h0 => stepLo_sound h0 hr) 11 st ln acc (by omega) (by omega) hbnd h).2
  intro r h1 h2
  have := hall (r - st) (by omega)
  rwa [show st + (r - st) = r by omega] at this

private theorem foldBin_stepHi_sound {st ln acc : Nat} (h : foldBin stepHi 11 st ln acc = 0)
    (hln : ln ≤ 2048) (hbnd : 32768 ≤ st ∧ st + ln ≤ 65536) :
    ∀ r, st ≤ r → r < st + ln → validNine r := by
  have hall := (foldBin_sound stepHi validNine 32768 65536
    (fun r hr1 hr2 acc h0 => stepHi_sound h0 hr1 hr2) 11 st ln acc
    (by omega) hbnd.1 hbnd.2 h).2
  intro r h1 h2
  have := hall (r - st) (by omega)
  rwa [show st + (r - st) = r by omega] at this

@BLOCK_THMS@

@BLOCK_PROOFS@

private theorem validNine_all (r : Nat) (hr : r < 65536) : validNine r := by
  match hq : r / 2048 with
@NINE_DISPATCH@
  | _ + 32 => omega

/-- Unconditional sharp price for nine consecutive whites with direct patch stability around
the two attaining waves (`ether7Row` and `wave38Row`). -/
theorem nine_window_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    780 * (K * N) + patchSum 15 outsideBoth x p S K N ≤
      1680 * pooled x p S K N + 2160 * countWord 9 0 x p S K N + 3734 * K + 4890 * N := by
  have hb := patch_sum_bound 15 3734 4890
    (fun r s => 780 + outsideBoth r s)
    (fun r _ => 1680 * (r % 2) + (if r % 512 = 0 then 2160 else 0))
    (fun _ => true) vNine (fun r s => hNine (edgeIndex 15 r s))
    (fun r _ a z _ => validNine_all r.val r.isLt a z)
    x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_add, patchSum_const, patchSum_add, patchSum_scale, patchSum_black,
      patchSum_word 15 9 0 2160 (by decide)] at hb
  exact hb

/-- Unconditional sharp price of nine consecutive whites:
`13 K N ≤ 28 B + 36 Z(0^9) + 63 K + 82 N`. Attained by `ether7Row` (`Z = 0`, density `13/28`)
and `wave38Row` (`Z = 1/76`, density `17/38`). -/
theorem nine_window_balance (x : Int → Bool) (p : Int) (S K N : Nat) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 36 * countWord 9 0 x p S K N + 63 * K + 82 * N := by
  have h := nine_window_price x p S K N
  omega

/-- Excluding nine adjacent white cells forces limiting bulk density at least `13/28`. -/
theorem bulk_lower_no_nine_whites (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 8) N 9) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 63 * K + 82 * N := by
  have hno9 : NoWordOn 9 0 x p S K N := by
    intro n hn i hi h0
    obtain ⟨j, hj, black⟩ := hno (S + n) (p + i) (by omega) (by omega) (by omega) (by omega)
    have hbit := (encAt_encRowAt x 9 (S + n) (p + i - 1)).2 j hj
    rw [h0, Nat.zero_testBit, show p + (i : Int) - 1 + 1 + j = p + i + j by omega, black] at hbit
    cases hbit
  have h := nine_window_balance x p S K N
  rw [countWord_eq_zero_of_noWordOn hno9, Nat.mul_zero, Nat.add_zero] at h
  exact h

/-- West of two adjacent columns of common period 5, the left one not always white, the limiting
black density is at least `13/28`. -/
theorem paired_columns_period_five (x : Int → Bool) (c : Int)
    (h0 : PerAll x c 5) (h1 : PerAll x (c + 1) 5) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 8 ≤ c) :
    13 * (K * N) ≤ 28 * pooled x p S K N + 63 * K + 82 * N := by
  apply bulk_lower_no_nine_whites x p S K N
  intro t i _ _ _ hi
  exact paired_columns_no_white_run x 5 (by decide) c h0 h1 hnz t i (by omega)

/-! ### 3. Threshold drop to `17/38` at nine whites (`cap9` and `wave38Row`) -/

private def vCap9All : Nat := 0x@V9C@

private def hCap9Chunk (i : Nat) : Nat :=
  match Nat.beq i 0 with
  | true => 0x@H9C0@
  | false => 0x@H9C1@

private def vCap9 (r : Nat) : Nat :=
  Nat.land (Nat.shiftRight vCap9All (Nat.mul r 14)) 16383

private def hCap9 (e : Nat) : Nat :=
  Nat.land (Nat.shiftRight (hCap9Chunk (Nat.shiftRight e 12))
    (Nat.mul (Nat.land e 4095) 14)) 16383

private def maskCap9 : Nat := 0x@MASK9@

/-- Penalty of 3 for each width-12 two-row patch outside `wave38Row`. -/
def cost9 (r s : Nat) : Nat :=
  if maskCap9.testBit (edgeIndex 12 r s) then 0 else 3

private def okTen (r : Nat) : Bool :=
  match Nat.beq (Nat.land r 1023) 0 with
  | true => false
  | false =>
    match Nat.beq (Nat.land (Nat.shiftRight r 1) 1023) 0 with
    | true => false
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight r 2) 1023) 0 with
      | true => false
      | false => true

private theorem okTen_eq_noZeroRun (r : Nat) : okTen r = noZeroRun 12 10 r := by
  unfold okTen noZeroRun
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.all_cons,
    List.all_nil, Bool.and_true, Nat.shiftRight_zero]
  have m0 : Nat.land r 1023 = r % 2 ^ 10 := nat_land_eq_mod r 10
  have m1 : Nat.land (Nat.shiftRight r 1) 1023 = (r >>> 1) % 2 ^ 10 := nat_land_eq_mod _ 10
  have m2 : Nat.land (Nat.shiftRight r 2) 1023 = (r >>> 2) % 2 ^ 10 := nat_land_eq_mod _ 10
  rw [m0, m1, m2]
  by_cases h0 : r % 2 ^ 10 = 0
  · rw [h0, show Nat.beq 0 0 = true by decide]; simp
  · rw [nat_beq_false h0]
    by_cases h1 : (r >>> 1) % 2 ^ 10 = 0
    · rw [h1, show Nat.beq 0 0 = true by decide]; simp
    · rw [nat_beq_false h1]
      by_cases h2 : (r >>> 2) % 2 ^ 10 = 0
      · rw [h2, show Nat.beq 0 0 = true by decide]; simp
      · rw [nat_beq_false h2]; simp [h0, h1, h2]

private def stepCap9One (r a z : Nat) : Nat :=
  let s := Nat.land (Nat.xor (Nat.lor (Nat.shiftLeft r 1) a)
    (Nat.lor (Nat.lor r (Nat.shiftRight r 1)) z)) 4095
  match okTen s with
  | false => 0
  | true =>
    let vr := vCap9 r
    let vs := vCap9 s
    let gl := hCap9 (edgeIndex 11 (Nat.land r 2047) (Nat.land s 2047))
    let gr := hCap9 (edgeIndex 11 (Nat.shiftRight r 1) (Nat.shiftRight s 1))
    let c := match Nat.beq (Nat.land (Nat.shiftRight maskCap9 (edgeIndex 12 r s)) 1) 0 with
      | true => 3
      | false => 0
    Nat.lor (Nat.sub vs 8607) (Nat.lor (Nat.sub gr 9206)
      (Nat.sub (Nat.add (Nat.add (Nat.add 459 c) vr) gl)
               (Nat.add (Nat.add (Nat.mul 1026 (Nat.land r 1)) vs) gr)))

private def stepCap9 (r acc : Nat) : Nat :=
  match okTen r with
  | false => acc
  | true =>
    Nat.lor acc (Nat.lor (stepCap9One r 0 0) (Nat.lor (stepCap9One r 0 2048)
      (Nat.lor (stepCap9One r 1 0) (stepCap9One r 1 2048))))

private def validCap9 (r : Nat) : Prop :=
  noZeroRun 12 10 r = true → ∀ a z : Bool, noZeroRun 12 10 (stripStep 12 a z r) = true →
    vCap9 (stripStep 12 a z r) ≤ 8607 ∧
    hCap9 (edgeIndex 11 (r / 2) (stripStep 12 a z r / 2)) ≤ 9206 ∧
    459 + cost9 r (stripStep 12 a z r) + vCap9 r +
      hCap9 (edgeIndex 11 (r % 2048) (stripStep 12 a z r % 2048)) ≤
    1026 * (r % 2) + vCap9 (stripStep 12 a z r) +
      hCap9 (edgeIndex 11 (r / 2) (stripStep 12 a z r / 2))

private theorem step12_eq (a z : Bool) (r : Nat) :
    Nat.land (Nat.xor (Nat.lor (Nat.shiftLeft r 1) a.toNat)
      (Nat.lor (Nat.lor r (Nat.shiftRight r 1)) (if z then 2048 else 0))) 4095 =
    stripStep 12 a z r := by
  change (((r <<< 1) ||| a.toNat) ^^^ (r ||| (r >>> 1) ||| (if z then 2048 else 0))) &&& (2 ^ 12 - 1) =
    stripStep 12 a z r
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold stripStep
  cases a <;> cases z <;> rfl

private theorem cost9_eq (r s : Nat) :
    (match Nat.beq (Nat.land (Nat.shiftRight maskCap9 (edgeIndex 12 r s)) 1) 0 with
      | true => 3 | false => 0) = cost9 r s := by
  unfold cost9
  rw [Nat.testBit_eq_decide_div_mod_eq, nat_land_eq_mod _ 1]
  change (match Nat.beq ((maskCap9 >>> edgeIndex 12 r s) % 2) 0 with | true => 3 | false => 0) = _
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : (maskCap9 / 2 ^ edgeIndex 12 r s) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h0 : (maskCap9 / 2 ^ edgeIndex 12 r s) % 2 = 0
  · simp [h0]
  · have h1 : (maskCap9 / 2 ^ edgeIndex 12 r s) % 2 = 1 := by omega
    simp [h1]

private theorem stepCap9_sound {r acc : Nat} (h : stepCap9 r acc = 0) :
    acc = 0 ∧ validCap9 r := by
  unfold stepCap9 at h
  cases hok : okTen r with
  | false =>
    rw [hok] at h
    refine ⟨h, fun hnr => ?_⟩
    rw [← okTen_eq_noZeroRun, hok] at hnr; cases hnr
  | true =>
    rw [hok] at h
    obtain ⟨ha, hall⟩ := lor_eq_zero h
    obtain ⟨hff, hrest⟩ := lor_eq_zero hall
    obtain ⟨hft, hrest⟩ := lor_eq_zero hrest
    obtain ⟨htf, htt⟩ := lor_eq_zero hrest
    refine ⟨ha, fun _ a z hsok => ?_⟩
    have hcase : stepCap9One r a.toNat (if z then 2048 else 0) = 0 := by
      cases a <;> cases z
      · exact hff
      · exact hft
      · exact htf
      · exact htt
    unfold stepCap9One at hcase
    dsimp only at hcase
    rw [step12_eq a z r, okTen_eq_noZeroRun, hsok] at hcase
    dsimp only at hcase
    obtain ⟨hv, hrest2⟩ := lor_eq_zero hcase
    obtain ⟨hgr, hineq⟩ := lor_eq_zero hrest2
    have hshr1 (u : Nat) : Nat.shiftRight u 1 = u / 2 := by
      change u >>> 1 = u / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hshr1 r, hshr1 (stripStep 12 a z r)] at hgr hineq
    rw [nat_land_eq_mod r 11, nat_land_eq_mod (stripStep 12 a z r) 11,
        nat_land_eq_mod r 1, cost9_eq] at hineq
    change Nat.sub (hCap9 (edgeIndex 11 (r / 2) (stripStep 12 a z r / 2))) 9206 = 0 at hgr
    change Nat.sub (459 + cost9 r (stripStep 12 a z r) + vCap9 r +
      hCap9 (edgeIndex 11 (r % 2048) (stripStep 12 a z r % 2048)))
      (1026 * (r % 2) + vCap9 (stripStep 12 a z r) +
      hCap9 (edgeIndex 11 (r / 2) (stripStep 12 a z r / 2))) = 0 at hineq
    exact ⟨Nat.le_of_sub_eq_zero hv, Nat.le_of_sub_eq_zero hgr, Nat.le_of_sub_eq_zero hineq⟩

private theorem foldBin_stepCap9_sound {st ln acc : Nat} (h : foldBin stepCap9 9 st ln acc = 0)
    (hln : ln ≤ 512) (k : Nat) (hk : k < ln) : validCap9 (st + k) :=
  (foldBin_sound stepCap9 validCap9 0 (st + ln)
    (fun _ _ _ _ h0 => stepCap9_sound h0) 9 st ln acc (by omega) (by omega) (by omega) h).2 k hk

@CAP9_BLKS@

private theorem validCap9_all (r : Nat) (hr : r < 4096) : validCap9 r := by
  have hdiv : r / 512 < 8 := by omega
  have hrec : r / 512 * 512 + r % 512 = r := by omega
  rw [← hrec]
  match r / 512, hdiv with
@CAP9_DISPATCH@
  | _ + 8, h => omega

/-- Cap-9 floor `17/38` with direct stability penalty `cost9` for patches outside `wave38Row`. -/
theorem cap9_stability (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 11) N 10) :
    459 * (K * N) + patchSum 11 cost9 x p S K N ≤
      1026 * pooled x p S K N + 8607 * K + 9206 * N := by
  have hb := patch_sum_bound 11 8607 9206
    (fun r s => 459 + cost9 r s) (fun r _ => 1026 * (r % 2))
    (noZeroRun 12 10) vCap9 (fun r s => hCap9 (edgeIndex 11 r s))
    (fun r hr a z hs => validCap9_all r.val r.isLt hr a z hs)
    x p S K N (noZeroRun_of_noWhiteRunOn 11 10 hno)
  rw [patchSum_add, patchSum_const, patchSum_scale, patchSum_black] at hb
  exact hb

/-- Excluding ten adjacent white cells forces limiting bulk density at least `17/38`, attained
by `wave38Row`. -/
theorem bulk_lower_no_ten_whites (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 11) N 10) :
    17 * (K * N) ≤ 38 * pooled x p S K N + 319 * K + 341 * N := by
  have h := cap9_stability x p S K N hno
  omega

/-- The period-38 wave with nine adjacent white cells that attains density `17/38` and equality
in `nine_window_balance`. -/
@[expose] def wave38Row (p : Int) : Bool := (0x292608a009 : Nat).testBit (p % 38).toNat

private def wave38Rows : Array Nat := #[0x292608a009, 0x2ffb1db01e]

private theorem wave38_evol (t : Nat) (p : Int) :
    evol wave38Row t p = wave (fun s => (wave38Rows[s]!).testBit) 38 2 14 t p :=
  wave_evol (by decide) (by decide) (fun q => by simp [wave, wave38Row, wave38Rows])
    (by decide +kernel) t p

/-- `wave38Row` never has ten adjacent white cells. -/
theorem wave38_no_ten_whites : NoWhiteRun wave38Row 10 :=
  wave_no_white_run (by decide) (by decide) wave38_evol 10 (by decide +kernel)

/-- Every `38a × 2b` rectangle of `wave38Row` has black density `34/76 = 17/38`. -/
theorem wave38_attains (p : Int) (S a b : Nat) :
    pooled wave38Row p S (38 * a) (2 * b) = 34 * a * b :=
  wave_pooled (by decide) wave38_evol 34 (by decide +kernel) p S a b

private def wave38Is9 (s i : Nat) : Nat :=
  if (List.range 9).all (fun k => !(wave38Rows[s]!).testBit ((i + k) % 38)) then 1 else 0

private theorem wave38_nine_row_sum :
    sumBelow (fun s => sumBelow (fun i => wave38Is9 s i) 38) 2 = 1 := by decide +kernel

/-- Every `38a × 2b` rectangle of `wave38Row` contains exactly `a * b` starts of nine
consecutive white cells, attaining exact equality `13·76 = 28·34 + 36·1` in
`nine_window_balance`. -/
theorem wave38_nine_windows (p : Int) (S a b : Nat) :
    countWord 9 0 wave38Row p S (38 * a) (2 * b) = a * b := by
  have hind (t : Nat) (q : Int) :
      (if encRowAt wave38Row t (q - 1) 9 = 0 then 1 else 0) =
        wave38Is9 (t % 2) ((q + (14 * (t / 2) : Nat)) % 38).toNat := by
    have hiff : encRowAt wave38Row t (q - 1) 9 = 0 ↔
        (List.range 9).all (fun k => !(wave38Rows[t % 2]!).testBit
          ((((q + (14 * (t / 2) : Nat)) % 38).toNat + k) % 38)) = true := by
      rw [List.all_eq_true]
      constructor
      · intro h0 k hk
        have hk9 := List.mem_range.mp hk
        have hbit := (encAt_encRowAt wave38Row 9 t (q - 1)).2 k hk9
        rw [h0, Nat.zero_testBit, show q - 1 + 1 + (k : Int) = q + k by omega,
            wave38_evol, wave_shift (by decide)] at hbit
        change (!((wave38Rows[t % 2]!).testBit
          ((((q + (14 * (t / 2) : Nat)) % ((38 : Nat) : Int)).toNat + k) % 38))) = true
        rw [← hbit]; rfl
      · intro hall
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit]
        by_cases hk9 : k < 9
        · have h1 := hall k (List.mem_range.mpr hk9)
          rw [(encAt_encRowAt wave38Row 9 t (q - 1)).2 k hk9,
              show q - 1 + 1 + (k : Int) = q + k by omega,
              wave38_evol, wave_shift (by decide)]
          simpa using h1
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (encAt_encRowAt wave38Row 9 t (q - 1)).1
            (Nat.pow_le_pow_right (by decide) (by omega)))
    unfold wave38Is9
    by_cases he : encRowAt wave38Row t (q - 1) 9 = 0
    · have hq := hiff.mp he
      simp only [he, hq, ite_true]
    · have hf : (List.range 9).all (fun k => !(wave38Rows[t % 2]!).testBit
          ((((q + (14 * (t / 2) : Nat)) % 38).toNat + k) % 38)) = false := by
        cases hc : (List.range 9).all _ with
        | false => rfl
        | true => exact absurd (hiff.mpr hc) he
      simp only [he, hf, Bool.false_eq_true, ite_false]
  have hrow (t : Nat) (q : Int) :
      sumBelow (fun i => if encRowAt wave38Row t (q + i - 1) 9 = 0 then 1 else 0) (38 * a) =
        sumBelow (fun i => wave38Is9 (t % 2) i) 38 * a := by
    induction a generalizing q with
    | zero => simp [sumBelow]
    | succ a ih =>
      have hone : sumBelow (fun i => if encRowAt wave38Row t (q + i - 1) 9 = 0 then 1 else 0) 38 =
          sumBelow (fun i => wave38Is9 (t % 2) i) 38 := by
        rw [← sumBelow_cycle (fun i => wave38Is9 (t % 2) i) 38
          ((q + (14 * (t / 2) : Nat)) % 38).toNat]
        refine sumBelow_congr _ fun j _ => ?_
        rw [hind t (q + j), show q + (j : Int) + (14 * (t / 2) : Nat) =
          q + (14 * (t / 2) : Nat) + j by omega]
        have hs := site_add (q + (14 * (t / 2) : Nat)) j 38 (by decide)
        change wave38Is9 (t % 2) ((q + (14 * (t / 2) : Nat) + (j : Int)) % ((38 : Nat) : Int)).toNat = _
        rw [hs]; rfl
      have hrest : sumBelow (fun i =>
            if encRowAt wave38Row t (q + ↑(38 + i) - 1) 9 = 0 then 1 else 0) (38 * a) =
          sumBelow (fun i =>
            if encRowAt wave38Row t (q + 38 + i - 1) 9 = 0 then 1 else 0) (38 * a) :=
        sumBelow_congr _ fun j _ => by rw [show q + ↑(38 + j) - 1 = q + 38 + ↑j - 1 by omega]
      rw [Nat.mul_succ, Nat.add_comm, sumBelow_append, hone, hrest, ih, Nat.mul_succ, Nat.add_comm]
  have hrows (n : Nat) :
      countWord 9 0 wave38Row p S (38 * a) n =
        sumBelow (fun u => sumBelow (fun i => wave38Is9 ((S + u) % 2) i) 38 * a) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [countWord, sumBelow, ih, hrow (S + n) p]
  rw [hrows, sumBelow_mul_right]
  have hcyc : sumBelow (fun u => sumBelow (fun i => wave38Is9 ((S + u) % 2) i) 38) (2 * b) = b := by
    induction b with
    | zero => simp [sumBelow]
    | succ b ih =>
      rw [Nat.mul_succ, sumBelow_append, ih]
      have h2 := sumBelow_cycle (fun s => sumBelow (fun i => wave38Is9 s i) 38) 2 (S + 2 * b)
      rw [wave38_nine_row_sum] at h2
      have heq : sumBelow (fun u => sumBelow (fun i => wave38Is9 ((S + (2 * b + u)) % 2) i) 38) 2 =
          sumBelow (fun u => sumBelow (fun i => wave38Is9 ((S + 2 * b + u) % 2) i) 38) 2 :=
        sumBelow_congr _ fun u _ => by rw [Nat.add_assoc]
      rw [heq, h2]
  rw [hcyc, Nat.mul_comm]

/-! ### 4. Molina `3/5` stability and non-5-divisible period drops -/

/-- Indicator of a width-5 two-row patch outside the `11100` wave. -/
@[expose] def outsideMolina5 (r s : Nat) : Nat :=
  if (0x20010000040000800000080000000 : Nat).testBit (edgeIndex 5 r s) then 0 else 1

private def hMol5 (r : Nat) : Nat := (0x@P_HMOL5@ >>> (4 * r)) % 16

private def gMol5 (e : Nat) : Nat := (0x@P_GMOL5@ >>> (4 * e)) % 16

private theorem molina5_cert :
    ∀ r : Fin 32, true = true → ∀ a z : Bool, true = true →
      hMol5 (stripStep 5 a z r.val) ≤ 9 ∧
      gMol5 (edgeIndex 4 (r.val / 2) (stripStep 5 a z r.val / 2)) ≤ 11 ∧
      (15 * (r.val % 2) + outsideMolina5 r.val (stripStep 5 a z r.val)) + hMol5 r.val +
        gMol5 (edgeIndex 4 (r.val % 16) (stripStep 5 a z r.val % 16)) ≤
      9 + hMol5 (stripStep 5 a z r.val) +
        gMol5 (edgeIndex 4 (r.val / 2) (stripStep 5 a z r.val / 2)) := by
  decide +kernel

/-- Quantitative stability of the `3/5` bulk ceiling: every width-5 patch outside the `11100`
wave pays a `1/15` density penalty. -/
theorem molina_stability (x : Int → Bool) (p : Int) (S K N : Nat) :
    15 * pooled x p S K N + patchSum 4 outsideMolina5 x p S K N ≤
      9 * (K * N) + 9 * K + 11 * N := by
  have hb := patch_sum_bound 4 9 11
    (fun r s => 15 * (r % 2) + outsideMolina5 r s) (fun _ _ => 9)
    (fun _ => true) hMol5 (fun r s => gMol5 (edgeIndex 4 r s))
    molina5_cert x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_add, patchSum_scale, patchSum_black, patchSum_const] at hb
  exact hb

private def nextMolina5 (r : Nat) : Nat :=
  match r with
  | 7 => 25 | 25 => 14 | 14 => 19 | 19 => 28 | 28 => 7 | _ => 0

private def westMolina5 (r : Nat) : Nat :=
  match r with
  | 7 => 14 | 25 => 19 | 14 => 28 | 19 => 7 | 28 => 25 | _ => 0

private def diagMolina5 (r : Nat) : Nat := nextMolina5 (westMolina5 r)

private theorem outsideMolina5_imp :
    ∀ r : Fin 32, ∀ a z : Bool,
      outsideMolina5 r.val (stripStep 5 a z r.val) = 0 →
        (r.val = 7 ∨ r.val = 25 ∨ r.val = 14 ∨ r.val = 19 ∨ r.val = 28) ∧
        stripStep 5 a z r.val = nextMolina5 r.val ∧
        ((2 * r.val + a.toNat) % 32) = westMolina5 r.val := by
  decide +kernel

private def iter5 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => iter5 f n (f r)

private theorem iter5_comm (f : Nat → Nat) (k r : Nat) :
    f (iter5 f k r) = iter5 f (k + 1) r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => simp only [iter5]; exact ih (f r)

private theorem iter5_dvd_of_cycle (f : Nat → Nat)
    (h5 : ∀ r, (r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28) → iter5 f 5 r = r)
    (hno : ∀ k, 1 ≤ k → k ≤ 4 → ∀ r, (r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28) →
      iter5 f k r ≠ r)
    (P r : Nat) (hr : r = 7 ∨ r = 25 ∨ r = 14 ∨ r = 19 ∨ r = 28) (heq : iter5 f P r = r) :
    5 ∣ P := by
  have hadd : ∀ a b y, iter5 f (a + b) y = iter5 f b (iter5 f a y) := by
    intro a; induction a with
    | zero => intro b y; simp [iter5]
    | succ a iha => intro b y; simp only [Nat.succ_add, iter5]; exact iha b (f y)
  have hmod : iter5 f P r = iter5 f (P % 5) r := by
    have hq : ∀ q, iter5 f (5 * q + P % 5) r = iter5 f (P % 5) r := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        rw [show 5 * (q + 1) + P % 5 = 5 + (5 * q + P % 5) by omega, hadd, h5 r hr, ih]
    rw [← hq (P / 5), show 5 * (P / 5) + P % 5 = P by omega]
  rw [hmod] at heq
  have hlt : P % 5 < 5 := Nat.mod_lt P (by decide)
  have hm0 : P % 5 = 0 := by
    by_cases hz : P % 5 = 0
    · exact hz
    · exact absurd heq (hno (P % 5) (by omega) (by omega) r hr)
  exact Nat.dvd_of_mod_eq_zero hm0

private theorem sumBelow_add_fn (f g : Nat → Nat) (k : Nat) :
    sumBelow (fun i => f i + g i) k = sumBelow f k + sumBelow g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumBelow, ih]; omega

private theorem sumBelow_const_le (f : Nat → Nat) (c n : Nat) (h : ∀ k < n, c ≤ f k) :
    c * n ≤ sumBelow f n := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    simp only [sumBelow, Nat.mul_succ]; omega

private theorem sumBelow_eq_zero_imp (f : Nat → Nat) (m : Nat) (h : sumBelow f m = 0) :
    ∀ k < m, f k = 0 := by
  induction m with
  | zero => intro _ hk; omega
  | succ m ih =>
    simp only [sumBelow] at h
    intro k hk
    by_cases hkm : k = m
    · subst hkm; omega
    · exact ih (by omega) k (by omega)

private theorem patchSum_swap (W : Nat) (w : Nat → Nat → Nat) (x : Int → Bool)
    (p : Int) (S K N : Nat) :
    patchSum W w x p S K N =
      sumBelow (fun i => sumBelow (fun n =>
        w (encRowAt x (S + n) (p + i - 1) (W + 1))
          (encRowAt x (S + (n + 1)) (p + i - 1) (W + 1))) N) K := by
  induction N with
  | zero =>
    unfold patchSum
    induction K with
    | zero => rfl
    | succ k ih => rw [sumBelow, ← ih]; rfl
  | succ n ih =>
    rw [patchSum, ih, ← sumBelow_add_fn]
    rfl

private theorem molina_vert_block_defect (x : Int → Bool) (p : Int) (S P : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ j : Nat, j < 5 → evol x (S + P) (p + (j : Int)) = evol x S (p + (j : Int))) :
    1 ≤ sumBelow (fun n =>
      outsideMolina5 (encRowAt x (S + n) (p - 1) 5)
        (encRowAt x (S + (n + 1)) (p - 1) 5)) P := by
  rcases Nat.eq_zero_or_pos (sumBelow (fun n =>
      outsideMolina5 (encRowAt x (S + n) (p - 1) 5)
        (encRowAt x (S + (n + 1)) (p - 1) 5)) P) with hzero | hpos
  · exfalso
    have hall := sumBelow_eq_zero_imp _ P hzero
    have hrow0 : encRowAt x (S + P) (p - 1) 5 = encRowAt x S (p - 1) 5 := by
      refine encAt_unique (x := x) (t := S + P) (j := p - 1) (K := 5) (encAt_encRowAt ..)
        ⟨(encAt_encRowAt x 5 S (p - 1)).1, fun k hk => ?_⟩
      rw [(encAt_encRowAt x 5 S (p - 1)).2 k hk,
          show p - 1 + 1 + (k : Int) = p + (k : Int) by omega]
      exact (hper k hk).symm
    have hiter : ∀ m ≤ P, encRowAt x (S + m) (p - 1) 5 =
        iter5 nextMolina5 m (encRowAt x S (p - 1) 5) := by
      intro m hm
      induction m with
      | zero => simp [iter5]
      | succ m ihm =>
        have henc := encAt_encRowAt x 5 (S + m) (p - 1)
        have hnxt := encAt_unique (encAt_step henc) (encAt_encRowAt x 5 (S + (m + 1)) (p - 1))
        have h0 := hall m (by omega)
        rw [← hnxt] at h0
        have himp := outsideMolina5_imp ⟨_, henc.1⟩
          (evol x (S + m) (p - 1)) (evol x (S + m) (p - 1 + 1 + ((5 : Nat) : Int))) h0
        dsimp only at himp
        rw [← hnxt, himp.2.1, ihm (by omega), iter5_comm nextMolina5]
    have henc0 := encAt_encRowAt x 5 S (p - 1)
    have hnxt0 := encAt_unique (encAt_step henc0) (encAt_encRowAt x 5 (S + 1) (p - 1))
    have h00 := hall 0 (by omega)
    rw [Nat.add_zero, ← hnxt0] at h00
    have hmem := (outsideMolina5_imp ⟨_, henc0.1⟩
      (evol x S (p - 1)) (evol x S (p - 1 + 1 + ((5 : Nat) : Int))) h00).1
    have heq : iter5 nextMolina5 P (encRowAt x S (p - 1) 5) = encRowAt x S (p - 1) 5 := by
      rw [← hiter P (Nat.le_refl _), hrow0]
    exact hndvd (iter5_dvd_of_cycle nextMolina5
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun k hk1 hk4 r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          match k, hk1, hk4 with
          | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => decide
          | 0, h, _ => omega
          | _ + 5, _, h => omega)
      P _ hmem heq)
  · exact hpos

/-- Strict upper-density drop below `3/5` for every vertically `P`-periodic strip with `5 ∤ P`
(in particular every dyadic period `P = 2^e`): limiting density is at most `3/5 - 1/(15 P)`. -/
theorem molina_strict_of_not_dvd_five (x : Int → Bool) (p : Int) (S K P M : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ t, ∀ j < K + 4, evol x (S + t + P) (p + j) = evol x (S + t) (p + j)) :
    15 * P * pooled x p S K (P * M) ≤
      (9 * P - 1) * (K * (P * M)) + 9 * P * K + 11 * P * (P * M) := by
  have hstab := molina_stability x p S K (P * M)
  have hdef : K * M ≤ patchSum 4 outsideMolina5 x p S K (P * M) := by
    rw [patchSum_swap]
    have hcol : ∀ i < K, ∀ m, m ≤ sumBelow (fun n =>
        outsideMolina5 (encRowAt x (S + n) (p + (i : Int) - 1) 5)
          (encRowAt x (S + (n + 1)) (p + (i : Int) - 1) 5)) (P * m) := by
      intro i hi m
      induction m with
      | zero => simp [sumBelow]
      | succ m ihm =>
        rw [Nat.mul_succ, sumBelow_append]
        have hblk := molina_vert_block_defect x (p + (i : Int)) (S + P * m) P hP1 hndvd
          (fun j hj => by
            have h1 := hper (P * m) (i + j) (by omega)
            rwa [show p + ((i + j : Nat) : Int) = p + (i : Int) + (j : Int) by omega] at h1)
        have heq_blk : sumBelow (fun k =>
            outsideMolina5 (encRowAt x (S + (P * m + k)) (p + (i : Int) - 1) 5)
              (encRowAt x (S + (P * m + k + 1)) (p + (i : Int) - 1) 5)) P =
            sumBelow (fun k =>
              outsideMolina5 (encRowAt x (S + P * m + k) (p + (i : Int) - 1) 5)
                (encRowAt x (S + P * m + (k + 1)) (p + (i : Int) - 1) 5)) P :=
          sumBelow_congr _ fun k _ => by
            rw [show S + (P * m + k) = S + P * m + k by omega,
                show S + (P * m + k + 1) = S + P * m + (k + 1) by omega]
        rw [← heq_blk] at hblk; omega
    have hle := sumBelow_const_le _ M K (fun i hi => hcol i hi M)
    rwa [Nat.mul_comm] at hle
  have hmul := Nat.mul_le_mul_left P hstab
  have hdefP : K * (P * M) ≤ P * patchSum 4 outsideMolina5 x p S K (P * M) := by
    have := Nat.mul_le_mul_left P hdef
    rwa [Nat.mul_left_comm] at this
  have h9P : 1 ≤ 9 * P := by omega
  have hsub : (9 * P - 1) * (K * (P * M)) + K * (P * M) = 9 * P * (K * (P * M)) := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel h9P]
  have h1 : P * (15 * pooled x p S K (P * M) + patchSum 4 outsideMolina5 x p S K (P * M)) =
      15 * P * pooled x p S K (P * M) + P * patchSum 4 outsideMolina5 x p S K (P * M) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm P 15]
  have h2 : P * (9 * (K * (P * M)) + 9 * K + 11 * (P * M)) =
      9 * P * (K * (P * M)) + 9 * P * K + 11 * P * (P * M) := by
    have a1 : P * (9 * (K * (P * M))) = 9 * P * (K * (P * M)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm P 9]
    have a2 : P * (9 * K) = 9 * P * K := by rw [← Nat.mul_assoc, Nat.mul_comm P 9]
    have a3 : P * (11 * (P * M)) = 11 * P * (P * M) := by rw [← Nat.mul_assoc, Nat.mul_comm P 11]
    rw [Nat.mul_add, Nat.mul_add, a1, a2, a3]
  omega

private theorem encRowAt_west_eq (x : Int → Bool) (t : Nat) (q : Int) :
    encRowAt x t (q - 2) 5 = (2 * encRowAt x t (q - 1) 5 + (evol x t (q - 1)).toNat) % 32 := by
  refine encAt_unique (x := x) (t := t) (j := q - 2) (K := 5) (encAt_encRowAt ..)
    ⟨Nat.mod_lt _ (by decide), fun k hk => ?_⟩
  rw [show (32 : Nat) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow, decide_eq_true hk,
      Bool.true_and]
  cases k with
  | zero =>
    rw [Nat.testBit_zero, show q - 2 + 1 + ((0 : Nat) : Int) = q - 1 by omega]
    cases evol x t (q - 1) <;> simp [Bool.toNat]
  | succ k' =>
    have hdiv : (2 * encRowAt x t (q - 1) 5 + (evol x t (q - 1)).toNat) / 2 =
        encRowAt x t (q - 1) 5 := by
      cases evol x t (q - 1) <;> simp [Bool.toNat] <;> omega
    rw [Nat.testBit_succ, hdiv, (encAt_encRowAt x 5 t (q - 1)).2 k' (by omega)]
    congr 1; omega

private theorem molina_diag_block_defect (x : Int → Bool) (q : Int) (S P : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ j : Nat, j < 5 → evol x (S + P) (q + (j : Int) - P) = evol x S (q + (j : Int))) :
    1 ≤ sumBelow (fun k =>
      outsideMolina5 (encRowAt x (S + k) (q - k - 1) 5)
        (encRowAt x (S + (k + 1)) (q - k - 1) 5) +
      outsideMolina5 (encRowAt x (S + k) (q - k - 2) 5)
        (encRowAt x (S + (k + 1)) (q - k - 2) 5)) P := by
  rcases Nat.eq_zero_or_pos (sumBelow (fun k =>
      outsideMolina5 (encRowAt x (S + k) (q - k - 1) 5)
        (encRowAt x (S + (k + 1)) (q - k - 1) 5) +
      outsideMolina5 (encRowAt x (S + k) (q - k - 2) 5)
        (encRowAt x (S + (k + 1)) (q - k - 2) 5)) P) with hzero | hpos
  · exfalso
    have hall := sumBelow_eq_zero_imp _ P hzero
    have hrow0 : encRowAt x (S + P) (q - P - 1) 5 = encRowAt x S (q - 1) 5 := by
      refine encAt_unique (x := x) (t := S + P) (j := q - P - 1) (K := 5) (encAt_encRowAt ..)
        ⟨(encAt_encRowAt x 5 S (q - 1)).1, fun k hk => ?_⟩
      rw [(encAt_encRowAt x 5 S (q - 1)).2 k hk,
          show q - 1 + 1 + (k : Int) = q + (k : Int) by omega,
          show q - (P : Int) - 1 + 1 + (k : Int) = q + (k : Int) - P by omega]
      exact (hper k hk).symm
    have hiter : ∀ m ≤ P, encRowAt x (S + m) (q - m - 1) 5 =
        iter5 diagMolina5 m (encRowAt x S (q - 1) 5) := by
      intro m hm
      induction m with
      | zero => simp [iter5]
      | succ m ihm =>
        have hboth := hall m (by omega)
        have h0a : outsideMolina5 (encRowAt x (S + m) (q - m - 1) 5)
            (encRowAt x (S + (m + 1)) (q - m - 1) 5) = 0 := by omega
        have h0b : outsideMolina5 (encRowAt x (S + m) (q - m - 2) 5)
            (encRowAt x (S + (m + 1)) (q - m - 2) 5) = 0 := by omega
        have hencA := encAt_encRowAt x 5 (S + m) (q - m - 1)
        have hnxtA := encAt_unique (encAt_step hencA) (encAt_encRowAt x 5 (S + (m + 1)) (q - m - 1))
        rw [← hnxtA] at h0a
        have himpA := outsideMolina5_imp ⟨_, hencA.1⟩
          (evol x (S + m) (q - m - 1)) (evol x (S + m) (q - m - 1 + 1 + ((5 : Nat) : Int))) h0a
        dsimp only at himpA
        have hwest : encRowAt x (S + m) (q - m - 2) 5 =
            westMolina5 (encRowAt x (S + m) (q - m - 1) 5) := by
          have hw := encRowAt_west_eq x (S + m) (q - m)
          rw [hw, show q - (m : Int) - 1 = q - m - 1 by omega]
          exact himpA.2.2
        have hencB := encAt_encRowAt x 5 (S + m) (q - m - 2)
        have hnxtB := encAt_unique (encAt_step hencB) (encAt_encRowAt x 5 (S + (m + 1)) (q - m - 2))
        rw [← hnxtB] at h0b
        have himpB := outsideMolina5_imp ⟨_, hencB.1⟩
          (evol x (S + m) (q - m - 2)) (evol x (S + m) (q - m - 2 + 1 + ((5 : Nat) : Int))) h0b
        dsimp only at himpB
        have hstep : encRowAt x (S + (m + 1)) (q - (m + 1 : Nat) - 1) 5 =
            diagMolina5 (encRowAt x (S + m) (q - m - 1) 5) := by
          rw [show q - ((m + 1 : Nat) : Int) - 1 = q - m - 2 by omega, ← hnxtB, himpB.2.1, hwest]
          rfl
        rw [hstep, ihm (by omega), iter5_comm diagMolina5]
    have h00 := hall 0 (by omega)
    have h0a : outsideMolina5 (encRowAt x S (q - 1) 5) (encRowAt x (S + 1) (q - 1) 5) = 0 := by
      simpa using (show outsideMolina5 (encRowAt x (S + 0) (q - (0 : Nat) - 1) 5)
        (encRowAt x (S + (0 + 1)) (q - (0 : Nat) - 1) 5) = 0 by omega)
    have henc0 := encAt_encRowAt x 5 S (q - 1)
    have hnxt0 := encAt_unique (encAt_step henc0) (encAt_encRowAt x 5 (S + 1) (q - 1))
    rw [← hnxt0] at h0a
    have hmem := (outsideMolina5_imp ⟨_, henc0.1⟩
      (evol x S (q - 1)) (evol x S (q - 1 + 1 + ((5 : Nat) : Int))) h0a).1
    have heq : iter5 diagMolina5 P (encRowAt x S (q - 1) 5) = encRowAt x S (q - 1) 5 := by
      rw [← hiter P (Nat.le_refl _), hrow0]
    exact hndvd (iter5_dvd_of_cycle diagMolina5
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)
      (fun k hk1 hk4 r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          match k, hk1, hk4 with
          | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ => decide
          | 0, h, _ => omega
          | _ + 5, _, h => omega)
      P _ hmem heq)
  · exact hpos

/-- Strict upper-density drop below `3/5` for every moving-diagonal `P`-periodic strip with
`5 ∤ P` (including settled western strips of any dyadic period `P = 2^e`, where
`evol x (S + t + P) (q - P) = evol x (S + t) q`):
`30 P B ≤ (18 P - 1) K (P M) + 18 P K + 23 P (P M)`, giving limiting ceiling
`3/5 - 1/(30 P)`. For a fixed-period settled western strip of bounded width, the rectangle
must fit inside the strip, so this is a finite estimate whose drop beats the boundary terms
once the strip width exceeds `O(P)`. -/
theorem molina_strict_of_diag_period (x : Int → Bool) (p : Int) (S K P M : Nat)
    (hP1 : 1 ≤ P) (hndvd : ¬ (5 ∣ P))
    (hper : ∀ t, ∀ j < K + 4, evol x (S + t + P) (p + j - P) = evol x (S + t) (p + j)) :
    30 * P * pooled x p S K (P * M) ≤
      (18 * P - 1) * (K * (P * M)) + 18 * P * K + 23 * P * (P * M) := by
  have hstab := molina_stability x p S K (P * M)
  by_cases hKP : K ≤ P
  · have hmul := Nat.mul_le_mul_left (2 * P) hstab
    have hKPN : K * (P * M) ≤ P * (P * M) := Nat.mul_le_mul_right (P * M) hKP
    have h18P : 1 ≤ 18 * P := by omega
    have hsub : (18 * P - 1) * (K * (P * M)) + K * (P * M) = 18 * P * (K * (P * M)) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel h18P]
    have h1 : 2 * P * (15 * pooled x p S K (P * M) + patchSum 4 outsideMolina5 x p S K (P * M)) =
        30 * P * pooled x p S K (P * M) + 2 * P * patchSum 4 outsideMolina5 x p S K (P * M) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, show 2 * P * 15 = 30 * P by omega]
    have h2 : 2 * P * (9 * (K * (P * M)) + 9 * K + 11 * (P * M)) =
        18 * P * (K * (P * M)) + 18 * P * K + 22 * P * (P * M) := by
      have a1 : 2 * P * (9 * (K * (P * M))) = 18 * P * (K * (P * M)) := by
        rw [← Nat.mul_assoc, show 2 * P * 9 = 18 * P by omega]
      have a2 : 2 * P * (9 * K) = 18 * P * K := by
        rw [← Nat.mul_assoc, show 2 * P * 9 = 18 * P by omega]
      have a3 : 2 * P * (11 * (P * M)) = 22 * P * (P * M) := by
        rw [← Nat.mul_assoc, show 2 * P * 11 = 22 * P by omega]
      rw [Nat.mul_add, Nat.mul_add, a1, a2, a3]
    have h23 : 22 * P * (P * M) + P * (P * M) = 23 * P * (P * M) := by
      rw [← Nat.add_mul, show 22 * P + P = 23 * P by omega]
    rw [h1, h2] at hmul
    omega
  · have hPK : P ≤ K := by omega
    have hblock (m : Nat) :
        K - P ≤ 2 * sumBelow (fun k => sumBelow (fun i =>
          outsideMolina5 (encRowAt x (S + P * m + k) (p + i - 1) 5)
            (encRowAt x (S + P * m + (k + 1)) (p + i - 1) 5)) K) P := by
      let f (k i : Nat) := outsideMolina5 (encRowAt x (S + P * m + k) (p + i - 1) 5)
        (encRowAt x (S + P * m + (k + 1)) (p + i - 1) 5)
      have hdiag : K - P ≤ sumBelow (fun d => sumBelow (fun k =>
          f k (P + d - k) + f k (P + d - k - 1)) P) (K - P) := by
        have h1 := sumBelow_const_le (fun d => sumBelow (fun k =>
          f k (P + d - k) + f k (P + d - k - 1)) P) 1 (K - P) (fun d hd => by
          have hbd := molina_diag_block_defect x (p + (P + d : Nat)) (S + P * m) P hP1 hndvd
            (fun j hj => by
              have hp := hper (P * m) (P + d + j) (by omega)
              rwa [show p + ((P + d + j : Nat) : Int) = p + ((P + d : Nat) : Int) + (j : Int) by
                omega] at hp)
          have hcongr : sumBelow (fun k => f k (P + d - k) + f k (P + d - k - 1)) P =
              sumBelow (fun k =>
                outsideMolina5 (encRowAt x (S + P * m + k) (p + ↑(P + d) - ↑k - 1) 5)
                  (encRowAt x (S + P * m + (k + 1)) (p + ↑(P + d) - ↑k - 1) 5) +
                outsideMolina5 (encRowAt x (S + P * m + k) (p + ↑(P + d) - ↑k - 2) 5)
                  (encRowAt x (S + P * m + (k + 1)) (p + ↑(P + d) - ↑k - 2) 5)) P :=
            sumBelow_congr _ fun k hk => by
              dsimp only [f]
              rw [show p + ((P + d - k : Nat) : Int) - 1 = p + ((P + d : Nat) : Int) - ↑k - 1 by
                    omega,
                  show p + ((P + d - k - 1 : Nat) : Int) - 1 = p + ((P + d : Nat) : Int) - ↑k - 2 by
                    omega]
          rw [hcongr]; exact hbd)
        simpa using h1
      have hswap : ∀ Q R, sumBelow (fun d => sumBelow (fun k =>
          f k (P + d - k) + f k (P + d - k - 1)) Q) R =
        sumBelow (fun k => sumBelow (fun d =>
          f k (P + d - k) + f k (P + d - k - 1)) R) Q := by
        intro Q R
        induction R with
        | zero =>
          simp only [sumBelow]
          induction Q with
          | zero => rfl
          | succ q ihq => rw [sumBelow, ← ihq]
        | succ r ihr => rw [sumBelow, ihr, ← sumBelow_add_fn]; rfl
      have hrow_le (k : Nat) (hk : k < P) :
          sumBelow (fun d => f k (P + d - k) + f k (P + d - k - 1)) (K - P) ≤
            2 * sumBelow (fun i => f k i) K := by
        rw [sumBelow_add_fn]
        have hshift_le (off : Nat) (hoff : off + (K - P) ≤ K) :
            sumBelow (fun d => f k (off + d)) (K - P) ≤ sumBelow (fun i => f k i) K := by
          have hsplit : sumBelow (fun i => f k i) (off + (K - P)) =
              sumBelow (fun i => f k i) off + sumBelow (fun d => f k (off + d)) (K - P) :=
            sumBelow_append _ off (K - P)
          have hmono : ∀ a b, a ≤ b → sumBelow (fun i => f k i) a ≤ sumBelow (fun i => f k i) b := by
            intro a b hab
            have : b = a + (b - a) := by omega
            rw [this, sumBelow_append]; omega
          have hm := hmono (off + (K - P)) K hoff
          omega
        have ha : sumBelow (fun d => f k (P + d - k)) (K - P) =
            sumBelow (fun d => f k ((P - k) + d)) (K - P) :=
          sumBelow_congr _ fun d _ => by congr 1; omega
        have hb : sumBelow (fun d => f k (P + d - k - 1)) (K - P) =
            sumBelow (fun d => f k ((P - k - 1) + d)) (K - P) :=
          sumBelow_congr _ fun d _ => by congr 1; omega
        rw [ha, hb]
        have h1 := hshift_le (P - k) (by omega)
        have h2 := hshift_le (P - k - 1) (by omega)
        omega
      have htot_k : sumBelow (fun k => sumBelow (fun d =>
          f k (P + d - k) + f k (P + d - k - 1)) (K - P)) P ≤
          2 * sumBelow (fun k => sumBelow (fun i => f k i) K) P := by
        have hstep : ∀ n ≤ P, sumBelow (fun k => sumBelow (fun d =>
            f k (P + d - k) + f k (P + d - k - 1)) (K - P)) n ≤
            2 * sumBelow (fun k => sumBelow (fun i => f k i) K) n := by
          intro n hn
          induction n with
          | zero => simp [sumBelow]
          | succ n ihn =>
            have h1 := ihn (by omega); have h2 := hrow_le n (by omega)
            simp only [sumBelow, Nat.mul_add]; omega
        exact hstep P (Nat.le_refl P)
      rw [hswap P (K - P)] at hdiag
      exact Nat.le_trans hdiag htot_k
    have hdef : (K - P) * M ≤ 2 * patchSum 4 outsideMolina5 x p S K (P * M) := by
      have hps : ∀ n, patchSum 4 outsideMolina5 x p S K n =
          sumBelow (fun u => sumBelow (fun i =>
            outsideMolina5 (encRowAt x (S + u) (p + i - 1) 5)
              (encRowAt x (S + (u + 1)) (p + i - 1) 5)) K) n := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [patchSum, sumBelow, ih]
      have haux : ∀ m, (K - P) * m ≤ 2 * sumBelow (fun u => sumBelow (fun i =>
            outsideMolina5 (encRowAt x (S + u) (p + i - 1) 5)
              (encRowAt x (S + (u + 1)) (p + i - 1) 5)) K) (P * m) := by
        intro m
        induction m with
        | zero => simp [sumBelow]
        | succ m ihm =>
          rw [Nat.mul_succ, Nat.mul_succ, sumBelow_append, Nat.mul_add]
          have hbm := hblock m
          have hcongr : sumBelow (fun k => sumBelow (fun i =>
                outsideMolina5 (encRowAt x (S + (P * m + k)) (p + i - 1) 5)
                  (encRowAt x (S + (P * m + k + 1)) (p + i - 1) 5)) K) P =
              sumBelow (fun k => sumBelow (fun i =>
                outsideMolina5 (encRowAt x (S + P * m + k) (p + i - 1) 5)
                  (encRowAt x (S + P * m + (k + 1)) (p + i - 1) 5)) K) P :=
            sumBelow_congr _ fun k _ => sumBelow_congr _ fun i _ => by
              rw [show S + (P * m + k) = S + P * m + k by omega,
                  show S + (P * m + k + 1) = S + P * m + (k + 1) by omega]
          rw [hcongr]; omega
      rw [hps]; exact haux M
    have hmul := Nat.mul_le_mul_left (2 * P) hstab
    have hdefP : (K - P) * (P * M) ≤ 2 * P * patchSum 4 outsideMolina5 x p S K (P * M) := by
      have h1 := Nat.mul_le_mul_left P hdef
      have hL : P * ((K - P) * M) = (K - P) * (P * M) := by rw [Nat.mul_left_comm]
      have hR : P * (2 * patchSum 4 outsideMolina5 x p S K (P * M)) =
          2 * P * patchSum 4 outsideMolina5 x p S K (P * M) := by
        rw [← Nat.mul_assoc, Nat.mul_comm P 2]
      rw [hL, hR] at h1; exact h1
    have hKsplit : (K - P) * (P * M) + P * (P * M) = K * (P * M) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hPK]
    have h18P : 1 ≤ 18 * P := by omega
    have hsub : (18 * P - 1) * (K * (P * M)) + K * (P * M) = 18 * P * (K * (P * M)) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel h18P]
    have h1 : 2 * P * (15 * pooled x p S K (P * M) + patchSum 4 outsideMolina5 x p S K (P * M)) =
        30 * P * pooled x p S K (P * M) + 2 * P * patchSum 4 outsideMolina5 x p S K (P * M) := by
      rw [Nat.mul_add, ← Nat.mul_assoc, show 2 * P * 15 = 30 * P by omega]
    have h2 : 2 * P * (9 * (K * (P * M)) + 9 * K + 11 * (P * M)) =
        18 * P * (K * (P * M)) + 18 * P * K + 22 * P * (P * M) := by
      have a1 : 2 * P * (9 * (K * (P * M))) = 18 * P * (K * (P * M)) := by
        rw [← Nat.mul_assoc, show 2 * P * 9 = 18 * P by omega]
      have a2 : 2 * P * (9 * K) = 18 * P * K := by
        rw [← Nat.mul_assoc, show 2 * P * 9 = 18 * P by omega]
      have a3 : 2 * P * (11 * (P * M)) = 22 * P * (P * M) := by
        rw [← Nat.mul_assoc, show 2 * P * 11 = 22 * P by omega]
      rw [Nat.mul_add, Nat.mul_add, a1, a2, a3]
    have h23 : 22 * P * (P * M) + P * (P * M) = 23 * P * (P * M) := by
      rw [← Nat.add_mul, show 22 * P + P = 23 * P by omega]
    rw [h1, h2] at hmul
    omega

/-! ### 5. Sharp `11100` upper price (`9/17` ceiling) and `ring17Row` -/

private def hZ11100 (r : Nat) : Nat := (0x@P_HZ11100@ >>> (4 * r)) % 16

private def gZ11100 (e : Nat) : Nat := (0x@P_GZ11100@ >>> (4 * e)) % 16

private theorem word_11100_cert :
    ∀ r : Fin 32, true = true → ∀ a z : Bool, true = true →
      hZ11100 (stripStep 5 a z r.val) ≤ 11 ∧
      gZ11100 (edgeIndex 4 (r.val / 2) (stripStep 5 a z r.val / 2)) ≤ 10 ∧
      17 * (r.val % 2) + hZ11100 r.val +
        gZ11100 (edgeIndex 4 (r.val % 16) (stripStep 5 a z r.val % 16)) ≤
      (9 + (if r.val % 32 = 7 then 6 else 0)) + hZ11100 (stripStep 5 a z r.val) +
        gZ11100 (edgeIndex 4 (r.val / 2) (stripStep 5 a z r.val / 2)) := by
  decide +kernel

/-- Unconditional sharp upper price for `11100`:
`17 B ≤ 9 K N + 6 Z(11100) + 11 K + 10 N`. -/
theorem bulk_upper_11100_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    17 * pooled x p S K N ≤ 9 * (K * N) + 6 * countWord 5 7 x p S K N + 11 * K + 10 * N := by
  have hb := patch_sum_bound 4 11 10
    (fun r _ => 17 * (r % 2))
    (fun r _ => 9 + (if r % 32 = 7 then 6 else 0))
    (fun _ => true) hZ11100 (fun r s => gZ11100 (edgeIndex 4 r s))
    word_11100_cert x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_scale, patchSum_black, patchSum_add, patchSum_const,
      patchSum_word 4 5 7 6 (by decide)] at hb
  exact hb

/-- Excluding `11100` drops the limiting bulk ceiling from `3/5` to the sharp ceiling `9/17`,
attained by `ring17Row`. -/
theorem bulk_upper_no_11100 (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWordOn 5 7 x p S K N) :
    17 * pooled x p S K N ≤ 9 * (K * N) + 11 * K + 10 * N := by
  have hb := bulk_upper_11100_price x p S K N
  rw [countWord_eq_zero_of_noWordOn hno, Nat.mul_zero, Nat.add_zero] at hb
  exact hb

/-- The period-17 travelling wave (`00011011001011101`, moving 4 cells west per tick) that
avoids `11100` and attains bulk density `9/17`. -/
@[expose] def ring17Row (p : Int) : Bool := (0x174d8 : Nat).testBit (p % 17).toNat

private theorem ring17_evol (t : Nat) (p : Int) :
    evol ring17Row t p = wave (fun _ => Nat.testBit 0x174d8) 17 1 4 t p :=
  wave_evol (by decide) (by decide) (fun q => by simp [wave, ring17Row]) (by decide +kernel) t p

private theorem ring17_no11100_check :
    ∀ i : Fin 17,
      !((0x174d8 : Nat).testBit i.val && (0x174d8 : Nat).testBit ((i.val + 1) % 17) &&
        (0x174d8 : Nat).testBit ((i.val + 2) % 17) &&
        !(0x174d8 : Nat).testBit ((i.val + 3) % 17) &&
        !(0x174d8 : Nat).testBit ((i.val + 4) % 17)) = true := by
  decide +kernel

/-- `ring17Row` never contains the five-cell word `11100`. -/
theorem ring17_no_11100 (p : Int) (S K N : Nat) : NoWordOn 5 7 ring17Row p S K N := by
  intro n _ i _ h7
  let q : Int := p + i + (4 * (S + n) : Nat)
  have h0 := Int.emod_nonneg q (by decide : (17 : Int) ≠ 0)
  have h1 := Int.emod_lt_of_pos q (by decide : (0 : Int) < 17)
  have hbit (k : Nat) (hk : k < 5) :
      (0x174d8 : Nat).testBit (((q % 17).toNat + k) % 17) = (7 : Nat).testBit k := by
    have hb := (encAt_encRowAt ring17Row 5 (S + n) (p + i - 1)).2 k hk
    rw [h7, show p + (i : Int) - 1 + 1 + k = p + i + k by omega,
        ring17_evol, wave_shift (by decide)] at hb
    simpa [q, Nat.div_one] using hb.symm
  have hchk := ring17_no11100_check ⟨(q % 17).toNat, by omega⟩
  have b0 := hbit 0 (by decide); have b1 := hbit 1 (by decide)
  have b2 := hbit 2 (by decide); have b3 := hbit 3 (by decide); have b4 := hbit 4 (by decide)
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at b0
  simp only [b0, b1, b2, b3, b4] at hchk
  cases hchk

/-- Every `17a × N` rectangle of `ring17Row` has black density `9/17`. -/
theorem ring17_attains (p : Int) (S a N : Nat) :
    pooled ring17Row p S (17 * a) N = 9 * a * N := by
  simpa using wave_pooled (by decide) ring17_evol 9 (by decide +kernel) p S a N

end Ruliology.CellularAutomata.Rule30BulkDensityPrices
"""
    subs = {
        "@V_NINE_TREE@": match_tree(vc4, "i", 0, len(vc4)),
        "@H_NINE_TREE@": match_tree(hc4, "i", 0, len(hc4)),
        "@GOOD_R_MASK@": f"{good_r_mask:x}",
        "@GOOD_IDS_TREE@": id_tree(good_ids, "x"),
        "@BLOCK_THMS@": "\n".join(block_thms),
        "@BLOCK_PROOFS@": "\n".join(block_proofs),
        "@NINE_DISPATCH@": nine_dispatch,
        "@V9C@": f"{v9c:x}",
        "@H9C0@": f"{h9c0:x}",
        "@H9C1@": f"{h9c1:x}",
        "@MASK9@": f"{mask9:x}",
        "@CAP9_BLKS@": cap9_blks,
        "@CAP9_DISPATCH@": cap9_dispatch,
        "@P_HMOL5@": f"{p_hMol5:x}",
        "@P_GMOL5@": f"{p_gMol5:x}",
        "@P_HZ11100@": f"{p_hZ11100:x}",
        "@P_GZ11100@": f"{p_gZ11100:x}",
    }
    for k, val in subs.items():
        assert k in tmpl, f"missing placeholder {k}"
        tmpl = tmpl.replace(k, val)
    return tmpl


def main():
    orig = KIT_LOWER.read_text()
    patched = make_lower_patched()
    diff = "".join(
        unified_diff(
            orig.splitlines(True),
            patched.splitlines(True),
            fromfile="a/lean/Ruliology/CellularAutomata/Rule30BulkLowerDensity.lean",
            tofile="b/lean/Ruliology/CellularAutomata/Rule30BulkLowerDensity.lean",
        )
    )
    (HERE / "lower_patch.diff").write_text(diff)
    prices = make_prices_lean()
    (HERE / "Rule30BulkDensityPrices.lean").write_text(prices)
    print(f"Wrote lower_patch.diff ({len(diff)} bytes)")
    print(f"Wrote Rule30BulkDensityPrices.lean ({len(prices)} bytes, {prices.count(chr(10))} lines)")


if __name__ == "__main__":
    main()
