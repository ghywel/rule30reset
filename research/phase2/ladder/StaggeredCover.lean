import BlockCover

namespace PhaseTwo.BlockCover

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30LateTwins

theorem growing_width {y : Nat} (hz : y ≠ 0) (t : Nat) :
    (iter F t y).log2 = y.log2+t := by
  have top := Top_iter (top_log2 hz) t
  have nz : iter F t y ≠ 0 := by
    intro h
    have := top.1
    simp [h] at this
  exact Top_unique (top_log2 nz) top

theorem longer_cut (k B y : Nat) (room : k+B ≤ y.log2+1) :
    leading (k+B) y >>> B = leading k y := by
  unfold leading
  rw [← Nat.shiftRight_add]
  congr 1
  omega

theorem leading_later {y : Nat} (hz : y ≠ 0) (s H k : Nat)
    (room : k ≤ y.log2+s+1) :
    leading k (iter F (s+H) y) = iterR H (leading k (iter F s y)) := by
  simp only [leading,growing_width hz]
  rw [← iter_F_shiftRight,← iter_add]
  congr 1
  omega

def bands (E : Nat → List Nat) : Nat → List Nat
  | 0 => [0]
  | m+1 => (bands E m).flatMap E

theorem bands_size {E : Nat → List Nat} {M : Nat} (size : ∀ u, (E u).length ≤ M) (m : Nat) :
    (bands E m).length ≤ M^m := by
  have length (L : List Nat) : (L.flatMap E).length ≤ L.length*M := by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      have := size a
      omega
  induction m with
  | zero => simp [bands]
  | succ m ih =>
    rw [bands,Nat.pow_succ]
    exact Nat.le_trans (length _) (Nat.mul_le_mul_right _ ih)

/-- A new block starts its H common-driver ticks once the previous cover
has formed and the whole new block exists. -/
theorem staggered_hits {B H : Nat} {E : Nat → List Nat}
    (covers : ∀ u x, x >>> B = u → iterR H x ∈ E u) (fast : H ≤ B) (m : Nat) :
    ∀ y t : Nat, y ≠ 0 → B*m+H ≤ t → leading (B*m) (iter F t y) ∈ bands E m := by
  induction m with
  | zero =>
    intro y t _ _
    simp only [bands,Nat.mul_zero,leading,Nat.sub_zero,List.mem_singleton,Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt Nat.lt_log2_self
  | succ m ih =>
    intro y t hz ht
    rw [Nat.mul_succ] at ht ⊢
    let s := t-H
    have split : s+H=t := by dsimp [s]; omega
    have old : B*m+H ≤ s := by dsimp [s]; omega
    have room : B*m+B ≤ y.log2+s+1 := by dsimp [s]; omega
    have cut := longer_cut (B*m) B (iter F s y) (by rwa [growing_width hz])
    rw [←split,leading_later hz s H _ room]
    exact List.mem_flatMap.mpr ⟨_,ih y s hz old,covers _ _ cut⟩

theorem staggered_cover {B H M : Nat} (one : OneBlock B H M) (fast : H ≤ B) (m : Nat) :
    ∃ C : List Nat, C.length ≤ M^m ∧ ∀ y t : Nat, y ≠ 0 → B*m+H ≤ t →
      leading (B*m) (iter F t y) ∈ C := by
  classical
  let E u := Classical.choose (one u)
  exact ⟨bands E m, bands_size (fun u => (Classical.choose_spec (one u)).1) m,
    staggered_hits (fun u => (Classical.choose_spec (one u)).2) fast m⟩

end PhaseTwo.BlockCover
