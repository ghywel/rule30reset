import FirstHitLower
import PhysicalEntropy

/-! First-arrival error bounds with the source chosen *after* seeing the
adjacent-column past. Every counted flip pairs two equal histories; the
selector therefore picks the same source on the two orientations. -/
namespace AdaptiveHit
open FlipRecord (Row flip shifted)
open FirstHitLower (past misses occurred arrival)
open CubeBoundary (sumx total)
open PhysicalEntropy (row coordinate)

abbrev Western (t : Nat) := Fin (t+1) → {p : Int // p≤0} → Bool
abbrev Pair (t : Nat) := Fin (t+1) → Bool × Bool

def adjacent {t : Nat} (z : Western t) : Pair t :=
  fun s => (z s ⟨-1,by decide⟩,z s ⟨0,by decide⟩)

def error {t : Nat} (F : Pair t → Bool) (r : Row) :=
  misses r t (fun z => F (adjacent z))

/-- Reweight by any Boolean predicate on the actual observation. -/
def kept {t : Nat} (keep : Pair t → Bool) (r : Row) (value : Nat) : Nat :=
  if keep (adjacent (past r t)) then value else 0

/-- Within *every chosen set of past words*, at least half the start rows
with a first arrival from a fixed j have a wrong forecast. -/
theorem conditional_pairing (t j : Nat) (x : CubeBoundary.Row) (positive : 0<j) (inside : j≤t+1)
    (keep : Pair t → Bool) (F : Pair t → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => kept keep (row L u) (occurred (row L u) t j)) ≤
      2*sumx (2*L+2) x (fun u => kept keep (row L u) (error F (row L u))) := by
  dsimp only
  let L := t+1
  let k := L+1+j
  let E := fun u => kept keep (row L u) (error F (row L u))
  have hk : k<2*L+2 := by dsimp [k,L]; omega
  have site : coordinate L k=(j:Int) := by dsimp [coordinate,k]; omega
  have charge (u : CubeBoundary.Row) :
      kept keep (row L u) (occurred (row L u) t j) ≤ E u + E (CubeBoundary.flipBit u k) := by
    classical
    dsimp only [E]
    rw [PhysicalEntropy.row_switch _ _ hk,site]
    by_cases hit : arrival (shifted (row L u) j) t j
    · have same := (FirstHitLower.first_contact positive hit).1
      have costs := FirstHitLower.paired_errors positive (fun z => F (adjacent z)) hit
      unfold kept
      rw [same]
      cases keep (adjacent (past (row L u) t)) <;> simp [occurred,hit,error,costs]
    · simp [kept,occurred,hit]
  have h := CubeBoundary.sumx_le (2*L+2) x charge
  rw [CubeBoundary.sumx_add,FirstHitLower.sum_flip _ k hk x E] at h
  change sumx (2*L+2) x (fun u => kept keep (row L u) (occurred (row L u) t j)) ≤ 2*sumx (2*L+2) x E
  omega

private theorem sum_exchange (n k : Nat) (x : CubeBoundary.Row) (f : CubeBoundary.Row → Nat → Nat) :
    sumx n x (fun u => total k (f u))=total k (fun i => sumx n x (fun u => f u i)) := by
  induction k with
  | zero => simp [total,CubeBoundary.sumx_const]
  | succ k ih =>
    change sumx n x (fun u => total k (f u)+f u k) = _
    rw [CubeBoundary.sumx_add,ih]; rfl

private theorem unique_choice (k j : Nat) (v : Nat → Nat) :
    total k (fun i => if j=i then v i else 0) = if j<k then v j else 0 := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih]
    by_cases eq : j=k
    · subst k; simp
    · by_cases lt : j<k <;> simp [eq,lt,show (j<k+1) ↔ j<k by omega]

private theorem total_twice_le (k : Nat) (f g : Nat → Nat) (h : ∀ i<k, f i≤2*g i) :
    total k f ≤ 2*total k g := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    have endBit := h k (by omega)
    have tail := ih (fun i hi => h i (by omega))
    simp only [total,Nat.mul_add]
    exact Nat.add_le_add tail endBit

/-- A selector taking values 0,…,t designates actual eastern sites 1,…,t+1.
No independence between its choice and the observed history is assumed. -/
theorem adaptive_first_hit (t : Nat) (x : CubeBoundary.Row) (choose : Pair t → Fin (t+1))
    (F : Pair t → Bool) :
    let L := t+1
    sumx (2*L+2) x (fun u => occurred (row L u) t ((choose (adjacent (past (row L u) t))).val+1)) ≤
      2*sumx (2*L+2) x (fun u => error F (row L u)) := by
  dsimp only
  let L := t+1
  let n := 2*L+2
  let keep := fun (i : Nat) (z : Pair t) => decide ((choose z).val=i)
  let A := fun (u : CubeBoundary.Row) i => kept (keep i) (row L u) (occurred (row L u) t (i+1))
  let B := fun (u : CubeBoundary.Row) i => kept (keep i) (row L u) (error F (row L u))
  have weights (u : CubeBoundary.Row) (v : Nat → Nat) :
      total L (fun i => kept (keep i) (row L u) (v i)) = v (choose (adjacent (past (row L u) t))).val := by
    simp only [kept,keep,decide_eq_true_eq,unique_choice]
    exact ite_eq_left (show (choose (adjacent (past (row L u) t))).val<L from (choose _).isLt)
  have numerator (u : CubeBoundary.Row) : total L (A u)=
      occurred (row L u) t ((choose (adjacent (past (row L u) t))).val+1) := weights u _
  have errors (u : CubeBoundary.Row) : total L (B u)=error F (row L u) :=
    weights u (fun _ => error F (row L u))
  have bound := total_twice_le L (fun i => sumx n x (fun u => A u i))
    (fun i => sumx n x (fun u => B u i)) (fun i hi =>
      conditional_pairing t (i+1) x (by omega) (by dsimp [L] at hi; omega) (keep i) F)
  rw [←sum_exchange,←sum_exchange,CubeBoundary.sumx_congr n x numerator,CubeBoundary.sumx_congr n x errors] at bound
  exact bound

end AdaptiveHit
