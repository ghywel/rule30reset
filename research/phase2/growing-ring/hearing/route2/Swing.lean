module

public import Motion

/-! Realizing both rhythms in actual infinite histories. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
open Rule30Realization
namespace Front

private theorem read_of {x : Line} {r : Int} {s : Word}
    (h : ∀ i : Nat, i < s.length → x (r+i) = s.getD i false) : Reads x r s := by
  induction s generalizing r with
  | nil => exact True.intro
  | cons b s ih =>
    rw [Reads]
    refine ⟨by simpa using h 0 (by simp), ih ?_⟩
    intro i hi
    rw [show r+1+i=r+((i+1:Nat):Int) by omega]
    exact h (i+1) (by simp; omega)

theorem inhabited (k : Kind) (r : Int) : ∃ y, Band y r k := by
  have c : (code k).isEmpty = false := by cases k <;> decide +kernel
  obtain ⟨s,hs⟩ : ∃ s, s ∈ code k := by
    cases e : code k with
    | nil => simp [e] at c
    | cons a w => exact ⟨a,by simp⟩
  refine ⟨fun i => if i<r then Q (14+r-i) else s.getD (i-r).toNat false,
    fun i hi => ite_eq_left hi,s,hs,read_of ?_⟩
  intro i _
  rw [ite_eq_right (by omega),show (r+(i:Int)-r).toNat=i by omega]

theorem finite (n : Nat) (k : Kind) (r : Int) :
    ∃ y, ∀ t : Nat, t ≤ n → Band (evol y t) (r+6*t) (mode k t) := by
  induction n generalizing r k with
  | zero =>
    obtain ⟨y,h⟩ := inhabited k r
    refine ⟨y,?_⟩
    intro t ht
    obtain rfl : t = 0 := by omega
    rw [show evol y 0 = y by funext i; rfl]; simpa [mode] using h
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih (flip k) (r+6)
    obtain ⟨x,h⟩ := Rule30CanonicalFactors.evol_one_step_fiber_sizes.1 y
    have eq (t : Nat) : evol x (t+1) = evol y t := by
      induction t with
      | zero => exact h
      | succ t ih => funext i; rw [evol,ih,evol]
    refine ⟨x,?_⟩
    intro t ht
    cases t with
    | zero =>
      have a : Band (evol x (0+1)) (r+6) (flip k) := by rw [eq]; simpa [mode] using hy 0 (by omega)
      have b := back (x := evol x 0) (fun _ => rfl) a
      rw [show flip (flip k) = k by cases k <;> rfl] at b
      simpa [mode] using b
    | succ t =>
      rw [eq,show r+6*((t+1:Nat):Int) = r+6+6*t by omega,next_mode,
        show flip (mode k t) = mode (flip k) t by unfold mode; split <;> rfl]
      exact hy t (by omega)

private theorem local_row {x y : Line} {b : Int} (h : ∀ i, i ≤ b → x i = y i)
    (t : Nat) (i : Int) (hi : i+t ≤ b) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih => rw [evol,evol,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem realize (k : Kind) :
    ∃ x : Space, Full x ∧ ∀ t : Nat, Band (x t) (0+6*t) (mode k t) := by
  let f := fun n => (finite n k 0).choose
  have g := fun n => (finite n k 0).choose_spec
  obtain ⟨u,hu⟩ := Rule30BinaryLimits.limit_prefix (fun n j => f n j)
  let y := fun i : Int => if i < 0 then Q (14-i) else u i.toNat
  refine ⟨evol y,fun _ _ => rfl,?_⟩
  intro t
  obtain ⟨n,hn,he⟩ := hu (7*t+39) t
  have same (i : Int) (hi : i ≤ 7*t+38) : y i = f n i := by
    unfold y
    split
    · have v : f n i = Q (14+ (0+6*((0:Nat):Int))-i) := (g n 0 (by omega)).1 i (by omega)
      exact (phase (by omega)).trans v.symm
    · have v := he i.toNat (by omega)
      rw [show (i.toNat:Int) = i by omega] at v
      exact v.symm
  obtain ⟨w,s,hs,a⟩ := g n t hn
  have small (j) : (code j).all (fun v => decide (v.length ≤ 38)) = true := by
    cases j <;> decide +kernel
  have l : s.length ≤ 38 := of_decide_eq_true (List.all_eq_true.mp (small _) _ hs)
  exact ⟨fun i hi => (local_row same t i (by omega)).trans (w i hi),
    s,hs,read_of (fun i hi => (local_row same t _ (by omega)).trans (get a i hi))⟩
end Front

open Front

/-- Sharp examples, with a black diagonal and an adjacent repeating pair
    already in place at time zero. Both orders of the alternating steps occur. -/
theorem rhythms_exist (δ : Int) (h : δ = 0 ∨ δ = 3 ∨ δ = -3) :
    ∃ x d, Full x ∧ (∀ t : Nat, x t (-14-t) = true) ∧ Through x 14 (-1) 0 ∧
      Motion x 14 d δ := by
  obtain ⟨k,ne,rfl⟩ : ∃ k : Kind, k ≠ .clear ∧ δ = delta k := by
    rcases h with rfl|rfl|rfl
    · exact ⟨.fixed,by decide,rfl⟩
    · exact ⟨.near,by decide,rfl⟩
    · exact ⟨.far,by decide,rfl⟩
  obtain ⟨x,hx,w⟩ := Front.realize k
  have u : Through x 14 (-1) 0 :=
    fun i hi t _ => ((w t).1 i (by omega)).trans (phase (by omega))
  refine ⟨x,_,hx,?_,u,travel (by decide) w ne⟩
  intro t
  rw [u _ (by omega) t (by omega)]
  exact (phase (j := 14-(14-(t:Int))+6*t) (by omega)).trans (tile_black 14 t)

end Ruliology.CellularAutomata.Rule30ShortPair
