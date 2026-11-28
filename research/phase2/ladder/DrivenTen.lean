import StaggeredCover

/-! Ten moving-edge cells contract under eight arbitrary ticks of a common
two-cell driver. Words use the kit's packed orientation (wall at bit zero).
The finite checker stops a branch as soon as its image fits in 27 words. -/
namespace PhaseTwo.DrivenTen

open Ruliology.CellularAutomata Rule30ZeroBoundary.IntegerForm Rule30LateTwins
open PhaseTwo.BlockCover

def step (d x : Nat) : Nat := R (1024*d + x) % 1024

def drive : List Nat → Nat → Nat
  | [], x => x
  | d :: ds, x => drive ds (step d x)

/-- Linear traversal with a bit set for duplicate detection. -/
def collect (d : Nat) : List Nat → Nat → List Nat → List Nat
  | [], _, acc => acc
  | x :: xs, seen, acc =>
    let y := step d x
    if seen.testBit y then collect d xs seen acc
    else collect d xs (seen ||| (1 <<< y)) (y :: acc)

def children (d : Nat) (xs : List Nat) := collect d xs 0 []

private theorem collect_spec (d : Nat) (xs : List Nat) (seen : Nat) (acc : List Nat)
    (h : ∀ y, seen.testBit y = true → y ∈ acc) :
    (∀ y ∈ acc, y ∈ collect d xs seen acc) ∧
    (∀ x ∈ xs, step d x ∈ collect d xs seen acc) := by
  induction xs generalizing seen acc with
  | nil => simp [collect]
  | cons a xs ih =>
    simp only [collect]
    split
    next yes =>
      obtain ⟨old,rest⟩ := ih seen acc h
      exact ⟨old, fun x hx => (List.mem_cons.mp hx).elim
        (fun e => e ▸ old _ (h _ yes)) (rest x)⟩
    next no =>
      have keep : ∀ y, (seen ||| (1 <<< step d a)).testBit y = true →
          y ∈ step d a :: acc := by
        intro y hy
        simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hy
        rcases hy with hold | heq
        · exact List.mem_cons_of_mem _ (h y hold)
        · simp_all
      obtain ⟨old,rest⟩ := ih _ _ keep
      exact ⟨fun y hy => old y (List.mem_cons_of_mem _ hy),
        fun x hx => (List.mem_cons.mp hx).elim
          (fun e => e ▸ old _ (List.mem_cons_self)) (rest x)⟩

theorem step_mem {d x : Nat} {xs : List Nat} (h : x ∈ xs) : step d x ∈ children d xs :=
  (collect_spec d xs 0 [] (by simp)).2 _ h

def small (bound : Nat) : Nat → List Nat → Bool
  | 0, xs => xs.length ≤ bound
  | n+1, xs => xs.length ≤ bound ||
      ([0,1,2,3] : List Nat).all (fun d => small bound n (children d xs))

theorem small_sound {bound : Nat} (ds : List Nat) (xs : List Nat)
    (legal : ∀ d ∈ ds, d < 4) (ok : small bound ds.length xs = true) :
    ∃ C : List Nat, C.length ≤ bound ∧ ∀ x ∈ xs, drive ds x ∈ C := by
  induction ds generalizing xs with
  | nil =>
    exact ⟨xs, of_decide_eq_true ok, fun _ hx => hx⟩
  | cons d ds ih =>
    by_cases h : xs.length ≤ bound
    · exact ⟨xs.map (drive (d::ds)), by simpa, fun _ hx => List.mem_map_of_mem hx⟩
    · simp only [List.length_cons,small,decide_eq_true_eq, Bool.or_eq_true,
        List.all_eq_true] at ok
      have hd := legal d List.mem_cons_self
      have mem : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
      obtain ⟨C,len,covers⟩ := ih (children d xs)
        (fun i hi => legal i (List.mem_cons_of_mem _ hi)) (ok.resolve_left h d mem)
      exact ⟨C,len,fun _ hx => covers _ (step_mem hx)⟩

def drivers : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, u => u%4 :: drivers n (R u)

theorem drivers_length (n u : Nat) : (drivers n u).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [drivers,ih]

theorem drivers_legal (n u : Nat) : ∀ d ∈ drivers n u, d < 4 := by
  induction n generalizing u with
  | zero => simp [drivers]
  | succ n ih =>
    intro d h
    rcases List.mem_cons.mp h with rfl | hd
    · omega
    · exact ih _ _ hd

theorem step_low (x : Nat) : step ((x >>> 10)%4) (x%1024) = R x % 1024 := by
  have eq : 1024*((x >>> 10)%4) + x%1024 = x%4096 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  unfold step
  rw [eq]
  change R (x % 2^12) % 2^10 = R x % 2^10
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have a : 2+i<12 := by omega
    have b : 1+i<12 := by omega
    have c : i<12 := by omega
    simp only [R,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight]
    simp [hi,a,b,c]
  · simp only [Nat.testBit_mod_two_pow]
    simp [hi]

theorem drive_physical (n x : Nat) :
    drive (drivers n (x >>> 10)) (x%1024) = iterR n x % 1024 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simpa only [drivers,drive,step_low,← R_shiftRight,iterR] using ih (R x)

theorem split_check {bound n : Nat} {xs : List Nat}
    (a : small bound n (children 0 xs) = true) (b : small bound n (children 1 xs) = true)
    (c : small bound n (children 2 xs) = true) (d : small bound n (children 3 xs) = true) :
    small bound (n+1) xs = true := by simp [small,a,b,c,d]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eight_checks : small 27 8 (List.range 1024) = true := by
  apply split_check <;> apply split_check <;> apply split_check <;> decide +kernel

/-- The two external bits may be set afresh at every tick. -/
theorem ten_driven {ds : List Nat} (length : ds.length = 8) (h : ∀ d ∈ ds, d < 4) :
    ∃ C : List Nat, C.length ≤ 27 ∧ ∀ x < 1024, drive ds x ∈ C := by
  obtain ⟨C,size,hit⟩ := small_sound ds (List.range 1024) h (length ▸ eight_checks)
  exact ⟨C,size,fun _ hx => hit _ (List.mem_range.mpr hx)⟩

theorem cover_of_check {n bound : Nat} (ok : small bound n (List.range 1024) = true) :
    OneBlock 10 n bound := by
  intro u
  obtain ⟨C,size,hits⟩ := small_sound (drivers n u) (List.range 1024) (drivers_legal n u)
    (by rwa [drivers_length])
  refine ⟨C.map (fun w => 1024 * iterR n u + w), by simpa, fun x hx => ?_⟩
  have mem := hits (x%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [← hx,drive_physical] at mem
  apply List.mem_map.mpr
  refine ⟨_,mem,?_⟩
  have shift := iterR_shiftRight n x 10
  rw [hx,Nat.shiftRight_eq_div_pow] at shift
  rw [← shift]
  exact Nat.div_add_mod _ _

theorem one_block : OneBlock 10 8 27 := cover_of_check eight_checks

/-- At age 10m+8 the outermost 10m cells of every finite nonzero start
    belong to a single set of at most 27^m words. -/
theorem outer_cover (m : Nat) :
    ∃ C : List Nat, C.length ≤ 27^m ∧ ∀ y t : Nat, y ≠ 0 → 10*m+8 ≤ t →
      leading (10*m) (iter F t y) ∈ C :=
  staggered_cover one_block (by decide) m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ten_checks : small 23 10 (List.range 1024) = true := by
  apply split_check <;> apply split_check <;> apply split_check <;> decide +kernel

/-- Sharp ten-tick bound for time-dependent drivers. -/
theorem ten_ticks {ds : List Nat} (length : ds.length = 10) (h : ∀ d ∈ ds, d < 4) :
    ∃ C : List Nat, C.length ≤ 23 ∧ ∀ x < 1024, drive ds x ∈ C := by
  obtain ⟨C,size,hit⟩ := small_sound ds (List.range 1024) h (length ▸ ten_checks)
  exact ⟨C,size,fun _ hx => hit _ (List.mem_range.mpr hx)⟩

theorem sharp_outer_cover (m : Nat) :
    ∃ C : List Nat, C.length ≤ 23^m ∧ ∀ y t : Nat, y ≠ 0 → 10*m+10 ≤ t →
      leading (10*m) (iter F t y) ∈ C :=
  staggered_cover (cover_of_check ten_checks) (by decide) m

end PhaseTwo.DrivenTen
