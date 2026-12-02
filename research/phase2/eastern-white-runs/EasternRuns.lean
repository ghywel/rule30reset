import Ruliology.CellularAutomata.Rule30RunReadoutFactors
import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-! Localizing onebluecloud's eastern criterion on the actual singleton orbit. -/
namespace EasternRuns
open Ruliology.CellularAutomata Rule30Jen Rule30CenterRuns Rule30RunReadoutFactors

def Run (a : Nat) (i : Int) (n : Nat) (b : Bool) : Prop :=
  ∀ u < n, cell (a+u) i = b

def Eastern : Prop :=
  ∀ n : Nat, ∃ a j L : Nat, Run a j L false ∧
    (if j%2=1 then j+n<L else j+2*n≤L)

def Solid (i : Int) : Prop := ∀ n, ∃ a b, Run a i n b
def Whites (i : Int) : Prop := ∀ n, ∃ a, Run a i n false

theorem eastern_iff_surplus : Eastern ↔
    ∀ n : Nat, ∃ a j L : Nat, Run a j L false ∧ j+n≤L := by
  constructor
  · intro h n
    obtain ⟨a,j,L,w,b⟩ := h n
    exact ⟨a,j,L,w,by split at b <;> omega⟩
  · intro h n
    obtain ⟨a,j,L,w,b⟩ := h (2*n+1)
    exact ⟨a,j,L,w,by split <;> omega⟩

/-- The first or second half of the centre trace is monochromatic. -/
theorem localize {a j L n : Nat} (white : Run a j L false) (size : j+2*n≤L) :
    (∃ b, Run a 0 n b) ∨ (∃ b, Run (a+n) 0 n b) := by
  obtain ⟨l,profile⟩ := west_of_white a L j white
  have c (u : Nat) (h : u+j<L) : cell (a+u) 0=preRow j (l-u) := by
    simpa only [Int.sub_self] using profile j u h
  by_cases hit : ∃ u, u<n ∧ cell (a+u) 0=true
  · obtain ⟨u,un,on⟩ := hit
    have p := preRow_eq_true ((c _ (by omega)).symm.trans on)
    right
    by_cases odd : j%2=1
    · refine ⟨true, fun v hv => ?_⟩
      rw [Nat.add_assoc,c _ (by omega)]
      exact decide_eq_true ⟨by omega, Or.inl odd⟩
    · refine ⟨false, fun v hv => ?_⟩
      rw [Nat.add_assoc,c _ (by omega)]
      exact decide_eq_false (by omega)
  · exact Or.inl ⟨false, fun u hu => Bool.eq_false_iff.mpr fun b => hit ⟨u,hu,b⟩⟩

/-- Overlapping nine-black shields give n whites, including the tick immediately
after the last of n+8 prescribed black ticks (n>0). -/
theorem east_of_black {a n : Nat} {i : Int} (h : Run a i (n+8) true) :
    Run (a+9) (i+1) n false := by
  open Rule30Realization in
    intro u hu
    have pair := Rule30FiniteBlackRuns.nine_black seed (a+u) i (fun s hs => by
      rw [evol_seed,Nat.add_assoc]
      exact h _ (by omega))
    simpa only [evol_seed,show a+u+9=a+9+u by omega] using pair.1

private theorem black_persists {a n : Nat} {i : Int} (w : Run a i n false)
    {u : Nat} (on : cell (a+u) (i+1)=true) :
    ∀ v, u≤v → v<n → cell (a+v) (i+1)=true := by
  intro v
  induction v with
  | zero => intro hu _; simpa only [show u=0 by omega] using on
  | succ v ih =>
    intro hv vn
    by_cases eq : u=v+1
    · simpa only [eq] using on
    have prev := ih (by omega) (by omega)
    rw [←Nat.add_assoc]
    change rule (cell (a+v) (i+1-1)) (cell (a+v) (i+1)) _=true
    rw [show i+1-1=i by omega,w v (by omega),prev]
    rfl

/-- A monochromatic source at one site can be read at the next site east. -/
theorem solid_east {i : Int} (h : Solid i) : Solid (i+1) := by
  intro n
  obtain ⟨a,b,run⟩ := h (2*n+8)
  cases b with
  | true => exact ⟨a+9,false,east_of_black (fun u hu => run u (by omega))⟩
  | false =>
    by_cases hit : ∃ u, u<n ∧ cell (a+u) (i+1)=true
    · obtain ⟨u,un,on⟩ := hit
      refine ⟨a+n,true,fun v hv => ?_⟩
      rw [Nat.add_assoc]
      exact black_persists run on _ (by omega) (by omega)
    · exact ⟨a,false,fun u hu => Bool.eq_false_iff.mpr fun b => hit ⟨u,hu,b⟩⟩

theorem eastern_solid (h : Eastern) : Solid 0 := by
  intro n
  obtain ⟨a,j,L,w,budget⟩ := h (2*n)
  have size : j+2*n≤L := by split at budget <;> omega
  rcases localize w size with ⟨b,r⟩ | ⟨b,r⟩
  · exact ⟨a,b,r⟩
  · exact ⟨a+n,b,r⟩

private theorem fixed_pair {i : Int} (h : Solid i) : Whites i ∨ Whites (i+1) := by
  by_cases white : Whites i
  · exact Or.inl white
  right
  simp only [Whites, Classical.not_forall] at white
  obtain ⟨m,absent⟩ := white
  intro n
  obtain ⟨a,b,r⟩ := h (m+n+8)
  cases b with
  | false => exact False.elim (absent ⟨a,fun u hu => r u (by omega)⟩)
  | true => exact ⟨a+9,east_of_black (fun u hu => r u (by omega))⟩

private theorem eastern_of_white (j : Nat) (h : Whites j) : Eastern := by
  intro n
  obtain ⟨a,r⟩ := h (j+2*n+1)
  exact ⟨a,j,_,r,by split <;> omega⟩

/-- For any prescribed consecutive pair to the east, one fixed member has
arbitrarily long white runs exactly when the original moving-site budget holds. -/
theorem eastern_iff_fixed_pair (j : Nat) :
    Eastern ↔ Whites j ∨ Whites ((j: Int)+1) := by
  constructor
  · intro h
    apply fixed_pair
    induction j with
    | zero => exact eastern_solid h
    | succ j ih => exact solid_east ih
  · rintro (w | w)
    · exact eastern_of_white j w
    · exact eastern_of_white (j+1) w

theorem eastern_iff_centre : Eastern ↔ Solid 0 :=
  ⟨eastern_solid, fun h => (eastern_iff_fixed_pair 0).mpr (fixed_pair h)⟩

/-- Arbitrarily long witnesses at a fixed site can be taken after any cutoff. -/
theorem late_whites {i : Int} (h : Whites i) (T n : Nat) :
    ∃ a, T≤a ∧ Run a i n false := by
  obtain ⟨a,r⟩ := h (T+n)
  refine ⟨a+T,by omega, fun u hu => ?_⟩
  rw [Nat.add_assoc]
  exact r _ (by omega)

def Patch (a r : Nat) (x : Int → Bool) : Prop :=
  ∀ i : Int, -(r:Int) ≤ i → i ≤ (r:Int) → cell a i = x i

def stripe (phase : Int) (i : Int) := decide ((phase-i)%2=1)

private theorem stripe_fixed (p i : Int) :
    rule (stripe p (i-1)) (stripe p i) (stripe p (i+1)) = stripe p i := by
  unfold stripe
  by_cases h : (p-i)%2=1
  · rw [decide_eq_true h,decide_eq_false (show ¬ (p-(i-1))%2=1 by omega),
        decide_eq_false (show ¬ (p-(i+1))%2=1 by omega)]; rfl
  · rw [decide_eq_false h,decide_eq_true (show (p-(i-1))%2=1 by omega),
        decide_eq_true (show (p-(i+1))%2=1 by omega)]; rfl

/-- With the source on or beyond the eastern end of the window, a surplus
of 3r+2 suffices. Only two specified ages need be inspected. -/
theorem patch_from_distant_white {m a r L : Nat} (hr : r≤m) (budget : m+3*r+2≤L)
    (w : Run a m L false) :
    Patch a r (fun _ => false) ∨ Patch (a+(2*r+1)) r (stripe m) := by
  obtain ⟨l,read⟩ := west_of_white a L m w
  by_cases wait : m+r≤l
  · left
    intro i lo hi
    let k := ((m:Int)-i).toNat
    have cast : (k:Int)=(m:Int)-i := by dsimp [k]; omega
    have eq := read k 0 (by omega)
    rw [show (m:Int)-(k:Int)=i by omega,Nat.add_zero,Nat.sub_zero] at eq
    exact eq.trans (decide_eq_false (by omega))
  · right
    intro i lo hi
    let k := ((m:Int)-i).toNat
    have cast : (k:Int)=(m:Int)-i := by dsimp [k]; omega
    have eq := read k (2*r+1) (by omega)
    rw [show (m:Int)-(k:Int)=i by omega] at eq
    rw [eq]
    unfold preRow stripe
    congr 1
    apply propext
    omega

/-- The moving-site condition produces centred all-white or checkerboard
intervals of every radius, arbitrarily late on the singleton. -/
theorem stationary_patches (h : Eastern) (T r : Nat) :
    ∃ a, T≤a ∧ (Patch a r (fun _ => false) ∨ ∃ p : Int, Patch a r (stripe p)) := by
  have obtainPatch (m : Nat) (hr : r≤m) (hm : m≤r+1) (hw : Whites m) :
      ∃ t, T≤t ∧ (Patch t r (fun _ => false) ∨ Patch t r (stripe m)) := by
    obtain ⟨a,late,w⟩ := late_whites hw T (4*r+5)
    rcases patch_from_distant_white hr (by omega) w with p | p
    · exact ⟨a,late,Or.inl p⟩
    · exact ⟨a+(2*r+1),by omega,Or.inr p⟩
  have some_m : ∃ m : Nat, r≤m ∧ m≤r+1 ∧ Whites m := by
    rcases (eastern_iff_fixed_pair r).mp h with w | w
    · exact ⟨r,by omega,by omega,w⟩
    · exact ⟨r+1,by omega,by omega,w⟩
  obtain ⟨m,hr,hm,w⟩ := some_m
  obtain ⟨t,ht,P⟩ := obtainPatch m hr hm w
  exact ⟨t,ht,P.imp_right (fun s => ⟨m,s⟩)⟩

def Still (a r : Nat) : Prop := Patch a r (cell (a+1))

private theorem still_next {a r : Nat} (h : Still a (r+1)) : Still (a+1) r := by
  intro i lo hi
  change rule (cell a (i-1)) (cell a i) (cell a (i+1)) =
    rule (cell (a+1) (i-1)) (cell (a+1) i) (cell (a+1) (i+1))
  rw [h (i-1) (by omega) (by omega),h i (by omega) (by omega),h (i+1) (by omega) (by omega)]

private theorem run_of_still {a r : Nat} (h : Still a r) : Run a 0 (r+1) (cell a 0) := by
  induction r generalizing a with
  | zero => intro u hu; simp only [show u=0 by omega,Nat.add_zero]
  | succ r ih =>
    have next := ih (still_next h)
    intro u hu
    cases u with
    | zero => rfl
    | succ u =>
      rw [show a+(u+1)=a+1+u by omega]
      exact (next u (by omega)).trans (h 0 (by omega) (by omega)).symm

private theorem still_of_patch {a r : Nat} {x : Int → Bool} (h : Patch a (r+1) x)
    (fixed : ∀ i, rule (x (i-1)) (x i) (x (i+1)) = x i) : Still a r := by
  intro i lo hi
  change cell a i = rule (cell a (i-1)) (cell a i) (cell a (i+1))
  rw [h i (by omega) (by omega),h (i-1) (by omega) (by omega),h (i+1) (by omega) (by omega)]
  exact (fixed i).symm

/-- An exact seed observable: the nearest column that changes in one tick
gets arbitrarily far from zero, at arbitrarily late ages. -/
theorem eastern_iff_still : Eastern ↔ ∀ T r, ∃ a, T≤a ∧ Still a r := by
  constructor
  · intro h T r
    obtain ⟨a,late,shape⟩ := stationary_patches h T (r+1)
    refine ⟨a,late,?_⟩
    rcases shape with w | ⟨p,s⟩
    · exact still_of_patch w (fun _ => rfl)
    · exact still_of_patch s (stripe_fixed p)
  · intro still
    apply eastern_iff_centre.mpr
    intro n
    obtain ⟨a,_,h⟩ := still 0 n
    exact ⟨a,cell a 0,fun u hu => run_of_still h u (by omega)⟩

/-- The same whole-line pattern is approached along arbitrarily late rows. -/
def Returns (x : Int → Bool) := ∀ r : Nat, ∃ a, r≤a ∧ Patch a r x

private theorem smaller {x : Int → Bool} {r s a : Nat} (h : Patch a s x) (le : r≤s) :
    Patch a r x := fun i lo hi => h i (by omega) (by omega)

private theorem eastern_of_returns {x : Int → Bool} (h : Returns x)
    (fixed : ∀ i, rule (x (i-1)) (x i) (x (i+1))=x i) : Eastern := by
  apply eastern_iff_still.mpr
  intro T r
  obtain ⟨a,late,P⟩ := h (T+r+1)
  exact ⟨a,by omega,still_of_patch (smaller P (by omega)) fixed⟩

theorem eastern_iff_returns : Eastern ↔
    Returns (fun _ => false) ∨ Returns (stripe 0) ∨ Returns (stripe 1) := by
  constructor
  · intro h
    by_cases w : Returns (fun _ => false)
    · exact Or.inl w
    by_cases even : Returns (stripe 0)
    · exact Or.inr (Or.inl even)
    right; right
    simp only [Returns,Classical.not_forall] at w even
    obtain ⟨u,noW⟩ := w
    obtain ⟨v,noE⟩ := even
    intro r
    obtain ⟨a,late,p⟩ := stationary_patches h (r+u+v) (r+u+v)
    rcases p with white | ⟨s,striped⟩
    · exact False.elim (noW ⟨a,by omega,smaller white (by omega)⟩)
    have same (p : Int) (par : p%2=s%2) : stripe p = stripe s := by
      funext i
      unfold stripe
      congr 1
      apply propext
      omega
    by_cases e : s%2=0
    · rw [←same 0 (by omega)] at striped
      exact False.elim (noE ⟨a,by omega,smaller striped (by omega)⟩)
    · rw [←same 1 (by omega)] at striped
      exact ⟨a,by omega,smaller striped (by omega)⟩
  · rintro (w | e | o)
    · exact eastern_of_returns w (fun _ => rfl)
    · exact eastern_of_returns e (stripe_fixed 0)
    · exact eastern_of_returns o (stripe_fixed 1)

/-- If a one-tick change sits immediately west of a still pair, it moves into
the pair's first site one tick later. Its two eastern inputs agree in time. -/
theorem west_change_enters (a : Nat) (i : Int)
    (west : cell a (i-1) ≠ cell (a+1) (i-1))
    (mid : cell a i=cell (a+1) i) (east : cell a (i+1)=cell (a+1) (i+1)) :
    cell (a+1) i ≠ cell (a+2) i := by
  change rule (cell a (i-1)) (cell a i) (cell a (i+1)) ≠
    rule (cell (a+1) (i-1)) (cell (a+1) i) (cell (a+1) (i+1))
  rw [mid,east]
  generalize cell a (i-1) = x at *
  generalize cell (a+1) (i-1) = y at *
  generalize cell (a+1) i = c
  generalize cell (a+1) (i+1) = z
  cases x <;> cases y <;> cases c <;> cases z <;> simp_all [rule]

end EasternRuns
