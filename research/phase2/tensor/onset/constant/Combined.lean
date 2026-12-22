module
public import West
public import WaveBasin

/-! The two kinds of exceptional eastern continuation are mutually exclusive.
QW can equivalently be asked on all eastern edits of dying rows. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Realization (evol)
open Rule30Settling
open Rule30ZeroBoundaryBarriers (evol_restart)

def Unbroken (x : Row) := ∃ s j, ∀ n, Band (evol x) s j n

def Ordinary (x : Row) :=
  (∀ j b T, ∃ t, T ≤ t ∧ evol x t j = b ∧ evol x (t+1) j = !b) ∧
  (∀ s j, ∃ n, ¬ Band (evol x) s j n)

theorem ordinary {x : Row} (a : ¬HasConstant x) (b : ¬Unbroken x) : Ordinary x := by
  refine ⟨changes a, fun s j => ?_⟩
  exact Classical.not_forall.mp (fun h => b ⟨s,j,h⟩)

/-- If a single column settles, each fixed triple eventually sees empty
events. If a single triple stays active, no column of any completion settles.
There are only four outcomes for a given western half. -/
theorem four_cases (x : Row) (r : Int) :
    (∃ k, Striped x k ∧ ∀ y, Agrees x y r → HasConstant y ∧ ¬Unbroken y) ∨
    (∃ y, Agrees x y r ∧ Dies y ∧ ∀ z, Agrees x z r → z≠y → Ordinary z) ∨
    (∃ y, Agrees x y r ∧ Unbroken y ∧ ∀ z, Agrees x z r → z≠y → Ordinary z) ∨
    (∀ y, Agrees x y r → Ordinary y) := by
  have across {u v : Row} (a : Agrees x u r) (b : Agrees x v r) : Agrees u v r :=
    fun i l => (a i l).symm.trans (b i l)
  rcases completions x r with ⟨k,h,_⟩|⟨y,p,a,b,c⟩|none
  · left
    refine ⟨k,h,fun y u => ?_⟩
    have f := (has_iff y).mpr (Or.inl ⟨_,u.striped h⟩)
    exact ⟨f,fun v => active_excludes_settling v (across u u) f⟩
  · right;left
    have d := (ring_iff b.1 b.2.1).mp b
    refine ⟨y,a,d,fun z h ne => ordinary (fun w => ne ((c z h).mp w)) ?_⟩
    intro v
    exact active_excludes_settling v (across h a) ((has_iff y).mpr (Or.inr d))
  right;right
  by_cases e : ∃ y, Agrees x y r ∧ Unbroken y
  · obtain ⟨y,u,v⟩ := e
    exact Or.inl ⟨y,u,v,fun z h ne => ordinary (none z h)
      (fun w => ne (active_unique w v (across h u)))⟩
  exact Or.inr (fun y u => ordinary (none y u) (fun w => e ⟨y,u,w⟩))

/-- QW is equivalent to arbitrarily late empty events at *every*
site of *every* row with an initially dying periodic western tail.
The reverse direction already uses the all-white representative. -/
theorem qw_iff : West.QW ↔
    ∀ x y r, Dies x → Agrees x y r → ∀ j : Int, ∀ T : Nat,
      ∃ t, T ≤ t ∧ evol y t j=false ∧ evol y (t+1) j=false := by
  constructor
  · rintro h x y r ⟨d,f⟩ a j T
    let z : History := fun t i => evol y (d+t) (i+j)
    have law : Law z := by
      intro t i
      unfold z
      rw [←Nat.add_assoc,evol,show i-1+j=i+j-1 by omega,show i+1+j=i+j+1 by omega]
    have bound : West.LeftFinite (z 0) := by
      refine ⟨r-d-j+1,fun i l => ?_⟩
      exact (same_left a d (i+j) (by omega)).symm.trans (f _)
    obtain ⟨t,l,b,c⟩ := West.late_of_QW h law bound T
    simp only [z,Int.zero_add,←Nat.add_assoc] at b c
    exact ⟨d+t,by omega,b,c⟩
  rintro h z law ⟨m,f⟩
  have a : Agrees (fun _ => false) (z 0) (m-1) := fun i l => (f i (by omega)).symm
  obtain ⟨t,_,u,v⟩ := h _ _ _ ⟨0,fun _ => rfl⟩ a 0 0
  have eq (n : Nat) : evol (z 0) n = z n := by
    induction n with
    | zero => rfl
    | succ n ih => funext i;rw [evol,ih,law]
  exact ⟨t,by rwa [←eq],by rwa [←eq]⟩

end Ruliology.CellularAutomata.Rule30EventWords
