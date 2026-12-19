module
public import Parity

/-!
# A single graph for all periods at a fixed depth

Edges join oriented records at compulsory dates sharing a phase. The
persistent edges survive every modulus and every cutoff. Their finite
number allows one common modulus and cutoff for all observers.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
open Rule30Jen

abbrev Record (D : Nat) := Fin (D+1) → Bool

/-- All dates where a report must be retained, with arbitrary available memory. -/
def Required (D : Nat) (m : Nat → Nat) (t : Nat) : Prop :=
  D-1 ≤ m t ∧ m t ≤ t ∧ cell t 0 = false ∧ FirstEastError (m t) cell t

variable {D : Nat} {S : Nat → Prop}

/-- Edges before adding the complementary copies. -/
def Together (S : Nat → Prop) (p N : Nat) (r s : Record D) : Prop :=
  ∃ v w, N ≤ v ∧ N ≤ w ∧ S v ∧ S w ∧ v % p = w % p ∧
    aligned D v = r ∧ aligned D w = s

def Persistent (S : Nat → Prop) (r s : Record D) : Prop :=
  ∀ p N : Nat, 0 < p → Together S p N r s

theorem refineClock {p q N T : Nat} (dv : p ∣ q) (le : N ≤ T) {r s : Record D}
    (e : Together S q T r s) : Together S p N r s := by
  obtain ⟨v,w,h,k,a,b,eq,c,d⟩ := e
  have g := congrArg (fun x => x % p) eq
  simp only [Nat.mod_mod_of_dvd _ dv] at g
  exact ⟨v,w,by omega,by omega,a,b,g,c,d⟩

private def words : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun _ => false]
  | n+1 => [false,true].flatMap fun b =>
      (words n).map fun f => Fin.cases (motive := fun _ => Bool) b f

private theorem covers (n : Nat) (r : Fin n → Bool) : r ∈ words n := by
  induction n with
  | zero =>
    rw [words, List.mem_singleton]
    exact funext fun j => Fin.elim0 j
  | succ n ih =>
    rw [words,List.mem_flatMap]
    refine ⟨r 0,by cases r 0 <;> simp, List.mem_map.mpr ⟨fun j => r j.succ,ih _,?_⟩⟩
    funext j
    cases j using Fin.cases <;> simp

private theorem eliminate (S : Nat → Prop) (L : List (Record D × Record D)) :
    ∃ p N : Nat, 0 < p ∧ ∀ e ∈ L, Together S p N e.1 e.2 → Persistent S e.1 e.2 := by
  induction L with
  | nil => exact ⟨1,0,by decide,by simp⟩
  | cons e l ih =>
    obtain ⟨p,N,h,prev⟩ := ih
    by_cases k : Persistent S e.1 e.2
    · refine ⟨p,N,h,?_⟩
      intro u hu g
      rcases List.mem_cons.mp hu with rfl|h'
      · exact k
      · exact prev _ h' g
    have bad : ∃ q T : Nat, 0 < q ∧ ¬Together S q T e.1 e.2 := by
      apply Classical.byContradiction
      intro no
      exact k fun q T hq => Classical.byContradiction fun a => no ⟨q,T,hq,a⟩
    obtain ⟨q,T,hq,miss⟩ := bad
    refine ⟨p*q,N+T,Nat.mul_pos h hq,?_⟩
    intro u hu g
    rcases List.mem_cons.mp hu with a|h'
    · subst u
      exact (miss (refineClock (Nat.dvd_mul_left q p) (by omega) g)).elim
    · exact prev _ h' (refineClock (Nat.dvd_mul_right p q) (by omega) g)

/-- The same graph is obtained at every finer modulus and later cutoff. -/
theorem stabilize (D : Nat) (S : Nat → Prop) :
    ∃ p N : Nat, 0 < p ∧ ∀ q T : Nat, 0 < q → p ∣ q → N ≤ T →
      ∀ r s : Record D, Together S q T r s ↔ Persistent S r s := by
  let a := words (D+1)
  obtain ⟨p,N,h,b⟩ := eliminate S (a.flatMap fun r => a.map fun s => (r,s))
  refine ⟨p,N,h,?_⟩
  intro q T pos mul late r s
  have mem : (r,s) ∈ a.flatMap (fun r => a.map fun s => (r,s)) :=
    List.mem_flatMap.mpr ⟨r,covers _ _, List.mem_map.mpr ⟨s,covers _ _,rfl⟩⟩
  exact ⟨fun e => b _ mem (refineClock mul late e), fun e => e q T pos⟩

def Respects (E : Record D → Record D → Prop) (F : AlignedReadout D) : Prop :=
  ∀ r s, E r s → F r = F s

/-- Matching is only required on S after the given cutoff. -/
def Fills (S : Nat → Prop) (F : AlignedReadout D) (p N : Nat) : Prop :=
  ∃ L : Nat → Bool, (∀ t, L (t+p) = L t) ∧ ∀ t ≥ N, S t → F (aligned D t) = L t

private theorem periodicEq {p : Nat} {L : Nat → Bool} (h : ∀ t, L (t+p) = L t)
    {v w : Nat} (e : v % p = w % p) : L v = L w := by
  have step (t n : Nat) : L (t+p*n) = L t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  have hv := step (v%p) (v/p)
  have hw := step (w%p) (w/p)
  rw [Nat.mod_add_div,e] at hv
  rw [Nat.mod_add_div] at hw
  exact hv.trans hw.symm

theorem fill_iff (S : Nat → Prop) (F : AlignedReadout D) (p N : Nat) :
    Fills S F p N ↔ Respects (Together S p N) F := by
  constructor
  · rintro ⟨L,h,a⟩ _ _ ⟨v,w,hv,hw,c,d,e,rfl,rfl⟩
    rw [a _ hv c,a _ hw d]
    exact periodicEq h e
  · intro a
    classical
    let L := fun t => decide (∃ w ≥ N, S w ∧ w % p = t % p ∧ F (aligned D w) = true)
    refine ⟨L,fun t => by simp only [L,Nat.add_mod_right],?_⟩
    intro v hv c
    apply Bool.eq_iff_iff.mpr
    unfold L
    rw [decide_eq_true_eq]
    constructor
    · exact fun g => ⟨v,hv,c,rfl,g⟩
    · rintro ⟨w,hw,d,e,g⟩
      exact (a _ _ ⟨v,w,hv,hw,c,d,e.symm,rfl,rfl⟩).trans g

theorem eventually_iff (S : Nat → Prop) (F : AlignedReadout D) :
    (∃ p N : Nat, 0 < p ∧ Fills S F p N) ↔ Respects (Persistent S) F := by
  constructor
  · rintro ⟨p,N,h,b⟩ r s e
    exact (fill_iff S F p N).mp b r s (e p N h)
  · intro a
    obtain ⟨p,N,h,g⟩ := stabilize D S
    exact ⟨p,N,h,(fill_iff S F p N).mpr fun r s e =>
      a _ _ ((g p N h (Nat.dvd_refl _) (Nat.le_refl _) r s).mp e)⟩

end Ruliology.CellularAutomata.Rule30DiagonalReversal.Network
