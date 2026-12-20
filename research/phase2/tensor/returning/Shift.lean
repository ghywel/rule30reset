module
public import Branches

/-!
# Bring a late split forward without losing the common prefix

A return after d steps with m common records gives a comparison to
the very same first visit with first contact in [m,m+d). The second
launch may move later, but no observation after twice its original
date is needed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Shift
open Rule30MaskedJen

def First (a b k : Nat) : Prop :=
  (∀ j < k, face (a+j) = face (b+j)) ∧ face (a+k) ≠ face (b+k)

theorem window {a b : Nat} (h : a < b) : ∃ k < b, First a b k := by
  have sep : ∃ i < b, face (a+i) ≠ face (b+i) := by
    apply Classical.byContradiction
    intro no
    have eq (i) (l : i < b) : face (a+i) = face (b+i) :=
      Classical.byContradiction fun ne => no ⟨i,l,ne⟩
    apply window_jen h
    · intro i l
      cases i with
      | zero => exact congrArg Prod.fst (eq 0 (by omega))
      | succ j => exact congrArg out (eq j (by omega))
    · intro i l
      exact congrArg (fun z : Face => z.2.2) (eq i l)
  obtain ⟨k,l,e⟩ := sep
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases prev : ∃ j < k, face (a+j) ≠ face (b+j)
    · obtain ⟨j,t,u⟩ := prev
      exact ih j t (by omega) u
    exact ⟨k,l,fun j t => Classical.byContradiction fun ne => prev ⟨j,t,ne⟩,e⟩

/-- Keep the earlier launch. Add a multiple of d to the second one,
moving the contact closer by exactly that multiple. -/
theorem move {a d k m : Nat} (hd : 0 < d) (lo : m ≤ k)
    (e : First a (a+d) k) :
    ∃ n i, m ≤ i ∧ i < m+d ∧ n*d+i = k ∧ First a (a+d+n*d) i := by
  have fold (n j : Nat) (hj : n*d+j ≤ k) :
      face (a+j) = face (a+(n*d+j)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul] at hj ⊢
      refine (ih (by omega)).trans ?_
      rw [show a+(n*d+d+j) = a+d+(n*d+j) by omega]
      exact e.1 _ (by omega)
  let n := (k-m)/d
  let i := m+(k-m)%d
  have sum : n*d+i = k := by
    have h := Nat.mod_add_div (k-m) d
    rw [Nat.mul_comm d] at h
    unfold i n
    omega
  refine ⟨n,i,by unfold i; omega, Nat.add_lt_add_left (Nat.mod_lt _ hd) m,sum,?_,?_⟩
  · intro j lt
    rw [show a+d+n*d+j = a+d+(n*d+j) by omega]
    exact (fold n j (by omega)).trans (e.1 _ (by omega))
  · intro same
    apply e.2
    rw [show a+d+n*d+i = a+d+k by omega] at same
    have h := fold n i (by omega)
    rw [sum] at h
    exact h.symm.trans same

/-- Any repeated m-step history at distance d admits a same-phase
comparison at that marker, with a contact in its next d records. -/
theorem deadline {a d m : Nat} (hd : 0 < d)
    (agree : ∀ j < m, face (a+j) = face (a+d+j)) :
    ∃ n i, m ≤ i ∧ i < m+d ∧ a+d+n*d+i < 2*(a+d) ∧ First a (a+d+n*d) i := by
  obtain ⟨k,l,e⟩ := window (show a < a+d by omega)
  have s : m ≤ k := Nat.le_of_not_lt fun x => e.2 (agree k x)
  obtain ⟨n,i,u,v,w,f⟩ := move hd s e
  exact ⟨n,i,u,v,by omega,f⟩

end Ruliology.CellularAutomata.Rule30Branches.Shift
