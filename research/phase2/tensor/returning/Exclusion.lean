module
public import Predictor

/-!
# Finite obstructions to permanent prediction

An immediate centre fork rejects a marker. Otherwise a predictor must
have a recurrent child with the observed next centre, and this child is
also a predictor. This proves the inference rules behind the search.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Branches.Exclusion
open Predictor

private theorem refl (s k : Nat) : Agree k s s := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

private theorem chain {s k t u m : Nat} (h : Agree k s t) (b : k ≤ m) (g : Agree m t u) :
    Agree k s u :=
  ⟨fun i l => (h.1 i l).trans (g.1 i (by omega)),
   fun i l => (h.2 i l).trans (g.2 i (by omega))⟩

private theorem grow {t u k : Nat} (h : Agree k t u)
    (c : C (t+k+1) = C (u+k+1)) (w : W (t+k) = W (u+k)) : Agree (k+1) t u := by
  constructor
  · intro i l
    by_cases e : i=k+1
    · rw [e,← Nat.add_assoc,← Nat.add_assoc];exact c
    exact h.1 i (by omega)
  · intro i l
    by_cases e : i=k
    · rw [e];exact w
    exact h.2 i (by omega)

theorem inheritPrediction {s k t m : Nat} (pr : Predictor.Predictor s k)
    (b : k ≤ m) (h : Agree k s t) (r : Rec t m) : Predictor.Predictor t m := by
  refine ⟨r,?_⟩
  intro v n l g
  exact pr.2 v n (by omega) (chain h b g)

theorem immediate {s k t u : Nat} (a : Agree k s t) (b : Agree k s u)
    (d : C (t+k+1) ≠ C (u+k+1)) : ¬ Predictor.Predictor s k := by
  intro pr
  have f := pr.2 s k (Nat.le_refl k) (refl s k) pr.1
  exact d ((f t a).trans (f u b).symm)

private theorem oneWest {s k : Nat} (r : Rec s k) :
    ∃ b : Bool, ∀ n, ∃ t ≥ n, Agree k s t ∧ W (t+k)=b := by
  by_cases f : ∀ n, ∃ t ≥ n, Agree k s t ∧ W (t+k)=false
  · exact ⟨false,f⟩
  have z : ∃ n, ¬∃ t ≥ n, Agree k s t ∧ W (t+k)=false := by
    apply Classical.byContradiction
    intro no
    exact f (fun n => Classical.byContradiction fun bad => no ⟨n,bad⟩)
  obtain ⟨n,hn⟩ := z
  refine ⟨true,?_⟩
  intro m
  obtain ⟨t,g,a⟩ := r (n+m)
  refine ⟨t,by omega,a,?_⟩
  cases e : W (t+k) with
  | true => rfl
  | false => exact False.elim (hn ⟨t,by omega,a,e⟩)

theorem child {s k : Nat} (pr : Predictor.Predictor s k) :
    ∃ t, Agree k s t ∧ C (t+k+1) = C (s+k+1) ∧ Predictor.Predictor t (k+1) := by
  obtain ⟨b,f⟩ := oneWest pr.1
  obtain ⟨t,_,a,x⟩ := f 0
  have q := pr.2 s k (Nat.le_refl k) (refl s k) pr.1
  refine ⟨t,a,q t a,inheritPrediction pr (by omega) a ?_⟩
  intro n
  obtain ⟨u,l,d,y⟩ := f n
  have e : Agree k t u := ⟨fun i g => (a.1 i g).symm.trans (d.1 i g),
                             fun i g => (a.2 i g).symm.trans (d.2 i g)⟩
  exact ⟨u,l,grow e ((q t a).trans (q u d).symm) (x.trans y.symm)⟩

theorem forced {s k : Nat} (pr : Predictor.Predictor s k)
    (fixY : ∀ t, Agree k s t → Y (t+k) = Y (s+k)) : Predictor.Predictor s (k+1) := by
  have h := refl s k
  refine inheritPrediction pr (by omega) h ?_
  intro n
  obtain ⟨t,l,a⟩ := pr.1 n
  refine ⟨t,l,grow a (pr.2 s k (by omega) h pr.1 t a).symm ?_⟩
  apply Classical.byContradiction
  intro bad
  exact (predictorCancels pr (Nat.le_refl k) h pr.1 h a bad).2 (fixY t a).symm

theorem black {s k : Nat} (pr : Predictor.Predictor s k)
    (x : C (s+k) = true) : Predictor.Predictor s (k+1) := by
  apply forced pr
  intro t a
  change (C (t+k) || _) = (C (s+k) || _)
  rw [← a.1 k (Nat.le_refl k),x]
  rfl

theorem shorter {m : Nat} (no : ∀ s, ¬ Predictor.Predictor s m) :
    ∀ k ≤ m, ∀ s, ¬ Predictor.Predictor s k := by
  intro k e s pr
  have more (j : Nat) : ∃ t, Predictor.Predictor t (k+j) := by
    induction j with
    | zero => exact ⟨s,pr⟩
    | succ j ih =>
      obtain ⟨t,h⟩ := ih
      obtain ⟨u,_,_,f⟩ := child h
      exact ⟨u,f⟩
  obtain ⟨t,h⟩ := more (m-k)
  rw [Nat.add_sub_of_le e] at h
  exact no t h

end Ruliology.CellularAutomata.Rule30Branches.Exclusion
