import GapBudget

/-! Bridge from successive kick distances to the finite state test. -/
namespace SplitForecast.GapBudget

def Next (g : Row) (k a : Nat) :=
  1 ≤ a ∧ g (k+a) = true ∧ ∀ i, 0 < i → i < a → g (k+i) = false

/-- Record the last kick and, when available, the previous return.
The trailing zeros start immediately after the last kick. -/
private def History (g : Row) (n : Nat) (q : State) :=
  q.2.val ≤ n ∧
  (∀ i, i < n → n ≤ i+q.2.val → g i = false) ∧
  (q.1.val ≠ 0 → ∃ k, n = k+1+q.2.val ∧ g k = true ∧
    (q.1.val ≠ 1 → ∃ j, k = j+q.1.val ∧ g j = true ∧ Next g j q.1.val))

private theorem advance {g : Row} {n : Nat} {q : State} (p : History g n q)
    (v : allowed q (g n) = true) : History g (n+1) (move q (g n)) := by
  obtain ⟨a,b,c⟩ := p
  cases eq : g n with
  | false =>
    simp [eq,allowed] at v
    simp only [History,move,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (show q.2.val+1 < 5 by omega)]
    refine ⟨by omega,fun i hi hu => ?_,fun pos => ?_⟩
    · by_cases h : i=n
      · exact h ▸ eq
      exact b i (by omega) (by omega)
    obtain ⟨k,h,u,w⟩ := c pos
    exact ⟨k,by omega,u,w⟩
  | true =>
    simp only [History,move,ite_true]
    refine ⟨by omega,fun i hi hu => by omega,fun _ => ⟨n,by omega,eq,fun r => ?_⟩⟩
    by_cases z : q.1.val = 0
    · simp [z] at r
    simp only [ite_eq_right z]
    obtain ⟨k,h,u,_⟩ := c z
    refine ⟨k,by omega,u,by omega,?_,fun i hi hu => b _ (by omega) (by omega)⟩
    rwa [show k+(q.2.val+1) = n by omega]

theorem legal_of_pairs {g : Row}
    (quiet : ∀ i, ¬ ∀ j < 5, g (i+j) = false)
    (pairs : ∀ j a b, g j = true → Next g j a → Next g (j+a) b →
        [(2,2),(2,4),(2,5),(3,3),(3,5),(4,5),(5,2),(5,3),(5,5)].contains (a,b) = true)
    (returns : ∀ j a, g j = true → Next g j a → 2 ≤ a) : Legal g := by
  have valid (n : Nat) (q : State) (p : History g n q) : allowed q (g n) = true := by
    obtain ⟨a,b,c⟩ := p
    cases eq : g n with
    | false =>
      simp [allowed]
      apply Classical.byContradiction
      intro v
      apply quiet (n-4)
      intro j hj
      by_cases h : n-4+j=n
      · rwa [h]
      exact b _ (by omega) (by omega)
    | true =>
      by_cases z : q.1.val = 0
      · simp [allowed,z]
      obtain ⟨k,h,u,r⟩ := c z
      have nx : Next g k (q.2.val+1) := by
        refine ⟨by omega,?_,fun i hi hu => b _ (by omega) (by omega)⟩
        rwa [show k+(q.2.val+1) = n by omega]
      by_cases w : q.1.val = 1
      · simpa [allowed,w] using returns k _ u nx
      obtain ⟨j,hj,v,s⟩ := r w
      rw [hj] at nx
      simpa [allowed,z,w] using pairs j _ _ v s nx
  intro n
  apply valid
  induction n with
  | zero => simp [walk,History]
  | succ n ih => exact advance ih (valid n _ ih)

end SplitForecast.GapBudget
