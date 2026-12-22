/-! ## Sharp deadline and numerical examples -/

/-- At a=0, L=1 and Q=3 the first rejecting start cannot be earlier than 2a+L. -/
theorem initial_sharp : Fits observed 0 5 3 := by
  intro i _ hi
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl <;> decide

/-- The settling certificate at width 399 saves 383 ticks. -/
theorem observed_run {a Q L : Nat} (old : 900 ≤ a+L) (pos : 2 ≤ Q) (len : 0 < L) :
    ∃ s, a ≤ s ∧ s+383 ≤ 2*a+L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits observed j (2*Q-2+L) p := by
  obtain ⟨s,h,g,r⟩ := observed_run_of_settled (a:=a) certified_front (by decide) (by omega) old pos len
  exact ⟨s,h,by omega,r⟩

/-- A finite 0111 stretch suffices to test just the east neighbour on the white dates. -/
theorem eastern_run {T a Q L : Nat} (old : 900 ≤ T+4*(a+L))
    (pos : 2 ≤ Q) (len : 0 < L)
    (run : ∀ t, T+4*a ≤ t → t+396 ≤ 2*(T+4*a)+12*L+8*Q →
      (cell t 0 = false ↔ ∃ k : Nat, t = T+4*k)) :
    ∃ s, a ≤ s ∧ T+4*(s+L-1)+385 ≤ 2*(T+4*a)+8*L ∧
      ∀ j, s ≤ j → j < s+L → ∀ p, 0 < p → p ≤ Q →
        ¬ Fits (fun k => cell (T+4*k) 1) j (2*Q-2+L) p := by
  obtain ⟨s,h,g,m⟩ := eastern_run_of_settled (T:=T) (r:=4) (a:=a)
    certified_front (by decide) (by decide) (by omega) old pos len
    (fun t lo hi => run t lo (by omega))
  exact ⟨s,h,by omega,m⟩
