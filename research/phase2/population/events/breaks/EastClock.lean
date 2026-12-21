module
public import Wave

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.EastClock
open Rule30Jen

private abbrev Row := Int → Bool

private def step (y : Row) (i : Int) : Bool := rule (y (i-1)) (y i) (y (i+1))

private def move (q : Int) (y : Row) : Int :=
  if q%5 = 0 ∨ q%5 = 4 then -1 else
  if q%5 = 1 then (if y 1 then 1 else 0) else
  if q%5 = 3 ∨ y 1 = false then 0 else
  if y 2 || y 3 then 2 else if y 4 then 4 else 3

private def Local (q : Int) (y : Row) : Prop :=
  let k := move q y
  let a := weight q y
  let b := weight (q+2+k) (fun i => step y (k+i))
  ((k = -1 ∧ (a = 0 ∨ a = 2) ∧ wave (q-1) = false ∧ wave (q+1) = true)
   ∨ (0 ≤ k ∧ a ≠ 2)) ∧ k ≤ 4 ∧ (a : Int) = b + 3*k + 1 ∧
  step y k ≠ wave (q+2+k) ∧
  (-1 < k → step y (-1) = wave (q+1)) ∧
  (0 < k → step y 0 = wave (q+2)) ∧
  (1 < k → step y 1 = wave (q+3)) ∧
  (2 < k → step y 2 = wave (q+4)) ∧
  (3 < k → step y 3 = wave (q+5))

private theorem local_small (q : Int) (y : Row)
    (ha : y (-2) = wave (q-2)) (hb : y (-1) = wave (q-1)) (hc : y 0 ≠ wave q)
    (hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) : Local q y := by
  have h₀ : y 0 = !wave q := by cases a : y 0 <;> cases b : wave q <;> simp_all
  rcases hq with h|h|h|h|h <;> subst q
  · simp +ground [Local,move,weight,step,rule,ha,hb,h₀,wave]
  · cases h : y 1 <;> simp +ground [Local,move,weight,step,rule,ha,hb,h₀,h,wave]
  · cases h₁ : y 1 <;> cases h₂ : y 2 <;> cases h₃ : y 3 <;> cases h₄ : y 4 <;>
      cases h₅ : y 5 <;>
      simp +ground [Local,move,weight,step,rule,ha,hb,h₀,h₁,h₂,h₃,h₄,h₅,wave]
  · simp +ground [Local,move,weight,step,rule,ha,hb,h₀,wave]
  · simp +ground [Local,move,weight,step,rule,ha,hb,h₀,wave]

private theorem local_all (q : Int) (y : Row)
    (ha : y (-2) = wave (q-2)) (hb : y (-1) = wave (q-1)) (hc : y 0 ≠ wave q) :
    Local q y := by
  have minus (i : Int) : wave (q%5-i) = wave (q-i) := by
    simp only [wave, decide_eq_decide]
    omega
  have h := local_small (q%5) y (by rwa [minus]) (by rwa [minus]) (by simpa [wave] using hc)
    (by omega)
  have W (i : Int) : wave (q%5+i) = wave (q+i) := by simp [wave, Int.emod_add_emod]
  have V (i : Int) : wave (q%5+2+i) = wave (q+2+i) := by
    rw [Int.add_assoc,W,Int.add_assoc]
  have U (i : Int) (y : Row) : weight (q%5+2+i) y = weight (q+2+i) y := by
    simp only [weight, Int.add_assoc, Int.emod_add_emod]
  have J : move (q%5) y = move q y := by simp [move]
  have K : weight (q%5) y = weight q y := by simp [weight]
  simpa only [Local,J,K,U,V,W,minus] using h

private theorem Local.agree {q : Int} {y : Row} (h : Local q y) (i : Int)
    (lo : -1 ≤ i) (hi : i < move q y) : step y i = wave (q+2+i) := by
  unfold Local at h
  dsimp only at h
  obtain ⟨_,top,_,_,a,b,c,d,e⟩ := h
  have : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with z|z|z|z|z <;> subst i
  · rw [show q+2+(-1)=q+1 by omega]; exact a hi
  · rw [Int.add_zero]; exact b hi
  · rw [show q+2+1=q+3 by omega]; exact c hi
  · rw [show q+2+2=q+4 by omega]; exact d hi
  · rw [show q+2+3=q+5 by omega]; exact e hi

private def Front (x : History) (s : Nat) (j p : Int) (u : Nat) : Prop :=
  0 < u ∧ (∀ i : Int, j ≤ i → i < j + u → x s i = wave (p + (i-j))) ∧
    x s (j+u) ≠ wave (p+u)

variable {x : History} {s : Nat} {j p : Int} {u : Nat}

private theorem Front.here (h : Front x s j p u) : x s j = wave p := by
  simpa using h.2.1 j (by omega) (by have := h.1; omega)

set_option maxHeartbeats 800000 in
private theorem next (law : Law x) (fr : Front x s j p u) (drive : x s (j-1) = wave (p-1)) :
    (time (x s) j p u = 1 ∧ wave p = false ∧ wave (p+2) = true ∧ x (s+1) j = false) ∨
    ∃ v : Nat, Front x (s+1) j (p+2) v ∧ time (x s) j p u = time (x (s+1)) j (p+2) v + 1 := by
  rcases fr with ⟨pos,prefix',miss⟩
  have pre (i : Int) (lo : j-1 ≤ i) (hi : i < j+u) : x s i = wave (p+(i-j)) := by
    by_cases e : i = j-1
    · subst i; rwa [show p+(j-1-j) = p-1 by omega]
    exact prefix' i (by omega) hi
  let q : Int := p+u
  let y : Row := fun i => x s (j+u+i)
  let k := move q y
  have inside (i : Int) (lo : -2 ≤ i) (hi : i < 0) : y i = wave (q+i) := by
    unfold y; rw [pre _ (by omega) (by omega),show p+(j+u+i-j)=q+i by unfold q;omega]
  have h : Local q y := local_all q y
    (by rw [inside _ (by decide) (by decide)]; congr)
    (by rw [inside _ (by decide) (by decide)]; congr) (by simpa [y,q])
  have step_eq (i : Int) : x (s+1) (j+u+i) = step y i := by
    rw [law]
    simp only [step,y, show j+u+(i-1)=j+u+i-1 by omega,show j+u+(i+1)=j+u+i+1 by omega]
  have bad : x (s+1) (j+u+k) ≠ wave (q+2+k) := by rw [step_eq]; exact h.2.2.2.1
  have alts : (k = -1 ∧ (weight q y = 0 ∨ weight q y = 2) ∧
      wave (q-1) = false ∧ wave (q+1) = true) ∨ (0 ≤ k ∧ weight q y ≠ 2) := h.1
  by_cases hit : (u:Int)+k = 0
  · left
    rcases alts with ⟨hk,ha,ww,wb⟩|⟨hk,_⟩
    · have hu : u = 1 := by omega
      refine ⟨?_,?_,?_,?_⟩
      · change clock (3*u+weight q y) = 1
        unfold clock; split <;> omega
      · rwa [show p=q-1 by unfold q; omega]
      · rwa [show p+2=q+1 by unfold q; omega]
      · rw [show j+u+k=j by omega,show q+2+k=q+1 by omega,wb] at bad
        simpa using bad
    · omega
  right
  let v := ((u:Int)+k).toNat
  have hv : (v:Int) = u+k := by unfold v; omega
  have nz : 0 < v := by omega
  have hm : j+(v:Int)=j+u+k := by omega
  have hp : p+2+(v:Int)=q+2+k := by unfold q; omega
  refine ⟨v,⟨nz,?_,by rwa [hm,hp]⟩,?_⟩
  · intro i lo hi
    by_cases far : i < j+u-1
    · rw [law,pre (i-1) (by omega) (by omega),pre i (by omega) (by omega),
        pre (i+1) (by omega) (by omega),show p+2+(i-j)=p+(i-j)+2 by omega,wave_step,
        show p+(i-1-j)=p+(i-j)-1 by omega,show p+(i+1-j)=p+(i-j)+1 by omega]
    · let r := i-(j+u)
      have eq : i = j+u+r := by unfold r; omega
      have a := h.agree r (by unfold r; omega) (by change r < k; unfold r; omega)
      rw [eq,step_eq,a,show p+2+(j+u+r-j) = q+2+r by unfold q; omega]
  · let z : Row := fun i => step y (k+i)
    have zb : (fun i => x (s+1) (j+v+i)) = z := by
      funext i
      rw [hm,show j+u+k+i=j+u+(k+i) by omega,step_eq]
    unfold time
    rw [hp,zb]
    change clock (3*u+weight q y) = clock (3*v+weight (q+2+k) z) + 1
    have ab : (weight q y : Int) = weight (q+2+k) z + 3*k + 1 := h.2.2.1
    unfold clock
    split <;> split <;> omega

private theorem through (law : Law x) (fr : Front x s j p u)
    (k : Nat) (hk : k ≤ time (x s) j p u)
    (drive : ∀ n : Nat, n < k → x (s+n) (j-1) = wave (p+2*n-1)) :
    (k < time (x s) j p u ∧ x (s+k) j = wave (p+2*k)) ∨
    (k = time (x s) j p u ∧ x (s+(k-1)) j = false ∧ x (s+k) j = false ∧
      wave (p+2*k) = true) := by
  induction k generalizing s p u with
  | zero => exact Or.inl ⟨time_pos _ _ _ fr.1, by simpa using fr.here⟩
  | succ k ih =>
    have start : x s (j-1) = wave (p-1) := by simpa using drive 0 (by omega)
    rcases next law fr start with ⟨len,a,b,c⟩|⟨v,fr',len⟩
    · have e : k=0 := by omega
      subst k
      right
      simp [len,fr.here,a,b,c]
    · have later (n : Nat) (nlo : n < k) : x (s+1+n) (j-1) = wave (p+2+2*n-1) := by
        rw [show s+1+n=s+(n+1) by omega,drive (n+1) (by omega)]
        congr 1; omega
      rw [show s+(k+1)=s+1+k by omega,show p+2*((↑(k+1:Nat)):Int)=p+2+2*k by omega]
      rcases ih fr' (by omega) later with ⟨lt,eq⟩|⟨atEnd,a,b,c⟩
      · exact Or.inl ⟨by omega,eq⟩
      · have pos := time_pos (x (s+1)) j (p+2) fr'.1
        rw [show s+(k+1-1)=s+1+(k-1) by omega]
        exact Or.inr ⟨by omega,a,b,c⟩

theorem matches_before (law : Law x) (pos : 0 < u)
    (pre : ∀ i : Int, j ≤ i → i < j + u → x s i = wave (p + (i-j)))
    (miss : x s (j+u) ≠ wave (p+u))
    {k : Nat} (hk : k < time (x s) j p u)
    (drive : ∀ n : Nat, n < k → x (s+n) (j-1) = wave (p+2*n-1)) :
    x (s+k) j = wave (p+2*k) := by
  rcases through law ⟨pos,pre,miss⟩ k (Nat.le_of_lt hk) drive with h|h
  · exact h.2
  exact False.elim (Nat.ne_of_lt hk h.1)

/-- A finite 11100 prefix east of j, with a first defect at distance u,
determines the exact first empty while the western driver follows the wave. -/
theorem arrival (law : Law x) (pos : 0 < u)
    (pre : ∀ i : Int, j ≤ i → i < j + u → x s i = wave (p + (i-j)))
    (miss : x s (j+u) ≠ wave (p+u))
    (drive : ∀ k : Nat, k < time (x s) j p u → x (s+k) (j-1) = wave (p+2*k-1)) :
    (∀ k : Nat, k < time (x s) j p u → x (s+k) j = wave (p+2*k)) ∧
    x (s + (time (x s) j p u - 1)) j = false ∧ x (s+time (x s) j p u) j = false := by
  refine ⟨fun k hk => matches_before law pos pre miss hk (fun n hn => drive n (by omega)),?_⟩
  rcases through (p:=p) law ⟨pos,pre,miss⟩ _ (Nat.le_refl _) drive with h|h
  · exact False.elim ((Nat.lt_irrefl _) h.1)
  exact ⟨h.2.1,h.2.2.1⟩

end Ruliology.CellularAutomata.Rule30EventWords.EastClock
