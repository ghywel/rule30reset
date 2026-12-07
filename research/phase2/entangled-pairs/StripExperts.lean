import BlackForecast

/-! Online majority and unanimous black-parent forecasts for the physical
strip between any two sites. The candidate list keeps initial interiors;
the two observed endpoint traces drive each candidate forward. -/
namespace StripExperts
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)

abbrev Trace := Nat → Bool

def cons (b : Bool) (s : Trace) : Trace
  | 0 => b
  | j+1 => s j

def seeds : Nat → List Trace
  | 0 => [fun _ => false]
  | k+1 => (seeds k).map (cons false) ++ (seeds k).map (cons true)

theorem seed_length (k : Nat) : (seeds k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [seeds,ih,Nat.pow_succ]; omega

theorem seed_covers (k : Nat) (f : Trace) :
    ∃ s ∈ seeds k, ∀ j < k, s j = f j := by
  induction k generalizing f with
  | zero => exact ⟨_, List.Mem.head [], fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨s,hs,matchTail⟩ := ih (fun j => f (j+1))
    refine ⟨cons (f 0) s, ?_, ?_⟩
    · cases h : f 0 with
      | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
      | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => exact matchTail j (by omega)

def strip (A B : Trace) (k : Nat) (s : Trace) : Nat → Nat → Bool
  | 0,j => if j=0 then A 0 else if j=k+1 then B 0 else s (j-1)
  | t+1,j => if j=0 then A (t+1) else if j=k+1 then B (t+1) else
      rule (strip A B k s t (j-1)) (strip A B k s t j) (strip A B k s t (j+1))

def prediction (A B : Trace) (k t : Nat) (s : Trace) := !(strip A B k s t k)

def keep (A B : Trace) (k t : Nat) (s : Trace) :=
  !B t || (prediction A B k t s == B (t+1))

def live (A B : Trace) (k : Nat) : Nat → List Trace
  | 0 => seeds k
  | t+1 => (live A B k t).filter (keep A B k t)

def ones (A B : Trace) (k t : Nat) :=
  (live A B k t).countP (prediction A B k t)

def majority (A B : Trace) (k t : Nat) :=
  decide ((live A B k t).length < 2*ones A B k t)

def mistakes (A B : Trace) (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => mistakes A B k t + if B t = true ∧ majority A B k t ≠ B (t+1) then 1 else 0

/-- A unanimous black-parent call uses only data through tick t. -/
def certain (A B : Trace) (k t : Nat) : Option Bool :=
  if !B t then none else
  if ones A B k t = 0 then some false else
  if ones A B k t = (live A B k t).length then some true else none

def abstentions (A B : Trace) (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => abstentions A B k t + if B t = true ∧ certain A B k t = none then 1 else 0

theorem actual_strip (r : Int → Bool) (i : Int) (k : Nat) :
    let A := fun t => evol r t i
    let B := fun t => evol r t (i+(k+1:Nat))
    ∃ s ∈ seeds k, ∀ t j, j ≤ k+1 → strip A B k s t j = evol r t (i+j) := by
  dsimp only
  obtain ⟨s,hs,initial⟩ := seed_covers k (fun j => r (i+(j+1:Nat)))
  refine ⟨s,hs,?_⟩
  intro t
  induction t with
  | zero =>
    intro j hj
    by_cases z : j=0
    · simp [strip,z]
    by_cases endpt : j=k+1
    · simp [strip,endpt]
    simp only [strip,z,endpt,↓reduceIte,evol]
    exact (initial (j-1) (by omega)).trans (by congr 1; omega)
  | succ t ih =>
    intro j hj
    by_cases z : j=0
    · simp [strip,z]
    by_cases endpt : j=k+1
    · simp [strip,endpt]
    simp only [strip,z,endpt,↓reduceIte,evol,ih (j-1) (by omega),ih j hj,ih (j+1) (by omega)]
    congr 1 <;> congr 1 <;> omega

theorem true_survives (r : Int → Bool) (i : Int) (k : Nat) :
    let A := fun t => evol r t i
    let B := fun t => evol r t (i+(k+1:Nat))
    ∃ s, ∀ t, s ∈ live A B k t ∧ (B t = true → prediction A B k t s = B (t+1)) := by
  obtain ⟨s,hs,valid⟩ := actual_strip r i k
  let A := fun t => evol r t i
  let B := fun t => evol r t (i+(k+1:Nat))
  have good (t : Nat) (black : B t = true) : prediction A B k t s = B (t+1) := by
    unfold prediction
    rw [valid t k (by omega)]
    have h := BlackForecast.black_exact r t _ black
    unfold B
    rw [h,show i+↑(k+1:Nat)-1 = i+k by omega]
  have always (t : Nat) : s ∈ live A B k t := by
    induction t with
    | zero => exact hs
    | succ t ih =>
      apply List.mem_filter.mpr
      refine ⟨ih,?_⟩
      cases h : B t <;> simp [keep,h,good]
  exact ⟨s,fun t => ⟨always t, good t⟩⟩

private theorem opposite_count {α : Type} (p : α → Bool) (l : List α) :
    (l.filter (fun a => !(p a))).length + l.countP p = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x <;> simp [hx] at * <;> omega

private theorem shrinks (A B : Trace) (k t : Nat) :
    (live A B k (t+1)).length ≤ (live A B k t).length :=
  List.length_filter_le ..

private theorem black_pool (A B : Trace) (k t : Nat) (hb : B t = true) :
    (B (t+1) = true → (live A B k (t+1)).length = ones A B k t) ∧
    (B (t+1) = false → (live A B k (t+1)).length + ones A B k t = (live A B k t).length) := by
  constructor
  · intro h
    have hk : keep A B k t = prediction A B k t := by funext s; simp [keep,hb,h]
    rw [live,hk]
    exact List.countP_eq_length_filter.symm
  · intro h
    have hk : keep A B k t = fun s => !(prediction A B k t s) := by funext s; simp [keep,hb,h]
    rw [live,hk]
    exact opposite_count _ _

theorem online_bounds (A B : Trace) (k : Nat) (survives : ∀ t, 0 < (live A B k t).length) :
    (∀ t, mistakes A B k t ≤ k) ∧
    (∀ t, abstentions A B k t + 1 ≤ 2^k) := by
  constructor
  · apply BlackForecast.halving_budget (fun t => (live A B k t).length) _ k
      (by simp [live,seed_length]) rfl survives
    intro t
    by_cases bad : B t = true ∧ majority A B k t ≠ B (t+1)
    · right
      refine ⟨by simp [mistakes,bad],?_⟩
      have split := black_pool A B k t bad.1
      have wrong := bad.2
      cases nxt : B (t+1) with
      | false =>
        have eq := split.2 nxt
        simp [majority,nxt] at wrong
        omega
      | true =>
        have eq := split.1 nxt
        simp [majority,nxt] at wrong
        omega
    · exact Or.inl ⟨by simp [mistakes,bad],shrinks A B k t⟩
  · have inv (t : Nat) : abstentions A B k t + (live A B k t).length ≤ 2^k := by
      induction t with
      | zero => simp [abstentions,live,seed_length]
      | succ t ih =>
        have shrink := shrinks A B k t
        by_cases pause : B t = true ∧ certain A B k t = none
        · have hw : ¬((!B t) = true) := by simp [pause.1]
          have z : ones A B k t ≠ 0 := by
            intro eq
            have absent := pause.2
            rw [certain,ite_eq_right hw,ite_eq_left eq] at absent
            contradiction
          have a : ones A B k t ≠ (live A B k t).length := by
            intro eq
            have absent := pause.2
            rw [certain,ite_eq_right hw,ite_eq_right z,ite_eq_left eq] at absent
            contradiction
          have sp := black_pool A B k t pause.1
          rw [abstentions,ite_eq_left pause]
          cases nxt : B (t+1) with
          | false => have := sp.2 nxt; omega
          | true => have := sp.1 nxt; omega
        · rw [abstentions,ite_eq_right pause]; omega
    exact fun t => by have := inv t; have := survives t; omega

theorem unanimous_correct (A B : Trace) (k t : Nat) (s : Trace)
    (mem : s ∈ live A B k t)
    (real : B t = true → prediction A B k t s = B (t+1)) :
    ∀ b, certain A B k t = some b → B (t+1) = b := by
  intro b call
  cases h : B t with
  | false => simp [certain,h] at call
  | true =>
    have pred := real h
    by_cases no : ones A B k t = 0
    · simp [certain,h,no] at call
      have z := List.countP_eq_zero.mp no s mem
      rw [pred] at z
      cases nxt : B (t+1) with
      | false => exact call.symm
      | true => exact False.elim (z nxt)
    · by_cases all : ones A B k t = (live A B k t).length
      · have yes := List.countP_eq_length.mp all s mem
        have hw : ¬((!B t) = true) := by simp [h]
        rw [certain,ite_eq_right hw,ite_eq_right no,ite_eq_left all] at call
        exact (pred.symm.trans yes).trans (Option.some.inj call)
      · simp [certain,h,no,all] at call

theorem physical_forecast (r : Int → Bool) (i : Int) (k : Nat) :
    let A := fun t => evol r t i
    let B := fun t => evol r t (i+(k+1:Nat))
    (∀ t, mistakes A B k t ≤ k) ∧
    (∀ t, abstentions A B k t + 1 ≤ 2^k) ∧
    (∀ t b, certain A B k t = some b → B (t+1) = b) := by
  obtain ⟨s,h⟩ := true_survives r i k
  have bounds := online_bounds _ _ k (fun t => List.length_pos_iff_exists_mem.mpr ⟨s,(h t).1⟩)
  exact ⟨bounds.1,bounds.2,fun t => unanimous_correct _ _ k t s (h t).1 (h t).2⟩

/-- Three times the expected mistakes through any horizon when every black
parent gets the deterministic majority forecast and a white parent gets
a black prediction with probability one third. -/
theorem physical_total (r : Int → Bool) (i : Int) (k n : Nat) :
    let A := fun t => evol r t i
    let B := fun t => evol r t (i+(k+1:Nat))
    3 * mistakes A B k n + BlackForecast.cost B n ≤ 3*k+n+1 := by
  let A := fun t => evol r t i
  let B := fun t => evol r t (i+(k+1:Nat))
  change 3 * mistakes A B k n + BlackForecast.cost B n ≤ 3*k+n+1
  have hb : mistakes A B k n ≤ k := (physical_forecast r i k).1 n
  have hw := BlackForecast.expected_error_bound B n
  omega

end StripExperts
