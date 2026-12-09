import StripExperts
import PlusTwoWindow

/-! The middle of three observed columns. Each candidate forecasts from past
observations. Only after the next reading arrives is its vote tested. -/
namespace ForecastPool

structure Model (α : Type) where
  initial : List α
  forecast : Nat → α → Bool
  next : Nat → Bool

def live (m : Model α) : Nat → List α
  | 0 => m.initial
  | t+1 => (live m t).filter fun s => m.forecast t s == m.next t

def ones (m : Model α) (t : Nat) := (live m t).countP (m.forecast t)

def majority (m : Model α) (t : Nat) : Bool :=
  decide ((live m t).length < 2*ones m t)

def certain (m : Model α) (t : Nat) : Option Bool :=
  if ones m t = 0 then some false
  else if ones m t = (live m t).length then some true else none

def mistakes (m : Model α) : Nat → Nat
  | 0 => 0
  | t+1 => mistakes m t + if majority m t = m.next t then 0 else 1

def abstentions (m : Model α) : Nat → Nat
  | 0 => 0
  | t+1 => abstentions m t + if certain m t = none then 1 else 0

private theorem live_prefix {m n : Model α} (initial : m.initial = n.initial)
    {t : Nat} (forecast : ∀ u ≤ t, m.forecast u = n.forecast u)
    (next : ∀ u < t, m.next u = n.next u) :
    live m t = live n t := by
  induction t with
  | zero => exact initial
  | succ t ih =>
    rw [live,live,ih (fun u hu => forecast u (by omega)) (fun u hu => next u (by omega)),
      forecast t (by omega), next t (by omega)]

theorem causal {m n : Model α} (initial : m.initial = n.initial)
    {t : Nat} (forecast : ∀ u ≤ t, m.forecast u = n.forecast u)
    (next : ∀ u < t, m.next u = n.next u) :
    majority m t = majority n t ∧ certain m t = certain n t := by
  unfold majority certain ones
  rw [live_prefix initial forecast next, forecast t (by omega)]
  exact ⟨rfl,rfl⟩

private theorem survivors_le (m : Model α) (t : Nat) :
    (live m (t+1)).length ≤ (live m t).length :=
  List.length_filter_le ..

private theorem survivors_split (m : Model α) (t : Nat) :
    (m.next t = true → (live m (t+1)).length = ones m t) ∧
    (m.next t = false → (live m (t+1)).length + ones m t = (live m t).length) := by
  constructor
  · intro b
    simp [live, ones, b, List.countP_eq_length_filter]
  · intro b
    simp only [live, ones, b]
    generalize live m t = remaining
    induction remaining with
    | nil => rfl
    | cons s rest ih => cases h : m.forecast t s <;> simp [h] at * <;> omega

private theorem abstention_shrinks (m : Model α) (t : Nat)
    (pause : certain m t = none) :
    (live m (t+1)).length < (live m t).length := by
  have positive : ones m t ≠ 0 := by
    intro z; simp [certain, z] at pause
  have below : ones m t ≠ (live m t).length := by
    intro all; rw [certain, ite_eq_right positive, ite_eq_left all] at pause; contradiction
  have le : ones m t ≤ (live m t).length := List.countP_le_length
  obtain ⟨yes,no⟩ := survivors_split m t
  cases next : m.next t
  · have := no next; omega
  · have := yes next; omega

theorem budgets (m : Model α) (bits : Nat) (init : m.initial.length ≤ 2^bits)
    (nonempty : ∀ t, 0 < (live m t).length) :
    (∀ t, mistakes m t ≤ bits) ∧ (∀ t, abstentions m t + 1 ≤ 2^bits) := by
  constructor
  · apply BlackForecast.halving_budget (fun t => (live m t).length) _ bits
      (by simpa [live] using init) rfl nonempty
    intro t
    by_cases good : majority m t = m.next t
    · exact Or.inl ⟨by simp [mistakes,good], survivors_le m t⟩
    · refine Or.inr ⟨by simp [mistakes,good],?_⟩
      obtain ⟨yes,no⟩ := survivors_split m t
      cases next : m.next t
      · have h := no next
        simp [majority,next] at good
        omega
      · have h := yes next
        simp [majority,next] at good
        omega
  · have inv (t : Nat) : abstentions m t + (live m t).length ≤ 2^bits := by
      induction t with
      | zero => simpa [abstentions,live] using init
      | succ t ih =>
        by_cases pause : certain m t = none
        · have shrinks := abstention_shrinks m t pause
          simp only [abstentions, ite_eq_left pause]; omega
        · have shrinks := survivors_le m t
          simp [abstentions,pause]; omega
    intro t
    have := inv t
    have := nonempty t
    omega


theorem with_true_candidate (m : Model α) (bits : Nat) (init : m.initial.length ≤ 2^bits)
    {s : α} (member : s ∈ m.initial) (predicts : ∀ t, m.forecast t s = m.next t) :
    (∀ t, mistakes m t ≤ bits) ∧
    (∀ t, abstentions m t + 1 ≤ 2^bits) ∧
    (∀ t b, certain m t = some b → m.next t = b) := by
  have stays (t : Nat) : s ∈ live m t := by
    induction t with
    | zero => exact member
    | succ t ih => exact List.mem_filter.mpr ⟨ih,by simp [predicts]⟩
  obtain ⟨mb,ab⟩ := budgets m bits init (fun t => List.length_pos_iff_exists_mem.mpr ⟨s,stays t⟩)
  refine ⟨mb,ab,?_⟩
  intro t b call
  by_cases z : ones m t = 0
  · have bit := List.countP_eq_zero.mp z s (stays t)
    have eq : false = b := Option.some.inj (by simpa only [certain, ite_eq_left z] using call)
    rw [←eq,←predicts]
    cases h : m.forecast t s
    · rfl
    · exact False.elim (bit h)
  · by_cases a : ones m t = (live m t).length
    · have bit := List.countP_eq_length.mp a s (stays t)
      have eq : true = b := Option.some.inj (by simpa only [certain, ite_eq_right z, ite_eq_left a] using call)
      exact (predicts t).symm.trans (bit.trans eq)
    · simp [certain,z,a] at call

/-- Once the candidate count reaches its global minimum it never shrinks
again. The forecaster then calls every tick. -/
theorem eventually_calls (m : Model α) : ∃ T, ∀ t ≥ T, certain m t ≠ none := by
  have mono {a b : Nat} (le : a ≤ b) : (live m b).length ≤ (live m a).length := by
    induction b with
    | zero =>
      rw [Nat.eq_zero_of_le_zero le]
      exact Nat.le_refl _
    | succ b ih =>
      by_cases eq : a=b+1
      · subst a; omega
      · exact Nat.le_trans (survivors_le m b) (ih (by omega))
  have minimum (n : Nat) :
      (∃ T, (live m T).length ≤ n) →
      ∃ T, ∀ u, (live m T).length ≤ (live m u).length := by
    induction n with
    | zero =>
      rintro ⟨T,hT⟩
      exact ⟨T,fun u => by omega⟩
    | succ n ih =>
      by_cases lower : ∃ T, (live m T).length ≤ n
      · exact fun _ => ih lower
      · rintro ⟨T,hT⟩
        exact ⟨T,fun u => by
          have h : ¬(live m u).length ≤ n := fun small => lower ⟨u,small⟩
          omega⟩
  obtain ⟨T,minT⟩ := minimum _ ⟨0,Nat.le_refl _⟩
  refine ⟨T,?_⟩
  intro t ht pause
  have small := abstention_shrinks m t pause
  have a := mono ht
  have b := minT (t+1)
  omega

end ForecastPool
namespace ThreeForecast
open StripExperts (Trace strip seeds seed_length actual_strip)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)

structure Observed where
  west : Trace
  middle : Trace
  east : Trace

abbrev Candidate := Trace × Trace

def candidates (k l : Nat) : List Candidate :=
  (seeds k).flatMap fun left => (seeds l).map fun right => (left, right)

theorem candidate_count (k l : Nat) : (candidates k l).length = 2^(k+l) := by
  unfold candidates
  rw [Nat.pow_add, ← seed_length k]
  generalize seeds k = left
  induction left with
  | nil => simp
  | cons a xs ih => simp [ih, seed_length, Nat.add_mul, Nat.add_comm]

def prediction (o : Observed) (k l t : Nat) (s : Candidate) : Bool :=
  rule (strip o.west o.middle k s.1 t k) (o.middle t)
    (strip o.middle o.east l s.2 t 1)

private theorem strip_prefix {A B A' B' : Trace} (k t : Nat) (s : Trace)
    (left : ∀ u ≤ t, A u = A' u) (right : ∀ u ≤ t, B u = B' u) :
    ∀ j, strip A B k s t j = strip A' B' k s t j := by
  induction t with
  | zero => simp [strip, left 0, right 0]
  | succ t ih =>
    have old := ih (fun u hu => left u (by omega)) (fun u hu => right u (by omega))
    intro j
    simp only [strip, left (t+1) (by omega), right (t+1) (by omega), old]

def SamePast (o p : Observed) (t : Nat) : Prop :=
  ∀ u ≤ t, o.west u = p.west u ∧ o.middle u = p.middle u ∧ o.east u = p.east u

private theorem prediction_prefix {o p : Observed} {k l t : Nat} (h : SamePast o p t)
    (s : Candidate) : prediction o k l t s = prediction p k l t s := by
  unfold prediction
  rw [strip_prefix k t s.1 (fun u hu => (h u hu).1) (fun u hu => (h u hu).2.1),
      (h t (by omega)).2.1,
      strip_prefix l t s.2 (fun u hu => (h u hu).2.1) (fun u hu => (h u hu).2.2)]

def physical (x : Int → Bool) (k l : Nat) (centre : Int) : Observed :=
  ⟨fun t => evol x t (centre-(k+1:Nat)), fun t => evol x t centre,
   fun t => evol x t (centre+(l+1:Nat))⟩

def pairModel (o : Observed) (k l : Nat) : ForecastPool.Model Candidate :=
  ⟨candidates k l, prediction o k l, fun t => o.middle (t+1)⟩

open ForecastPool (majority certain mistakes abstentions)

theorem pair_causal {o p : Observed} {k l t : Nat} (h : SamePast o p t) :
    majority (pairModel o k l) t = majority (pairModel p k l) t ∧
    certain (pairModel o k l) t = certain (pairModel p k l) t :=
  ForecastPool.causal (m := pairModel o k l) (n := pairModel p k l) (t := t) rfl
    (fun u hu => funext (prediction_prefix (fun v hv => h v (by omega))))
    (fun u hu => (h (u+1) (by omega)).2.1)

/-- At gaps k+1 and l+1, forecast the centre of any physical row.
The two budgets refer to separate policies: majority and unanimity. -/
theorem physical_bounds (x : Int → Bool) (k l : Nat) (p : Int) :
    let m := pairModel (physical x k l p) k l
    (∀ t, mistakes m t ≤ k+l) ∧ (∀ t, abstentions m t + 1 ≤ 2^(k+l)) ∧
    (∀ t b, certain m t = some b → evol x (t+1) p = b) := by
  obtain ⟨left,leftMem,leftOk⟩ := actual_strip x (p-(k+1:Nat)) k
  obtain ⟨right,rightMem,rightOk⟩ := actual_strip x p l
  have pos : p-↑(k+1:Nat)+↑(k+1:Nat) = p := by omega
  simp only [pos] at leftOk
  let m := pairModel (physical x k l p) k l
  have member : (left,right) ∈ m.initial :=
    List.mem_flatMap.mpr ⟨left,leftMem,List.mem_map.mpr ⟨right,rightMem,rfl⟩⟩
  have answer (t : Nat) : m.forecast t (left,right) = m.next t := by
    unfold m pairModel physical prediction
    simp only [leftOk t k (by omega), rightOk t 1 (by omega), evol]
    rw [show p-↑(k+1:Nat)+k=p-1 by omega]
    rfl
  exact ForecastPool.with_true_candidate m (k+l) (by simp [m,pairModel,candidate_count]) member answer

/-- Start scoring at physical age 3. Each initial western strip uses
the local +2 formula for its guess of the two neighbouring bits. -/
def plusTwoModel (o : Observed) (k : Nat) : ForecastPool.Model Trace :=
  ⟨seeds k, fun s seed =>
    PlusTwoWindow.centreFrom (fun t => strip o.west o.middle k seed t k) o.middle o.east s,
    fun s => o.middle (s+4)⟩

theorem plusTwo_causal {o p : Observed} {k s : Nat} (h : SamePast o p (s+3)) :
    majority (plusTwoModel o k) s = majority (plusTwoModel p k) s ∧
    certain (plusTwoModel o k) s = certain (plusTwoModel p k) s := by
  refine ForecastPool.causal (m := plusTwoModel o k) (n := plusTwoModel p k) (t := s) rfl
    ?_ (fun u hu => (h (u+4) (by omega)).2.1)
  intro u hu
  funext seed
  unfold plusTwoModel PlusTwoWindow.centreFrom PlusTwoWindow.eastFrom
  dsimp only
  have w (v : Nat) (hv : v ≤ s+3) :=
    strip_prefix k v seed (fun j hj => (h j (by omega)).1)
      (fun j hj => (h j (by omega)).2.1) k
  rw [w u (by omega), w (u+3) (by omega)]
  simp only [(h u (by omega)).2.1, (h (u+1) (by omega)).2.1, (h (u+2) (by omega)).2.1,
    (h (u+3) (by omega)).2.1, (h u (by omega)).2.2,
    (h (u+1) (by omega)).2.2, (h (u+2) (by omega)).2.2]

/-- With +2, after three warm-up updates, there are only k unknown western
bits to learn. The right strip's initial bit costs no additional mistake. -/
theorem physical_plus_two_bounds (x : Int → Bool) (k : Nat) :
    let m := plusTwoModel (physical x k 1 0) k
    (∀ s, mistakes m s ≤ k) ∧ (∀ s, abstentions m s + 1 ≤ 2^k) ∧
    (∀ s b, certain m s = some b → evol x (s+4) 0 = b) := by
  let west : Int := -(k+1:Nat)
  obtain ⟨seed,member,valid⟩ := actual_strip x west k
  have e0 : west+↑(k+1:Nat) = 0 := by dsimp [west]; omega
  have e1 : west+k = -1 := by dsimp [west]; omega
  simp only [e0] at valid
  let m := plusTwoModel (physical x k 1 0) k
  have answer (s : Nat) : m.forecast s seed = m.next s := by
    unfold m plusTwoModel physical
    change PlusTwoWindow.centreFrom
      (fun t => strip (fun t => evol x t west) (fun t => evol x t 0) k seed t k)
      (fun t => evol x t 0) (fun t => evol x t 2) s = evol x (s+4) 0
    have w : (fun t => strip (fun t => evol x t west) (fun t => evol x t 0) k seed t k) =
      fun t => evol x t (-1) := funext fun t => by rw [valid t k (by omega),e1]
    rw [w,PlusTwoWindow.centre_exact]
  exact ForecastPool.with_true_candidate m k (by simp [m,plusTwoModel,seed_length]) member answer


/-- At any fixed gaps, the unanimous policy eventually reports the right
centre colour on every tick along each physical history. -/
theorem physical_eventual (x : Int → Bool) (k l : Nat) (p : Int) :
    ∃ T, ∀ t ≥ T,
      certain (pairModel (physical x k l p) k l) t = some (evol x (t+1) p) := by
  let m := pairModel (physical x k l p) k l
  obtain ⟨T, calls⟩ := ForecastPool.eventually_calls m
  refine ⟨T,?_⟩
  intro t ht
  change certain m t = _
  cases h : certain m t with
  | none => exact False.elim (calls t ht h)
  | some b =>
    have right := (physical_bounds x k l p).2.2 t b h
    rw [right]

end ThreeForecast
