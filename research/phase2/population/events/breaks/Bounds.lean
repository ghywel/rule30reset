module
public import EastClock
public import Ruliology.CellularAutomata.Rule30Diagonals

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.EastClock

theorem clock_bounds (r : Int → Bool) (j p : Int) (u : Nat) :
    3*u - 4 ≤ time r j p u ∧ time r j p u ≤ 3*u + 17 := by
  have bound (q : Int) (y : Int → Bool) : weight q y ≤ 21 := by
    unfold weight
    repeat' first | decide | split
  have := bound (p+u) (fun k => r (j+u+k))
  unfold time clock
  split <;> omega

variable {x : History} {s N : Nat} {j p : Int}

private theorem forced (law : Law x)
    (base : x s j = wave p)
    (drive : ∀ k : Nat, k < N → x (s+k) (j-1) = wave (p+2*k-1))
    (active_site : ∀ k : Nat, k < N → (x (s+k) j || x (s+k+1) j) = true)
    (limit : Nat)
    (small : ∀ u : Nat, 0 < u → u ≤ limit →
      (∀ i : Int, j ≤ i → i < j+u → x s i = wave (p+(i-j))) →
      time (x s) j p u ≤ N)
    (u : Nat) (len : u ≤ limit) :
    x s (j+u) = wave (p+u) := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases pos : u = 0
    · subst u; simpa using base
    have pre (i : Int) (lo : j ≤ i) (hi : i < j+u) : x s i = wave (p+(i-j)) := by
      have h := ih (i-j).toNat (by omega) (by omega)
      rwa [show (↑(i-j).toNat : Int) = i-j by omega,show j+(i-j)=i by omega] at h
    apply Classical.byContradiction
    intro miss
    have lim : time (x s) j p u ≤ N := small u (by omega) len pre
    have a := arrival law (by omega) pre miss (fun k hk => drive k (by omega))
    have lower := time_pos (x s) j p (u:=u) (by omega)
    have ac := active_site (time (x s) j p u - 1) (by omega)
    rw [show s+(time (x s) j p u - 1)+1=s+time (x s) j p u by omega,a.2.1,a.2.2] at ac
    cases ac

/-- Under the travelling drive and without any empties, the monitored
bit identifies an initial eastern interval. No initial dates are lost. -/
theorem heard (law : Law x)
    (base : x s j = wave p)
    (drive : ∀ k : Nat, k < N → x (s+k) (j-1) = wave (p+2*k-1))
    (active_site : ∀ k : Nat, k < N → (x (s+k) j || x (s+k+1) j) = true)
    (u : Nat) (len : 3*u+17 ≤ N) :
    x s (j+u) = wave (p+u) := by
  apply forced law base drive active_site u _ u (Nat.le_refl u)
  intro v _ lt _
  have a := (clock_bounds (x s) j p v).2
  omega

private theorem phaseBit (n : Nat) : bit n = wave (n : Int) := by
  unfold bit wave
  simp only [decide_eq_decide]
  omega

private theorem band_drive (law : Law x) (h : Band x s j N)
    (ordinary : triple x s j = motif (phase (triple x s j))) (len : 3 ≤ N) :
    let p := (phase (triple x s j) : Int)+2
    x s (j+2) = wave p ∧
    (∀ k : Nat, k < N → x (s+k) (j+2-1) = wave (p+2*k-1)) ∧
    (∀ k : Nat, k < N → (x (s+k) (j+2) || x (s+k+1) (j+2)) = true) := by
  let q := phase (triple x s j)
  change triple x s j = motif q at ordinary
  have pair := band_pair law h (by omega)
  change Pair x (s+1) (j+1) (N-1) (q+3) at pair
  refine ⟨?_,?_,?_⟩
  · have e : x s (j+2) = bit (q+2) := congrArg (fun z => z.2.2) ordinary
    rw [e,phaseBit]
    congr 1
  · intro k hk
    rw [show j+2-1 = j+1 by omega]
    cases k with
    | zero =>
      have e : x s (j+1) = bit (q+1) := congrArg (fun z => z.2.1) ordinary
      rw [Nat.add_zero,e,phaseBit]
      congr 1; omega
    | succ k =>
      have e := (pair k (by omega)).1
      rw [show s+(k+1)=s+1+k by omega,e,phaseBit]
      congr 1; omega
  · intro k hk
    have a := h k hk
    simp only [active, triple, Bool.and_eq_true] at a
    exact a.2

/-- An ordinary launch keeps the first row itself aligned to the east.
The exceptional 010 launch is covered by restarting one tick later. -/
theorem band_east (law : Law x) (h : Band x s j N)
    (ordinary : triple x s j = motif (phase (triple x s j)))
    (u : Nat) (len : 3*u+17 ≤ N) :
    x s (j+2+u) = wave ((phase (triple x s j) : Int)+2+u) := by
  obtain ⟨b,d,a⟩ := band_drive law h ordinary (by omega)
  exact heard law b d a u len

private theorem white_weight (q : Int) (y : Int → Bool) (u r : Nat)
    (lim : u ≤ r+2) (w : ∀ i : Int, (r:Int) < u+i → y i = false) :
    3*u + weight q y ≤ 3*r + 11 := by
  by_cases near : r < u + 1
  · unfold weight
    rw [w 1 (by omega)]
    simp only [Bool.not_false,↓reduceIte]
    repeat' first | omega | split
  by_cases middle : r < u + 4
  · unfold weight
    rw [w 4 (by omega),w 5 (by omega)]
    simp only [Bool.false_eq_true,↓reduceIte]
    repeat' first | omega | split
  unfold weight
  repeat' first | omega | split

private theorem finite_delay {r u : Nat} (y : Int → Bool)
    (lim : u ≤ r+3)
    (clear : ∀ i : Int, j+r < i → y i = false)
    (pre : ∀ i : Int, j ≤ i → i < j+u → y i = wave (p+(i-j))) :
    time y j p u ≤ 3*r+7 := by
  unfold time
  have n : 3*u + weight (p+u) (fun i => y (j+u+i)) ≤ 3*r+11 := by
    by_cases e : u ≤ r+2
    · apply white_weight _ _ _ _ e
      exact fun _ h => clear _ (by omega)
    have a := pre (j+u-2) (by omega) (by omega)
    have b := pre (j+u-1) (by omega) (by omega)
    rw [clear _ (by omega)] at a b
    simp only [wave,eq_comm (a:=false),decide_eq_false_iff_not] at a b
    have q : (p+u)%5 = 0 := by omega
    unfold weight
    rw [ite_eq_left q]
    omega
  unfold clock
  split <;> omega

/-- For a white right tail, the furthest delay is attained if the last
available site is a black bit in phase two, followed by two matched whites. -/
theorem finite_bound (law : Law x)
    (base : x s j = wave p)
    (drive : ∀ k : Nat, k < N → x (s+k) (j-1) = wave (p+2*k-1))
    (active_site : ∀ k : Nat, k < N → (x (s+k) j || x (s+k+1) j) = true)
    (r : Nat) (clear : ∀ i : Int, j+r < i → x s i = false) :
    N ≤ 3*r+6 := by
  apply Classical.byContradiction
  intro long
  have all := forced law base drive active_site (r+3)
    (fun _ _ small pre => Nat.le_trans (finite_delay _ small clear pre) (by omega))
  have a := all (r+1) (by omega)
  have b := all (r+2) (by omega)
  have c := all (r+3) (by omega)
  rw [clear _ (by omega)] at a b c
  simp only [wave,eq_comm (a:=false),decide_eq_false_iff_not] at a b c
  omega

theorem band_finite (law : Law x) (h : Band x s j N)
    (ordinary : triple x s j = motif (phase (triple x s j)))
    (r : Nat) (clear : ∀ i : Int, j+2+r < i → x s i = false) :
    N ≤ 3*r+6 := by
  by_cases len : 3 ≤ N
  · obtain ⟨b,d,a⟩ := band_drive law h ordinary len
    exact finite_bound law b d a r clear
  omega

private theorem normal (q : Nat) : motif q = motif (phase (motif q)) := by
  have eq : motif q = motif (q%5) := by
    simp only [motif,bit,Prod.mk.injEq,decide_eq_decide]
    omega
  rw [eq]
  generalize hv : q%5 = v
  have : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases this with h|h|h|h|h <;> rw [h] <;> decide

private theorem restart (law : Law x) (h : Band x s j N) (len : 3 ≤ N) :
    Band x (s+1) j (N-1) ∧ triple x (s+1) j = motif (phase (triple x (s+1) j)) := by
  constructor
  · intro k hk
    rw [Nat.add_assoc]
    exact h (1+k) (by omega)
  · rw [cycle law h 1 (by omega) (by omega)]
    exact normal _

theorem band_east_next (law : Law x) (h : Band x s j N) (u : Nat) (len : 3*u+18 ≤ N) :
    x (s+1) (j+2+u) = wave ((phase (triple x (s+1) j) : Int)+2+u) := by
  obtain ⟨b,a⟩ := restart law h (by omega)
  exact band_east law b a u (by omega)

/-- The right edge of the seed bounds the duration of an active band
even when the launch is the exceptional sparse predecessor. -/
theorem seed_east (h : Band Rule30Jen.cell s j N) (inside : j+1 ≤ s) :
    (N : Int) ≤ 3*((s : Int)-(j+2))+10 := by
  by_cases len : 3 ≤ N
  · obtain ⟨b,a⟩ := restart law_seed h len
    let r := ((s:Int)-(j+1)).toNat
    have bound := band_finite law_seed b a r (fun i hi =>
      Rule30Diagonals.cell_eq_false_of_gt _ _ (by unfold r at hi; omega))
    unfold r at bound
    omega
  omega

end Ruliology.CellularAutomata.Rule30EventWords.EastClock
