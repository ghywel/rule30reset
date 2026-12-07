import Ruliology.CellularAutomata.Rule30CenterRuns
import Ruliology.CellularAutomata.Rule30FrontLaw

/-! An observed black run synchronizes the fixed strip between site -16 and
the ordinary singleton centre. -/
namespace PrizeSignal
open Ruliology.CellularAutomata
open Rule30Jen (cell)
open Rule30Realization (evol)
open Rule30Diagonals (D D_zero D_one D_step)
private def packed : Nat → Nat
  | 0 => 1
  | t+1 => let v := packed t; (v <<< 2) ^^^ ((v <<< 1) ||| v)

private theorem packed_spec (t : Nat) : ∀ j, (packed t).testBit j = D j t := by
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => decide
    | succ j =>
      have hb : (1 : Nat).testBit (j+1) = false := by
        cases eq : (1 : Nat).testBit (j+1) with
        | false => rfl
        | true => have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp eq; omega
      simp [packed,D,Rule30Jen.cell,hb, show (j : Int)+1 ≠ 0 by omega]
  | succ t ih =>
    intro j
    rcases j with _ | j
    · have base := ih 0
      simpa [packed,D_zero] using base
    rcases j with _ | j
    · simp [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,ih,D_zero,D_one]
    · rw [D_step]
      simp [packed,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,ih]


private def step (v : Nat) := (v <<< 2) ^^^ ((v <<< 1) ||| v)

private def run : Nat → Nat → Nat
  | 0, v => v
  | n+1, v => step (run n v)

private theorem run_add (v a : Nat) : ∀ b, run b (run a v) = run (a+b) v
  | 0 => rfl
  | b+1 => congrArg step (run_add v a b)

private def fast : Nat → Nat → Nat → Nat
  | 0,_,v => v
  | f+1,n,v => let w := fast f (n/2) (fast f (n/2) v); if n%2=1 then step w else w

private theorem fast_eq : ∀ f n v, n < 2^f → fast f n v = run n v
  | 0,n,v,h => by
    have hn : n=0 := by simp at h; omega
    subst n; rfl
  | f+1,n,v,h => by
    have half : n/2 < 2^f := by rw [Nat.pow_succ] at h; omega
    simp only [fast,fast_eq f (n/2) v half,fast_eq f (n/2) _ half,run_add]
    split
    · change run (n/2+n/2+1) v = _
      rw [show n/2+n/2+1=n by omega]
    · rw [show n/2+n/2=n by omega]

private theorem run_packed (t : Nat) : run t 1 = packed t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, packed,ih,step]

private def scan : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | n+1,t,v => v.testBit t && scan n (t+1) (step v)

private theorem scan_ok (n t : Nat) (ok : scan n t (packed t) = true) :
    ∀ u, u<n → cell (t+u) 0 = true := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at ok
    intro u hu
    cases u with
    | zero =>
      have b := (packed_spec t t).symm.trans ok.1
      simpa [D] using b
    | succ u =>
      have b := ih (t+1) ok.2 u (by omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 u] using b

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem actual_run_certificate : scan 16 22711 (fast 15 22711 1) = true := by decide +kernel

theorem actual_run : ∀ u, u<16 → cell (22711+u) 0 = true := by
  have cert := actual_run_certificate
  rw [fast_eq 15 22711 1 (by decide),run_packed] at cert
  exact scan_ok _ _ cert

/-- A candidate need only match the endpoint observations through the
current horizon. The first d observed black cells pin the strip at tick 0,
and thereafter its endpoints suffice for forward evolution. -/
theorem strip_after_run (a d : Nat) (runBlack : ∀ u, u<d → cell (a+u) 0 = true)
    (H : Nat) (ready : d ≤ H+1) (y : Int → Bool)
    (west : ∀ n, n ≤ H → evol y n (-(d:Int)) = cell (a+n) (-(d:Int)))
    (east : ∀ n, n ≤ H → evol y n 0 = cell (a+n) 0) :
    ∀ n, n ≤ H → ∀ i, -(d:Int) ≤ i → i ≤ 0 → evol y n i = cell (a+n) i := by
  intro n
  induction n with
  | zero =>
    intro _ i lo hi
    by_cases atWest : i = -(d:Int)
    · subst i; exact west 0 (by omega)
    · let k := (-i).toNat
      have p : -(k:Int)=i := by dsimp [k]; omega
      have yr := Rule30CenterRuns.black_triangle_evol y 0 0 d
        (fun j hj => by simpa using (east j (by omega)).trans (runBlack j hj)) k 0 (by omega) (by dsimp [k]; omega)
      have xr := Rule30CenterRuns.black_triangle a d runBlack k a (by omega) (by dsimp [k]; omega)
      simpa [p] using yr.trans xr.symm
  | succ n ih =>
    intro hn i lo hi
    by_cases l : i = -(d:Int)
    · subst i; exact west _ hn
    by_cases r : i = 0
    · subst i; exact east _ hn
    rw [show a+(n+1) = (a+n)+1 by omega,evol,cell,ih (by omega) (i-1) (by omega) (by omega),
      ih (by omega) i lo hi,ih (by omega) (i+1) (by omega) (by omega)]

/-- Given only endpoint data through H, a black current centre fixes the
next centre in every compatible history, regardless of its exterior. -/
theorem next_after_run (a d : Nat) (gap : 1 ≤ d) (runBlack : ∀ u, u<d → cell (a+u) 0 = true)
    (H : Nat) (ready : d ≤ H+1) (black : cell (a+H) 0 = true)
    (y : Int → Bool) (west : ∀ n, n ≤ H → evol y n (-(d:Int)) = cell (a+n) (-(d:Int)))
    (east : ∀ n, n ≤ H → evol y n 0 = cell (a+n) 0) :
    evol y (H+1) 0 = cell (a+H+1) 0 := by
  have left := strip_after_run a d runBlack H ready y west east H (by omega) (-1) (by omega) (by decide)
  simp only [evol,cell,Rule30Jen.rule,show (0:Int)-1 = -1 by decide,east H (by omega),black,
    Bool.true_or,left]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem longer_run_certificate : scan 21 37260 (fast 16 37260 1) = true := by decide +kernel

theorem actual_run_21 : ∀ u, u<21 → cell (37260+u) 0 = true := by
  have cert := longer_run_certificate
  rw [fast_eq 16 37260 1 (by decide),run_packed] at cert
  exact scan_ok _ _ cert

theorem strip (H : Nat) (ready : 15 ≤ H)
    (y : Int → Bool)
    (west : ∀ n, n ≤ H → evol y n (-16) = cell (22711+n) (-16))
    (east : ∀ n, n ≤ H → evol y n 0 = cell (22711+n) 0) :
    ∀ n, n ≤ H → ∀ i, -16 ≤ i → i ≤ 0 → evol y n i = cell (22711+n) i :=
  strip_after_run 22711 16 actual_run H (by omega) y west east

theorem next_at_black (H : Nat) (ready : 15 ≤ H)
    (black : cell (22711+H) 0 = true) (y : Int → Bool)
    (west : ∀ n, n ≤ H → evol y n (-16) = cell (22711+n) (-16))
    (east : ∀ n, n ≤ H → evol y n 0 = cell (22711+n) 0) :
    evol y (H+1) 0 = cell (22711+H+1) 0 :=
  next_after_run 22711 16 (by decide) actual_run H (by omega) black y west east

theorem next_at_black_21 (H : Nat) (ready : 20 ≤ H)
    (black : cell (37260+H) 0 = true) (y : Int → Bool)
    (west : ∀ n, n ≤ H → evol y n (-21) = cell (37260+n) (-21))
    (east : ∀ n, n ≤ H → evol y n 0 = cell (37260+n) 0) :
    evol y (H+1) 0 = cell (37260+H+1) 0 :=
  next_after_run 37260 21 (by decide) actual_run_21 H (by omega) black y west east

/-- The prediction times are unbounded. -/
theorem black_after (a warm N : Nat) : ∃ H, warm ≤ H ∧ N ≤ H ∧ cell (a+H) 0 = true := by
  apply Classical.byContradiction
  intro absent
  apply Rule30Prize.no_column_eventually_constant 0
  refine ⟨a+max warm N,false,?_⟩
  intro t ht
  cases eq : cell t 0 with
  | false => rfl
  | true =>
    exact (absent ⟨t-a,by omega,by omega,by rwa [show a+(t-a)=t by omega]⟩).elim

theorem arbitrarily_late_black (N : Nat) : ∃ H, 15 ≤ H ∧ N ≤ H ∧ cell (22711+H) 0 = true :=
  black_after 22711 15 N

/-- With the western observations removed, either next bit is compatible
with exactly the same entire observed centre prefix, even if the initial
positive half of the candidate is required to equal the actual one. -/
theorem centre_alone_ambiguous (a H : Nat) (b : Bool) :
    ∃ y : Int → Bool, (∀ i, 1 ≤ i → y i = cell a i) ∧
      (∀ n, n ≤ H → evol y n 0 = cell (a+n) 0) ∧ evol y (H+1) 0 = b := by
  let target (n : Nat) := if n ≤ H then cell (a+n) 0 else b
  obtain ⟨fixed,observed⟩ := Rule30Realization.realize (cell a) target
  exact ⟨_,fixed,fun n hn => by simpa [target,hn] using observed n,
    by simpa [target,show ¬ H+1 ≤ H by omega] using observed (H+1)⟩

end PrizeSignal
