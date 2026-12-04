import Ruliology.CellularAutomata.Rule30WhitePaddingMixtures

/-! One-sided stripe entry, and what a late gate forces.

Lowry's capture (`Rule30ArbitraryWhitePadding`) needs, around a black-containing block of width `n`, a white run of
`warmup n` ticks before it and of `bound n + 9K` ticks after it. Both sizes are exponential in `n`. The exponential
enters only when column 1 is still white late in the run before the block. If column 1 turns black (the +1 gate)
at least `9n` ticks before the block, Lowry's own early witness is within `2n + 1`.

* `early_gate_stripe`: an early gate in the white gap before a block, together with `20n + 10` white ticks after the
  block's last black tick, enters the alternating stripe. Both gaps are linear.
* `black_run_of_late_gate`: if column 1 is still white `k` ticks into a white run that starts just after a black tick,
  then sites `1 … k` were all black at that tick.
* `padded_word_black_runs`: hence, if the single-seed centre eventually repeats `u` followed by `q ≥ 20n + 10` white
  ticks, then at the last black tick of every block the `q − 9n` sites east of the centre are all black. Lowry
  excludes `q ≥ paddingThreshold n`. Between the linear and the exponential bound, only this configuration remains.
-/
namespace OneSidedEntry
open Ruliology.CellularAutomata Rule30Jen Rule30ArbitraryWhitePadding Rule30WhitePaddingMixtures
open Maintenance Schedule

/-- During a white centre run, column 1 stays black once it is black. -/
theorem gate_persists {t g m : Nat} (white : ∀ s, s < m → cell (t+s) 0 = false)
    (on : cell (t+g) 1 = true) : ∀ v, g ≤ v → v ≤ m → cell (t+v) 1 = true := by
  intro v
  induction v with
  | zero => intro hg _; simpa only [show g=0 by omega] using on
  | succ v ih =>
    intro hg hm
    by_cases eq : g=v+1
    · simpa only [eq] using on
    have prev := ih (by omega) (by omega)
    rw [←Nat.add_assoc, Capture.cell_succ, show (1:Int)-1=0 by rfl, white v (by omega), prev]
    rfl

/-- One-sided entry. If column 1 is black at least `9n` ticks before a block ends its preceding white gap, and the
block's last black tick is followed by `(2n + 1) + 9 · horizon N` white ticks, the stripe of `StripeAt N` holds
after them. -/
theorem early_gate_stripe {t q g n j L N : Nat} (hn : 1 ≤ n) (hj : j < n)
    (white : ∀ s, s < q → cell (t+s) 0 = false)
    (gate : cell (t+g) 1 = true) (early : g+9*n ≤ q)
    (black : cell (t+q+j) 0 = true)
    (after : ∀ s, s < L → cell (t+q+j+1+s) 0 = false)
    (room : (2*n+1)+9*horizon N ≤ L) :
    StripeAt N (t+q+j+1+L) := by
  have col1 : cell (t+(q-9*n)) 1 = true := gate_persists white gate (q-9*n) (by omega) (by omega)
  obtain ⟨p,hp1,hp2,hpw⟩ := EarlyCases.early_white_witness n (q-9*n) t j hn hj
    (fun r hr => white r (by omega)) col1
  rw [show q-9*n+9*n=q by omega] at hpw
  have st := (Capture.tail_and_stripe (t+q+j) (2*n+1) (horizon N) L black
    ⟨p,hp1,hp2,by simpa only [Nat.add_assoc] using hpw⟩ after room).2
  intro p lo hi
  exact st p lo hi

/-- A late gate after a black tick forces a horizontal black run east of the centre at that tick. -/
theorem black_run_of_late_gate {s k : Nat} (black : cell s 0 = true)
    (white : ∀ u, u < k → cell (s+1+u) 0 = false) (late : cell (s+1+k) 1 = false) :
    ∀ m : Nat, m < k → cell s ((m:Int)+1) = true := by
  have row := Physical.original_white_prefix (s+1) k white late
  intro m
  induction m with
  | zero =>
    intro hk
    have e1 := row 1 (by omega) (by omega)
    have e2 := row 2 (by omega) (by omega)
    rw [Capture.cell_succ] at e1 e2
    rw [show (1:Int)-1=0 by rfl, black, show (1:Int)+1=2 by rfl] at e1
    rw [show (2:Int)-1=1 by rfl, show (2:Int)+1=3 by rfl] at e2
    rw [show ((0:Nat):Int)+1=1 by rfl]
    revert e1 e2
    cases cell s 1 <;> cases cell s 2 <;> cases cell s 3 <;> simp [rule]
  | succ m ih =>
    intro hk
    have prev := ih (by omega)
    have e1 := row ((m:Int)+2) (by omega) (by omega)
    have e2 := row ((m:Int)+3) (by omega) (by omega)
    rw [Capture.cell_succ] at e1 e2
    rw [show (m:Int)+2-1=(m:Int)+1 by omega, prev, show (m:Int)+2+1=(m:Int)+3 by omega] at e1
    rw [show (m:Int)+3-1=(m:Int)+2 by omega, show (m:Int)+3+1=(m:Int)+4 by omega] at e2
    rw [show ((m+1:Nat):Int)+1=(m:Int)+2 by omega]
    revert e1 e2
    cases cell s ((m:Int)+2) <;> cases cell s ((m:Int)+3) <;> cases cell s ((m:Int)+4) <;> simp [rule]

/-- With linear padding, every block of an eventual padded word ends with a long horizontal black run east of the
centre: if the centre repeats `u` followed by `q ≥ 20n + 10` whites from `T` on, then at the last black tick `j` of
`u`, in every period, sites `1 … q − 9n` are black. -/
theorem padded_word_black_runs (u : List Bool) (q : Nat) (hu : 1 ≤ u.length)
    (dark : ∃ j, j < u.length ∧ u.getD j false = true)
    (pad : (2*u.length+1)+9*horizon u.length ≤ q)
    (T : Nat) (rep : ∀ m, Drives (T+m*(u.length+q)) u q)
    {j : Nat} (hj : j < u.length) (last : u.getD j false = true)
    (after : ∀ j', j < j' → j' < u.length → u.getD j' false = false) :
    ∀ m i : Nat, i < q-9*u.length → cell (T+m*(u.length+q)+j) ((i:Int)+1) = true := by
  intro m i hi
  let n := u.length
  let P := n+q
  let A := T+m*P
  have cellA (s : Nat) (hs : s < n+q) : cell (A+s) 0 = u.getD s false := rep m s hs
  have next (s : Nat) (hs : s < n+q) : cell (A+P+s) 0 = u.getD s false := by
    have h := rep (m+1) s hs
    rwa [show T+(m+1)*(u.length+q)+s=A+P+s by dsimp [A,P,n]; rw [Nat.add_mul,Nat.one_mul]; omega] at h
  have black : cell (A+j) 0 = true := by rw [cellA j (by omega)]; exact last
  -- whites from the tick after j to the end of the next gap
  let k := (n-1-j)+q-9*n
  have whiteRun (v : Nat) (hv : v < (n-1-j)+q) : cell (A+j+1+v) 0 = false := by
    rw [show A+j+1+v=A+(j+1+v) by omega, cellA (j+1+v) (by omega)]
    by_cases inside : j+1+v < n
    · exact after (j+1+v) (by omega) inside
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  apply Classical.byContradiction
  intro notBlack
  -- the gate is early: column 1 is black at A+j+1+k
  have gateOn : cell (A+j+1+k) 1 = true := by
    apply Classical.byContradiction
    intro off
    have off' : cell (A+j+1+k) 1 = false := by simpa using off
    exact notBlack (by
      have := black_run_of_late_gate black (fun v hv => whiteRun v (by dsimp [k] at hv; omega)) off' i
        (by dsimp [k]; omega)
      simpa only [A,P,n] using this)
  -- the gap before block m+1 starts at A+j+1 and lasts (n-1-j)+q ticks; its gate is at k
  obtain ⟨jl,hjl,lastNext,afterNext⟩ : ∃ jl, jl<n ∧ u.getD jl false = true ∧
      (∀ j', jl < j' → j' < n → u.getD j' false = false) := ⟨j,hj,last,after⟩
  have st := early_gate_stripe (t:=A+j+1) (q:=(n-1-j)+q) (g:=k) (n:=n) (j:=jl)
    (L:=(n-1-jl)+q) (N:=n) hu hjl
    (fun s hs => whiteRun s hs) gateOn (by dsimp [k]; omega)
    (by rw [show A+j+1+((n-1-j)+q)+jl=A+P+jl by dsimp [P]; omega, next jl (by omega)]; exact lastNext)
    (fun s hs => by
      rw [show A+j+1+((n-1-j)+q)+jl+1+s=A+P+(jl+1+s) by dsimp [P]; omega, next (jl+1+s) (by omega)]
      by_cases inside : jl+1+s < n
      · exact afterNext (jl+1+s) (by omega) inside
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    (by dsimp [n] at pad ⊢; omega)
  -- the stripe holds at the start of block m+2, and the word keeps repeating from there
  have start : A+j+1+((n-1-j)+q)+jl+1+((n-1-jl)+q) = T+(m+2)*(u.length+q) := by
    dsimp [A,P,n]; rw [show m+2=m+1+1 by rfl, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  rw [start] at st
  apply not_repeats_from_stripe u.length (T+(m+2)*(u.length+q)) 1 (fun _ => u) (fun _ => q) hu (by decide)
    (fun _ _ => Nat.le_refl _) (fun _ _ => dark)
    (fun _ _ => by show padding u.length ≤ q; rw [padding_eq]; unfold horizon at pad; omega) st
  intro m' i' hi' s hs
  have hi0 : i'=0 := by omega
  subst hi0
  have off : offset (fun _ => u) (fun _ => q) 1 = u.length+q := by simp [offset]
  have off0 : offset (fun _ => u) (fun _ => q) 0 = 0 := rfl
  have hs' : s < u.length+q := by simpa using hs
  rw [off, off0]
  have h := rep (m+2+m') s hs'
  rw [Nat.add_mul] at h
  rw [show T+(m+2)*(u.length+q)+m'*(u.length+q)+0+s = T+((m+2)*(u.length+q)+m'*(u.length+q))+s by omega]
  exact h

end OneSidedEntry
