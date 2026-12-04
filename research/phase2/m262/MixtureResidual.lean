import OneSidedEntry

/-! M262, second block. A necessary condition on every segment of an eventual
finite mixture with linear white padding, including the cyclic join. -/

namespace MixtureResidual
open Ruliology.CellularAutomata Rule30Jen Rule30WhitePaddingMixtures
open Rule30StripCertificates Maintenance Schedule

/-- No segment boundary can carry a stripe: carry it to the end of this
cycle, where the same schedule starts over. Includes the endpoint i = r. -/
theorem no_boundary_stripe {N T r : Nat} {u : Nat → List Bool} {q : Nat → Nat}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (width : ∀ i, i < r → (u i).length ≤ N)
    (dark : ∀ i, i < r → ∃ j, j < (u i).length ∧ (u i).getD j false = true)
    (pad : ∀ i, i < r → padding N ≤ q i) (rep : RepeatsSegments T r u q)
    (m i : Nat) (hi : i ≤ r) : ¬ StripeAt N (T+m*offset u q r+offset u q i) := by
  suffices ∀ d i, i+d = r → ¬ StripeAt N (T+m*offset u q r+offset u q i) from
    this (r-i) i (by omega)
  intro d
  induction d with
  | zero =>
    intro i eq stripe
    have endTime : T+m*offset u q r+offset u q i = T+(m+1)*offset u q r := by
      rw [Nat.succ_mul, Nat.add_assoc, show i = r by omega]
    rw [endTime] at stripe
    exact not_repeats_from_stripe N _ r u q hN hr width dark pad stripe (repeats_shift T r (m+1) u q rep)
  | succ d ih =>
    intro i eq stripe
    have h : i < r := by omega
    have carry := (maintain N _ (u i) (q i) hN (width i h) (dark i h) (pad i h) stripe (rep m i h)).2
    apply ih (i+1) (by omega)
    simpa only [offset, Nat.add_assoc] using carry

/-- Everything after the last black tick, including trailing whites written
inside the block, is white up to the next segment. -/
private theorem last_tail {s j q : Nat} {u : List Bool} (driver : Drives s u q)
    (hj : j < u.length) (black : u.getD j false = true)
    (last : ∀ a, j < a → a < u.length → u.getD a false = false) :
    cell (s+j) 0 = true ∧ ∀ a, a < u.length+q-j-1 → cell (s+j+1+a) 0 = false := by
  refine ⟨(driver j (by omega)).trans black, ?_⟩
  intro a ha
  rw [show s+j+1+a = s+(j+1+a) by omega, driver _ (by omega)]
  by_cases inside : j+1+a < u.length
  · exact last _ (by omega) inside
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- With a stripe excluded after the next block v, the gate at site 1
stays white through age L − 9|v| of the current white run of length L. -/
theorem adjacent_late_gate {N s j q p : Nat} {u v : List Bool}
    (current : Drives s u q) (next : Drives (s+u.length+q) v p)
    (hj : j < u.length) (black : u.getD j false = true)
    (last : ∀ a, j < a → a < u.length → u.getD a false = false)
    (dark : ∃ b, b < v.length ∧ v.getD b false = true)
    (roomBefore : 9*v.length ≤ u.length+q-j-1)
    (roomAfter : 2*v.length+1+9*horizon N ≤ p)
    (noStripe : ¬ StripeAt N (s+u.length+q+v.length+p)) :
    ∀ g, g ≤ u.length+q-j-1-9*v.length → cell (s+j+1+g) 1 = false := by
  let L := u.length+q-j-1
  have boundary : s+j+1+L = s+u.length+q := by dsimp [L]; omega
  obtain ⟨b,hb,blackB,lastB⟩ := exists_last v v.length (Nat.le_refl _) dark
  obtain ⟨hit,whiteAfter⟩ := last_tail next hb blackB lastB
  have whites := (last_tail current hj black last).2
  intro g hg
  cases on : cell (s+j+1+g) 1 with
  | false => rfl
  | true =>
    apply False.elim
    apply noStripe
    rw [← boundary] at hit whiteAfter
    have stripe := OneSidedEntry.early_gate_stripe (t:=s+j+1) (q:=L) (g:=g)
      (n:=v.length) (j:=b) (L:=v.length+p-b-1) (N:=N)
      (by omega) hb whites on (by dsimp [L]; omega) hit whiteAfter (by omega)
    rwa [boundary, show s+u.length+q+b+1+(v.length+p-b-1) = s+u.length+q+v.length+p by omega] at stripe

/-- At the cyclic successor, recover its index, start time, and a stripe-free endpoint. -/
private theorem next_segment {N T r : Nat} {u : Nat → List Bool} {q : Nat → Nat}
    (hr : 1 ≤ r) (rep : RepeatsSegments T r u q)
    (free : ∀ m i, i ≤ r → ¬ StripeAt N (T+m*offset u q r+offset u q i))
    (m i : Nat) (hi : i < r) :
    let b := (i+1)%r
    let s := T+m*offset u q r+offset u q i+(u i).length+q i
    Drives s (u b) (q b) ∧ ¬ StripeAt N (s+(u b).length+q b) := by
  dsimp only
  by_cases interior : i+1 < r
  · rw [Nat.mod_eq_of_lt interior]
    exact ⟨by simpa only [offset, Nat.add_assoc] using rep m (i+1) interior,
      by simpa only [offset, Nat.add_assoc] using free m ((i+1)+1) (by omega)⟩
  · have wrap : i+1 = r := by omega
    rw [wrap, Nat.mod_self]
    have endpoint : T+m*offset u q r+offset u q i+(u i).length+q i = T+(m+1)*offset u q r := by
      rw [Nat.succ_mul]
      have h : offset u q r = offset u q i+(u i).length+q i := by
        conv => lhs; rw [← wrap, offset]
      omega
    rw [endpoint]
    exact ⟨by simpa only [offset, Nat.add_zero] using rep (m+1) 0 (by omega),
      by simpa only [offset, Nat.zero_add, Nat.add_assoc] using free (m+1) 1 hr⟩

/-- For every block in every cycle, the gate stays white through age k and
sites 1 through k are black at its last black tick. Here k counts all whites
up to the next block, less nine times that next block's actual width. -/
theorem eventuallyWord_mixture_residual {N r : Nat} (u : Nat → List Bool) (q : Nat → Nat)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (width : ∀ i, i < r → (u i).length ≤ N)
    (dark : ∀ i, i < r → ∃ j, j < (u i).length ∧ (u i).getD j false = true)
    (pad : ∀ i, i < r → 20*N+10 ≤ q i) (event : EventuallyWord (word u q r)) :
    ∃ T, RepeatsSegments T r u q ∧ ∀ m i, i < r → ∀ j, j < (u i).length →
      (u i).getD j false = true → (∀ a, j < a → a < (u i).length → (u i).getD a false = false) →
      let t := T+m*offset u q r+offset u q i+j
      let k := (u i).length+q i-j-1-9*(u ((i+1)%r)).length
      (∀ g, g ≤ k → cell (t+1+g) 1 = false) ∧ (∀ a : Nat, a < k → cell t ((a:Int)+1) = true) := by
  obtain ⟨T,rep⟩ := eventuallyWord_repeats r u q event
  refine ⟨T,rep,?_⟩
  intro m i hi j hj black last
  let b := (i+1)%r
  have hb : b < r := Nat.mod_lt _ (by omega)
  have wb := width b hb
  have pi := pad i hi
  have pb := pad b hb
  have maintainPad (a : Nat) (ha : a < r) : padding N ≤ q a := by
    rw [padding_eq]; have := pad a ha; omega
  have free := no_boundary_stripe hN hr width dark maintainPad rep
  obtain ⟨driveB,endFree⟩ := next_segment hr rep free m i hi
  have current := rep m i hi
  have late := adjacent_late_gate current driveB hj black last (dark b hb)
    (by change 9*(u b).length ≤ _; omega)
    (by change 2*(u b).length+1+9*horizon N ≤ q b; unfold horizon; omega) endFree
  refine ⟨late,?_⟩
  obtain ⟨hit,white⟩ := last_tail current hj black last
  exact OneSidedEntry.black_run_of_late_gate hit (fun a ha => white a (by omega)) (late _ (Nat.le_refl _))

/-- At Lowry's maintenance threshold alone, a white site near enough to the
last black centre tick would capture a stripe at this very segment's endpoint.
This argument needs no extra room in the successor's gap. -/
theorem maintenance_black_runs {N r : Nat} (u : Nat → List Bool) (q : Nat → Nat)
    (hN : 1 ≤ N) (hr : 1 ≤ r) (width : ∀ i, i < r → (u i).length ≤ N)
    (dark : ∀ i, i < r → ∃ j, j < (u i).length ∧ (u i).getD j false = true)
    (pad : ∀ i, i < r → padding N ≤ q i) (event : EventuallyWord (word u q r)) :
    ∃ T, RepeatsSegments T r u q ∧ ∀ m i, i < r → ∀ j, j < (u i).length →
      (u i).getD j false = true → (∀ a, j < a → a < (u i).length → (u i).getD a false = false) →
      ∀ p : Nat, 1 ≤ p → p+9*horizon N ≤ (u i).length+q i-j-1 →
        cell (T+m*offset u q r+offset u q i+j) (p:Int) = true := by
  obtain ⟨T,rep⟩ := eventuallyWord_repeats r u q event
  refine ⟨T,rep,?_⟩
  intro m i hi j hj black last p hp fit
  let s := T+m*offset u q r+offset u q i
  obtain ⟨hit,white⟩ := last_tail (rep m i hi) hj black last
  cases bit : cell (s+j) (p:Int) with
  | true => rfl
  | false =>
    have stripe := (Rule30ArbitraryWhitePadding.Capture.tail_and_stripe (s+j) p (horizon N) _
      hit ⟨p,hp,Nat.le_refl _,bit⟩ white fit).2
    have endpoint : s+j+1+((u i).length+q i-j-1) = T+m*offset u q r+offset u q (i+1) := by
      dsimp [s,offset]; omega
    rw [endpoint] at stripe
    exact False.elim (no_boundary_stripe hN hr width dark pad rep m (i+1) (by omega) stripe)

/-- Three consecutive black outputs force their predecessor to repeat after
three sites, with exactly one black cell in the first triple. Sliding this
test along the black interval fixes a single phase of 001 on its interior. -/
private theorem black_triple_predecessor (t : Nat) (p : Int)
    (h₀ : cell (t+1) p = true) (h₁ : cell (t+1) (p+1) = true)
    (h₂ : cell (t+1) (p+2) = true) :
    cell t (p-1) = cell t (p+2) ∧
    ([cell t (p-1), cell t p, cell t (p+1)] : List Bool) ∈
      [[true,false,false], [false,true,false], [false,false,true]] := by
  simp only [Rule30ArbitraryWhitePadding.Capture.cell_succ,
    show p+1-1=p by omega, show p+1+1=p+2 by omega,
    show p+2-1=p+1 by omega, show p+2+1=p+3 by omega] at h₀ h₁ h₂
  revert h₀ h₁ h₂
  cases cell t (p-1) <;> cases cell t p <;> cases cell t (p+1) <;>
    cases cell t (p+2) <;> cases cell t (p+3) <;> decide

/-- A black output interval [0,k] fixes one cyclic phase of 001 on exactly
the guaranteed predecessor interval [-1,k]. The index x measures distance
from site -1. -/
theorem black_interval_predecessor {t k : Nat} (hk : 2 ≤ k)
    (solid : ∀ a : Nat, a ≤ k → cell (t+1) (a:Int) = true) :
    ([cell t (-1), cell t 0, cell t 1] : List Bool) ∈
      [[true,false,false], [false,true,false], [false,false,true]] ∧
    ∀ x : Nat, x ≤ k+1 → cell t ((x:Int)-1) = cell t (((x%3:Nat):Int)-1) := by
  have three (p : Nat) (hp : p+2 ≤ k) :=
    black_triple_predecessor t (p:Int) (solid p (by omega))
      (by simpa using solid (p+1) (by omega)) (by simpa using solid (p+2) hp)
  refine ⟨(three 0 (by omega)).2,?_⟩
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    by_cases small : x < 3
    · rw [Nat.mod_eq_of_lt small]
    · have back := (three (x-3) (by omega)).1
      rw [show ((x-3:Nat):Int)+2 = (x:Int)-1 by omega] at back
      rw [← back, ih (x-3) (by omega) (by omega), show (x-3)%3 = x%3 by omega]

/-- At tick 8 the centre and its two eastern neighbours are black.
At tick 7 the predecessor on [-1,3] is 10011: site 3 already breaks
the phase forced through site 2. -/
theorem predecessor_endpoint_control :
    [cell 8 0, cell 8 1, cell 8 2] = [true,true,true] ∧
    [cell 7 (-1), cell 7 0, cell 7 1, cell 7 2, cell 7 3] =
      [true,false,false,true,true] := by decide

end MixtureResidual
