import Ruliology.CellularAutomata.Rule30FirstCheckDegree

/-!
The first check after a fixed history. Each new variable is a free odd-time
reading, with the even readings kept black. A true ray entry means white.
-/
namespace TailClock
open Ruliology.CellularAutomata Rule30ZeroBoundary Rule30FirstChecks Rule30FirstCheckDegree

def ray (p : List Bool) (s : Nat) : Bool :=
  if s ≤ 2*p.length+1 then !(recon (alt (word p)) (2*p.length+1-s) s) else false

/-- Parity over all extensions of length r. At s=0 this counts passes. -/
def agg (p : List Bool) (r s : Nat) := xs r (fun v => ray (p ++ v) s)

theorem passes (p : List Bool) (r : Nat) :
    agg p r 0 = xs r (fun v => !(check (p.length+r) (p ++ v))) := by
  apply xs_congr
  intro v hv
  simp only [ray, Nat.zero_le, ite_true, Nat.sub_zero, List.length_append, hv, check, Theta, lam]

private theorem two (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

private theorem last (p : List Bool) (s k : Nat)
    (eq : s+k=2*p.length+2) :
    xor (ray (p ++ [false]) s) (ray (p ++ [true]) s) =
      zs (alt (word (p ++ [false]))) (k+1) s := by
  simp only [ray, List.length_append, List.length_cons, List.length_nil]
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show 2*(p.length+(0+1))+1-s=k+1 by omega, two]
  exact diag _ _ (2*p.length+2) (by omega) (snoc_hab p) (snoc_flip p) k s (by omega)

private theorem endpoint (p : List Bool) (s : Nat) (h : 2*p.length+1 < s) :
    xor (ray (p ++ [false]) s) (ray (p ++ [true]) s) = false := by
  by_cases hs : s ≤ 2*p.length+2
  · rw [last p s 0 (by omega)]; rfl
  · simp only [ray, List.length_append, List.length_cons, List.length_nil]
    rw [show 2*(p.length+(0+1))+1-s=0 by omega]
    simp [recon]

private theorem local_step (p : List Bool) (s : Nat) :
    xor (xor (ray (p ++ [false]) s) (ray (p ++ [true]) s))
        (xor (ray (p ++ [false]) (s+1)) (ray (p ++ [true]) (s+1))) = ray p s := by
  by_cases h : s ≤ 2*p.length+1
  · let k := 2*p.length+1-s
    have hk : k+s = 2*p.length+1 := by unfold k; omega
    have hr : recon (alt (word (p ++ [false]))) k s = recon (alt (word p)) k s :=
      recon_local k s (fun j hj => alt_snoc_low p false _ (by omega))
    rw [last p s (k+1) (by omega), last p (s+1) k (by omega), zs_two, hr]
    rw [ray, ite_eq_left h]
    change xor (xor _ (!(recon _ k s))) _ = !(recon _ k s)
    cases zs (alt (word (p ++ [false]))) (k+1) (s+1) <;>
      cases recon (alt (word p)) k s <;> rfl
  · rw [endpoint p s (by omega), endpoint p (s+1) (by omega), ray, ite_eq_right h]; rfl

/-- Removing the last free variable differentiates in the ray coordinate. -/
theorem step (p : List Bool) (r s : Nat) :
    xor (agg p (r+1) s) (agg p (r+1) (s+1)) = agg p r s := by
  unfold agg
  rw [xs_snoc, xs_snoc, ← xs_xor]
  apply xs_congr
  intro v _
  simpa only [List.append_assoc] using local_step (p ++ v) s

theorem outside (p : List Bool) (r : Nat) : ∀ s, 2*p.length+1 < s → agg p r s = false := by
  induction r with
  | zero =>
    intro s h
    simp [agg, xs, ray, Nat.not_le.mpr h]
  | succ r ih =>
    have go (b : Nat) : ∀ s, 2*p.length+1 < s → 2*(p.length+r+1)+1 < s+b →
        agg p (r+1) s = false := by
      induction b with
      | zero =>
        intro s _ hs
        unfold agg
        rw [← xs_const r false]
        apply xs_congr
        intro v hv
        rw [ray, ite_eq_right (by rw [List.length_append,hv]; omega)]
      | succ b prev =>
        intro s hs hb
        have eq := step p r s
        rwa [prev (s+1) (by omega) (by omega), ih s hs, Bool.xor_false] at eq
    exact fun s h => go (2*(p.length+r+1)+2) s h (by omega)

private theorem four (a b c : Bool) :
    xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem jump (p : List Bool) (k r s : Nat) :
    xor (agg p (r+2^k) s) (agg p (r+2^k) (s+2^k)) = agg p r s := by
  induction k generalizing r s with
  | zero => exact step p r s
  | succ k ih =>
    have h := ih r s
    rw [← ih (r+2^k) s, ← ih (r+2^k) (s+2^k), four] at h
    simpa only [Nat.pow_succ, Nat.mul_two, Nat.add_assoc] using h

theorem periodic (p : List Bool) (k : Nat) (hk : 2*p.length+1 < 2^k) (r s : Nat) :
    agg p (r+2^k) s = agg p r s := by
  have h := jump p k r s
  rwa [outside p _ (s+2^k) (by omega), Bool.xor_false] at h

theorem recover (p : List Bool) (k : Nat) (hk : 2*p.length+1 < 2^k) :
    agg p (2^k) 0 = !(check p.length p) := by
  simpa [agg, xs, ray, check, Theta, lam] using periodic p k hk 0 0

theorem fullRay (p : List Bool) (k : Nat) (hk : 2*p.length+1 < 2^k) (s : Nat) :
    agg p (2^k) s = ray p s := by
  simpa [agg, xs] using periodic p k hk 0 s

/-- One extension length earlier the same aggregate reads an OR of two
physical cells. A zero demands both cells be white. -/
theorem whitePair (p : List Bool) (hp : 0 < p.length) (k : Nat)
    (hk : 2*p.length+1 < 2^k) :
    agg p (2^k-1) 0 =
    (Theta (word p) (2*p.length) || Theta (word p) (2*p.length-1)) := by
  have h := step p (2^k-1) 0
  rw [show 2^k-1+1=2^k by omega, fullRay _ _ hk, fullRay _ _ hk] at h
  rw [← h, ray, ray, ite_eq_left (by omega), ite_eq_left (by omega), two]
  let d := 2*p.length-1
  have hd : d+1=2*p.length := by unfold d; omega
  rw [show 2*p.length+1-0=d+2 by omega, show 2*p.length+1-(0+1)=d+1 by omega, recon_two]
  unfold Theta lam
  rw [hd]
  change xor (xor _ (_ || recon _ d 0)) _ = (_ || recon _ d 0)
  cases recon (alt (word p)) (2*p.length) 1 <;>
    cases (recon (alt (word p)) (2*p.length) 0 || recon (alt (word p)) d 0) <;> rfl

/-- A passing node has exactly one all-white next pair. A failing node
has none. The two bits choosing the extension here are odd wall readings. -/
theorem branches (p : List Bool) (k : Nat) (hk : 2*p.length+3 < 2^k) :
    xor (agg (p ++ [false]) (2^k-1) 0) (agg (p ++ [true]) (2^k-1) 0) =
      agg p (2^k) 0 := by
  have pair (b : Bool) :
      agg (p ++ [b]) (2^k-1) 0 =
        (Theta (word (p ++ [b])) (2*p.length+2) || check p.length p) := by
    rw [whitePair _ (by simp) _ (by simp; omega)]
    rw [show 2*(p ++ [b]).length=2*p.length+2 by simp; omega]
    rw [show 2*p.length+2-1=2*p.length+1 by omega]
    rw [tri_odd _ (word p) p.length (fun i h => word_lt p [b] h)]
    rfl
  have change := tri_even (word (p ++ [false])) (word (p ++ [true])) p.length
    (fun i h => by rw [word_lt p [false] h, word_lt p [true] h])
  rw [show word (p ++ [false]) p.length = false by
        exact word_ge p [false] 0,
      show word (p ++ [true]) p.length = true by exact word_ge p [true] 0] at change
  rw [pair, pair, recover _ _ (by omega)]
  cases check p.length p <;> simp [change]

private theorem tailRay (x : Bool) (p : List Bool) (s : Nat) :
    ray (x::p) (s+2) = ray p s := by
  have shift : (fun t => alt (word (x::p)) (t+2)) = alt (word p) := by
    have h := word_tail (x::p)
    rw [List.tail_cons] at h
    funext t
    unfold alt
    rw [h, show (t+2)%2=t%2 by omega, show (t+2)/2=t/2+1 by omega]
  rw [ray, ray, List.length_cons, show 2*(p.length+1)+1-(s+2)=2*p.length+1-s by omega,
      recon_shift, shift]
  split <;> split <;> first | rfl | omega

/-- Each deletion of the oldest choice is a difference at lag two. -/
theorem dropHead (x : Bool) (p : List Bool) (r : Nat) :
    xor (agg (x::p) (r+2) 0) (agg p (r+2) 0) = agg (x::p) r 0 := by
  have h : agg (x::p) (r+2) 2 = agg p (r+2) 0 := by
    apply xs_congr
    intro v _
    exact tailRay x (p ++ v) 0
  rw [← h]
  exact jump (x::p) 1 r 0

private theorem lastBit (p : List Bool) (r : Nat) : agg p r (2*p.length+1) = true := by
  induction r with
  | zero => simp [agg, xs, ray, recon]
  | succ r ih =>
    have h := step p r (2*p.length+1)
    rwa [outside p _ (2*p.length+1+1) (by omega), Bool.xor_false, ih] at h

private theorem shiftOne (p : List Bool) (r s : Nat) :
    agg p (r+1) (s+1) = xor (agg p (r+1) s) (agg p r s) := by
  rw [← step p r s]
  cases agg p (r+1) s <;> cases agg p (r+1) (s+1) <;> rfl

/-- No smaller dyadic period even when looking at the first bit alone. -/
theorem exactDyadic (p : List Bool) (k : Nat) :
    (∀ r : Nat, agg p (r+2^k) 0 = agg p r 0) ↔ 2*p.length+1 < 2^k := by
  refine ⟨fun h => ?_, fun hk r => periodic p k hk r 0⟩
  have all (s r : Nat) (hr : s ≤ r) : agg p (r+2^k) s = agg p r s := by
    induction s generalizing r with
    | zero => exact h r
    | succ s ih =>
      cases r with
      | zero => omega
      | succ r =>
        rw [show r+1+2^k = r+2^k+1 by omega, shiftOne, shiftOne p r s,
            show r+2^k+1 = r+1+2^k by omega, ih (r+1) (by omega), ih r (by omega)]
  apply Classical.byContradiction
  intro hle
  let s := 2*p.length+1-2^k
  have bad := jump p k s s
  rw [all s s (by omega), show s+2^k=2*p.length+1 by unfold s; omega, lastBit] at bad
  revert bad
  cases agg p s s <;> decide

def leftExample := [false,false,false]
def rightExample := [true,false,false]

/-- Their complete extension parities agree, for every length. -/
theorem twins (r : Nat) : agg leftExample r 0 = agg rightExample r 0 := by
  have base : ∀ s : Fin 8, ray leftExample s = ray rightExample s := by decide +kernel
  have same (s : Nat) : agg leftExample r s = agg rightExample r s := by
    induction r generalizing s with
    | zero =>
      by_cases hs : s < 8
      · exact base ⟨s,hs⟩
      · rw [outside leftExample _ _ (by change 7 < s; omega),
          outside rightExample _ _ (by change 7 < s; omega)]
    | succ r ih =>
      have go (b : Nat) : ∀ s, 8 ≤ s+b →
          agg leftExample (r+1) s = agg rightExample (r+1) s := by
        induction b with
        | zero =>
          intro s hs
          rw [outside leftExample _ _ (by change 7 < s; omega),
            outside rightExample _ _ (by change 7 < s; omega)]
        | succ b prev =>
          intro s hs
          have eq := step leftExample r s
          rw [prev (s+1) (by omega), ih, ← step rightExample r s] at eq
          revert eq
          cases agg leftExample (r+1) s <;> cases agg rightExample (r+1) s <;>
            cases agg rightExample (r+1) (s+1) <;> decide
      exact go 8 s (by omega)
  exact same 0

def watched (x t : Nat) := (IntegerForm.iter IntegerForm.F t x).testBit 0

/-- Physical rows 43 and 29 with the nearest cell in bit zero. -/
theorem separated :
    (∀ i : Fin 3, watched 43 (2*i.val+1) = word leftExample i.val ∧
      watched 29 (2*i.val+1) = word rightExample i.val) ∧
    (∀ i : Fin 4, watched 43 (2*i.val) = true ∧ watched 29 (2*i.val) = true) ∧
    watched 43 8 = true ∧ watched 29 8 = false ∧ watched 43 10 = false := by
  decide +kernel

end TailClock
