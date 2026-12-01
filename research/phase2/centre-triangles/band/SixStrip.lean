import Ruliology.CellularAutomata.Rule30StripCertificates

/-! Two free-boundary six-column loops with equal duration and distinguishable
bits in every column. Their concatenation can copy any prescribed control word. -/
namespace Rule30SixTriangleControl
open Ruliology.CellularAutomata Rule30StripCertificates

def frame (b : Bool) (n : Nat) : Nat :=
  if b then [10,58,11,57,14,51,28,38,58].getD (n%9) 0
  else if n%2=0 then 10 else 26

def feed (f : Nat → Bool) (t : Nat) := frame (f (t/18)) (t%18)

def legal (r s : Nat) : Prop := ∃ a b : Bool, stripStep 6 a b r=s
instance (r s:Nat) : Decidable (legal r s) := by unfold legal;infer_instance
private theorem checked : ∀ (b : Bool) (t : Fin 18),
    frame b t < 64 ∧ (∀ j : Fin 4, ((frame b t >>> j.val)%8) ≠ 0) ∧
    legal (frame b t) (frame b ((t.val+1)%18)) := by decide +kernel

/-- All six individual columns distinguish these two eighteen-tick loops. -/
theorem distinguish : ∀ j : Fin 6, ∃ h : Fin 18,
    (frame true h).testBit j ≠ (frame false h).testBit j := by decide +kernel

/-- On an unrestricted infinite free-boundary strip the chosen rows always
evolve legally, and contain no horizontal triple of white cells. -/
theorem six_strip (f : Nat → Bool) (t:Nat) :
    feed f t <64 ∧ (∀ j : Fin 4, (feed f t >>> j.val)%8 ≠ 0) ∧
    legal (feed f t) (feed f (t+1)) := by
  let r : Fin 18 := ⟨t%18,Nat.mod_lt _ (by decide)⟩
  have cert := checked (f (t/18)) r
  refine ⟨cert.1,cert.2.1,?_⟩
  unfold feed
  have step := cert.2.2
  change legal (frame (f (t/18)) (t%18)) (frame (f (t/18)) ((t%18+1)%18)) at step
  rw [Nat.mod_add_mod] at step
  by_cases h : (t+1)/18=t/18
  · simpa only [h] using step
  · have zero : (t+1)%18=0 := by omega
    rw [zero] at step ⊢
    have eq (b:Bool) : frame b 0=10 := by cases b <;> decide
    simpa only [eq] using step

/-- If the input word is not eventually periodic, neither is *any* of
the six columns. Each column has an offset that reads the input bit or its negation. -/
theorem six_aperiodic (f : Nat → Bool) (aper : ¬Rule30Jen.EventuallyPeriodic f) (j : Fin 6) :
    ¬Rule30Jen.EventuallyPeriodic (fun t => (feed f t).testBit j.val) := by
  intro per
  obtain ⟨hN,p,hp,same⟩ := per
  obtain ⟨h,distinct⟩ := distinguish j
  have many (t k : Nat) (late : hN≤t) : (feed f (t+k*p)).testBit j = (feed f t).testBit j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      exact (same (t+k*p) (by omega)).trans ih
  have read (n:Nat) : feed f (18*n+h.val)=frame (f n) h.val := by
    have div : (18*n+h.val)/18=n := by have := h.isLt; omega
    have rem : (18*n+h.val)%18=h.val := by have := h.isLt;omega
    simp [feed,div,rem]
  apply aper
  refine ⟨hN,p,hp,fun n hn => ?_⟩
  have agree := many (18*n+h.val) 18 (by omega)
  rw [show 18*n+h.val+18*p=18*(n+p)+h.val by omega,read,read] at agree
  cases a : f (n+p) <;> cases b : f n <;> simp [a,b] at agree ⊢ <;>
    first | exact distinct agree | exact distinct agree.symm

end Rule30SixTriangleControl
