module

public import Detect
public import East
public import Ruliology.CellularAutomata.Rule30PulseRelay

/-!
# The deadlines at the moving boundary

Pairs are counted from one. The first pair is exceptional because only
the OR is used initially. At every later even tick the whole pair is needed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30ZeroBoundaryBarriers (evol_restart)
open Rule30PulseRelay.EchoGeometry (WBAt)

/-- Uniform simultaneous wall building, at the origin and from tick zero. -/
def Wall (k n : Nat) := ∀ x, Black x n → WBAt x n 0 k

theorem wall_later {k n N : Nat} (h : Wall k n) (le : n ≤ N) : Wall k N := by
  intro x hx
  have a := h (evol x (N-n)) (fun u hu => by rw [evol_restart]; exact hx _ (by omega))
  unfold WBAt at *
  simpa only [evol_restart,show N-n+n=N by omega] using a

theorem nine (k : Nat) : Wall k (9*k) := by
  intro x hx
  have h := Rule30PulseRelay.nineBuilds x 0 k 0 (by simpa [Black] using hx)
  simpa using h

/-- Positive radii require the first OR and, at each subsequent even
offset 2r before j, r+1 locked pairs by that offset. -/
def Deadlines (K j : Nat) :=
  (0 < j → 8 ≤ K) ∧ ∀ r : Nat, 1 ≤ r → 2*r < j → Wall (r+1) (K+2*r)

private def sevenRow (p : Int) : Bool :=
  if p ≤ 0 then decide (p%2 = 0) else decide (p = 1 ∨ p = 2 ∨ p = 5)

private theorem seven :
    Black sevenRow 7 ∧ (evol sevenRow 7 1 || evol sevenRow 7 2) = false := by
  have a : ∀ t : Fin 7, evol sevenRow t 0 = true := by decide +kernel
  exact ⟨fun t h => a ⟨t,h⟩,by decide +kernel⟩

private theorem first {K j : Nat} (h : Determines K j) (hj : 0 < j) : 8 ≤ K := by
  by_cases b : K ≤ 7
  · have a : Black (evol sevenRow (7-K)) K := by
      intro s hs
      rw [evol_restart]
      exact seven.1 _ (by omega)
    have u := (necessary h _ a 0 hj).2
    simp only [Nat.add_zero,evol_restart,show 7-K+K=7 by omega,
      Int.ofNat_zero,Int.zero_add] at u
    exact Bool.noConfusion (seven.2.symm.trans u)
  · omega

private theorem eight {K : Nat} {x : Row} (hk : 8 ≤ K) (h : Black x K) :
    (evol x K 1 || evol x K 2) = true ∧ evol x (K+1) 2 = true := by
  have a := Rule30WesternReferences.Stripe.shield (x:=evol x) (fun _ _ => rfl) 0 (K-8)
    (fun u _ hu => h u (by omega))
  rw [show K-8+9=K+1 by omega,show K-8+8=K by omega] at a
  refine ⟨?_,a.2⟩
  have b : xor (evol x K 0) (evol x K 1 || evol x K 2) = !evol x K 0 := a.1
  exact Bool.xor_right_inj.mp (b.trans (Bool.xor_true _).symm)

private theorem paired {K j : Nat} (h : Determines K j) {r : Nat} (hr : 1 ≤ r)
    (lt : 2*r < j) (x : Row) (hx : Black x (K+2*r)) :
    evol x (K+2*r) (2*(r:Int)+1) = false ∧ evol x (K+2*r) (2*(r:Int)+2) = true := by
  have a := necessary h x (fun i hi => hx i (by omega)) (2*r) lt
  have b := a.1 (by omega)
  have c := a.2
  rw [decide_eq_false (by omega : ¬2*r%2=1)] at b
  rw [b,Bool.false_or] at c
  push_cast at b c
  exact ⟨b,c⟩

theorem need {K j : Nat} (h : Determines K j) : Deadlines K j := by
  refine ⟨first h,?_⟩
  intro r hr lt x hx i hi u
  by_cases a : i = 1
  · subst i
    have b := wall_later (nine 1) (N:=K+2*r) (by have := first h (by omega); omega)
    exact b x hx 1 hi (by decide)
  · let y := evol x (2*r-2*(i-1))
    have b : Black y (K+2*(i-1)) := by
      intro s hs
      unfold y
      rw [evol_restart]
      exact hx _ (by omega)
    have c := paired h (r:=i-1) (by omega) (by omega) y b
    unfold y at c
    rw [evol_restart,evol_restart,show 2*r-2*(i-1)+(K+2*(i-1))=K+2*r by omega,
      show 2*(((i-1:Nat):Int))+1 = 0+2*(i:Int)-1 by omega,
      show 2*(((i-1:Nat):Int))+2 = 0+2*(i:Int) by omega] at c
    exact c

private theorem even_edge {K j : Nat} (d : Deadlines K j) {r : Nat} (hr : 1 ≤ r)
    (lt : 2*r < j) (x : Row) (hx : Black x K) :
    evol x (K+2*r) (2*(r:Int)+1) = false ∧ evol x (K+2*r) (2*(r:Int)+2) = true := by
  let y := conf x (fun _ => true)
  have a : Black y (K+2*r) := fun i _ => (realize x _).2 i
  have b := d.2 r hr lt y a (r+1) (by omega) (by omega)
  have eq (p : Int) (hp : 2*(r:Int) < p) : evol y (K+2*r) p = evol x (K+2*r) p :=
    ahead (K:=K) (fun i hi => (realize x _).1 i hi)
      (fun s hs => (a s (by omega)).trans (hx s hs).symm) _ _ (by omega) (by omega)
  rw [eq _ (by omega),eq _ (by omega),show 0+2*((r+1:Nat):Int)-1=2*(r:Int)+1 by omega,
    show 0+2*((r+1:Nat):Int)=2*(r:Int)+2 by omega] at b
  exact b

theorem sufficient {K j : Nat} (d : Deadlines K j) (x : Row) (hx : Black x K) : Edge x K j := by
  intro t ht
  have b := eight (d.1 (by omega)) hx
  by_cases z : t = 0
  · subst t
    exact ⟨fun h => by omega,b.1⟩
  by_cases e : t%2 = 1
  · have a : evol x (K+t) (t+1) = true := by
      by_cases u : t = 1
      · subst t; exact b.2
      obtain ⟨l,r⟩ := even_edge d (r:=t/2) (by omega) (by omega) x hx
      rw [show K+t=K+2*(t/2)+1 by omega,evol,
        show (t:Int)+1-1=2*((t/2:Nat):Int)+1 by omega,
        show (t:Int)+1=2*((t/2:Nat):Int)+2 by omega,l,r]
      rfl
    simp [e,a]
  · obtain ⟨l,r⟩ := even_edge d (r:=t/2) (by omega) (by omega) x hx
    rw [show K+2*(t/2)=K+t by omega,show 2*((t/2:Nat):Int)=(t:Int) by omega] at l r
    simp [e,l,r]

def ReadsPatch (K j : Nat) :=
  ∀ (x y : Row), Black x K → Black y K →
    ((∀ s, s < 2*j+1 → evol x (K+s) 0 = evol y (K+s) 0) ↔
     (∀ p : Int, -(j:Int) ≤ p → p ≤ (j:Int) → evol x (K+j) p = evol y (K+j) p))

theorem reads_of_deadlines {K j : Nat} (d : Deadlines K j) : ReadsPatch K j :=
  fun _ _ hx hy => agree_edge (sufficient d _ hx) (sufficient d _ hy)

theorem determines_of_reads {K j : Nat} (h : ReadsPatch K j) : Determines K j :=
  fun x y hx hy a i hi => (h x y hx hy).mp a i (by omega) (by omega)

theorem determines_iff (K j : Nat) : Determines K j ↔ Deadlines K j :=
  ⟨need,fun d => determines_of_reads (reads_of_deadlines d)⟩

theorem reads_iff (K j : Nat) : ReadsPatch K j ↔ Deadlines K j :=
  ⟨fun h => need (determines_of_reads h),reads_of_deadlines⟩

end Ruliology.CellularAutomata.Rule30SharpPrefix
