import Ruliology.CellularAutomata.Rule30FiniteStrips
import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-! Connect finite overlap certificates to the spatial strips of one Rule 30 history. -/
namespace TriangleFourPhysical
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30StripCertificates

/-- Row of w cells starting j positions east of the band's west end i. -/
def row (x : Int → Bool) (i : Int) (w j t : Nat) : Nat :=
  Rule30FiniteStrips.encRow x t (i+(j:Int)-1) w

theorem bounded (x : Int → Bool) (i : Int) (w j t : Nat) : row x i w j t < 2^w :=
  (Rule30FiniteStrips.enc_encRow ..).1

theorem bits (x : Int → Bool) (i:Int) (w j t k:Nat) :
    (row x i w j t).testBit k = (decide (k<w) && evol x t (i+j+k)) := by
  simp [row,Rule30FiniteStrips.testBit_encRow]

theorem steps (x : Int → Bool) (i:Int) (w j t:Nat) :
    ∃ a b : Bool, row x i w j (t+1)=stripStep w a b (row x i w j t) := by
  let v := i+(j:Int)
  refine ⟨evol x t (v-1),evol x t (v+w),?_⟩
  have hs := Rule30FiniteStrips.enc_step (Rule30FiniteStrips.enc_encRow (x:=x) w t (v-1))
  apply Nat.eq_of_testBit_eq; intro k
  rw [bits]; by_cases hk : k<w
  · simpa [v,row,hk] using (hs.2 k hk).symm
  · have hle : 2^w≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    simp [hk,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt ..) hle)]

theorem split (x : Int → Bool) (i:Int) (w j t:Nat) :
    row x i (w+1) j t / 2 = row x i w (j+1) t ∧
    row x i (w+1) j t % 2^w = row x i w j t := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k
  · rw [show row x i (w+1) j t / 2 = row x i (w+1) j t >>> 1 by
      rw [Nat.shiftRight_eq_div_pow],Nat.testBit_shiftRight,bits,bits]
    by_cases hk : k<w
    · simp [hk,show 1+k<w+1 by omega]; congr 1;omega
    · simp [hk,show ¬1+k<w+1 by omega]
  · rw [Nat.testBit_mod_two_pow,bits,bits]
    by_cases hk:k<w <;> simp [hk,show k<w → k<w+1 by omega]

def masked (s : Nat) : Nat := if s.testBit 0 then 1 else if s.testBit 1 then 2 else 0

private def code (a b:Bool) : Nat := if a then 1 else if b then 2 else 0
private theorem code_sound : ∀ a b c d:Bool, code a b=code c d → a=c ∧ (c=false → b=d) := by decide

theorem jen (x : Int → Bool) (lo i : Int) (edge:x lo=true) (left:∀ p<lo,x p=false)
    (w j : Nat) (hw : 2≤w) (T P : Nat) (pos : 0<P)
    (per : ∀ t≥T, masked (row x i w j (t+P)) = masked (row x i w j t)) : False := by
  have reading (t:Nat) : masked (row x i w j t) =
      code (evol x t (i+j)) (evol x t (i+j+1)) := by
    unfold masked code; rw [bits,bits];simp [show 1<w by omega,show 0<w by omega]
  have same (t:Nat) (ht:T≤t) := per t ht
  have rules (t:Nat) (ht:T≤t) := code_sound _ _ _ _ (show
      code (evol x (t+P) (i+j)) (evol x (t+P) (i+j+1)) =
      code (evol x t (i+j)) (evol x t (i+j+1)) by simpa only [reading] using same t ht)
  exact Rule30FiniteMaskedJen.masked_jen edge left (i+j) pos
    (fun t h => (rules t h).1) (fun t h => (rules t h).2)

/-- Four adjacent white cells and their two forced white children. The west
endpoint of the base is i+j. This wording allows even widths without picking
one of their two central columns as an artificial midpoint. -/
def Four (x : Int → Bool) (t : Nat) (s : Int) : Prop :=
  (∀ k : Fin 4,evol x t (s+k.val) = false) ∧
  (∀ k : Fin 2,evol x (t+1) (s+1+k.val)=false)

theorem zero_four (x : Int → Bool) (i:Int) (j t:Nat) (h : row x i 4 j t=0) :
    Four x t (i+j) := by
  have west (k:Nat) (hk:k<4) : evol x t (i+j+k) = false := by
    have hy := bits x i 4 j t k
    rw [h] at hy; simpa [hk] using hy.symm
  refine ⟨fun k => west k.val k.isLt,?_⟩
  intro k
  let v := i+j+1+k.val
  have a : evol x t (v-1)=false := by
    rw [show v-1=i+j+k.val by dsimp [v];omega]; exact west k.val (by have := k.isLt;omega)
  have b : evol x t v=false := by
    rw [show v=i+j+((k.val+1:Nat):Int) by dsimp [v];omega]
    exact west (k.val+1) (by have := k.isLt;omega)
  have c : evol x t (v+1)=false := by
    rw [show v+1=i+j+((k.val+2:Nat):Int) by dsimp [v];omega]
    exact west (k.val+2) (by have := k.isLt;omega)
  change rule (evol x t (v-1)) (evol x t v) (evol x t (v+1)) = false
  rw [a,b,c];rfl

end TriangleFourPhysical
