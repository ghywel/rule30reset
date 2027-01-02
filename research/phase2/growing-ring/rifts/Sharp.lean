import Speed

/-! A finite edit attaining the 4/13 western bound. States record a phase in the
    13-tick path, followed by twelve bits from the first wrong cell east, in little
    endian order. The last four entries are successor indices for 00, 01, 10, 11. -/
namespace Rifts
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30LightCone
namespace Sharp

abbrev State := Fin 50
private structure Case where
  r : Nat
  w : Nat
  to00 : State
  to01 : State
  to10 : State
  to11 : State

private def row (m : State) : Case :=
  ([
    ⟨0, 1267, 1, 1, 1, 1⟩,
    ⟨1, 3643, 2, 2, 2, 2⟩,
    ⟨2, 840, 3, 3, 3, 3⟩,
    ⟨3, 2808, 4, 4, 4, 4⟩,
    ⟨4, 1048, 5, 5, 6, 6⟩,
    ⟨5, 3629, 7, 7, 7, 7⟩,
    ⟨5, 1581, 8, 8, 7, 7⟩,
    ⟨6, 868, 9, 9, 9, 9⟩,
    ⟨6, 2916, 10, 10, 10, 10⟩,
    ⟨7, 2685, 11, 11, 11, 11⟩,
    ⟨7, 637, 12, 12, 12, 12⟩,
    ⟨8, 1803, 13, 14, 15, 15⟩,
    ⟨8, 3851, 15, 16, 16, 16⟩,
    ⟨9, 1228, 17, 17, 17, 17⟩,
    ⟨9, 3276, 17, 17, 17, 17⟩,
    ⟨9, 2252, 18, 18, 18, 18⟩,
    ⟨9, 204, 19, 19, 19, 19⟩,
    ⟨10, 3821, 20, 21, 21, 21⟩,
    ⟨10, 2797, 22, 23, 23, 23⟩,
    ⟨10, 749, 24, 25, 26, 26⟩,
    ⟨11, 2322, 27, 27, 27, 27⟩,
    ⟨11, 274, 28, 28, 28, 28⟩,
    ⟨11, 3346, 29, 29, 29, 29⟩,
    ⟨11, 1298, 29, 29, 29, 29⟩,
    ⟨11, 786, 29, 29, 29, 29⟩,
    ⟨11, 2834, 30, 30, 30, 30⟩,
    ⟨11, 3858, 30, 30, 30, 30⟩,
    ⟨12, 3966, 31, 32, 32, 32⟩,
    ⟨12, 1918, 33, 34, 31, 31⟩,
    ⟨12, 2942, 34, 33, 33, 33⟩,
    ⟨12, 894, 35, 36, 37, 37⟩,
    ⟨0, 2177, 38, 38, 38, 38⟩,
    ⟨0, 129, 39, 39, 39, 39⟩,
    ⟨0, 1153, 40, 40, 40, 40⟩,
    ⟨0, 3201, 40, 40, 40, 40⟩,
    ⟨0, 641, 41, 41, 41, 41⟩,
    ⟨0, 2689, 42, 42, 42, 42⟩,
    ⟨0, 3713, 42, 42, 42, 42⟩,
    ⟨1, 2951, 43, 43, 43, 43⟩,
    ⟨1, 903, 44, 44, 45, 45⟩,
    ⟨1, 3975, 46, 46, 46, 46⟩,
    ⟨1, 3463, 44, 44, 44, 44⟩,
    ⟨1, 1415, 45, 45, 44, 44⟩,
    ⟨2, 2248, 3, 3, 3, 3⟩,
    ⟨2, 1224, 47, 47, 47, 47⟩,
    ⟨2, 3272, 47, 47, 47, 47⟩,
    ⟨2, 200, 48, 48, 48, 48⟩,
    ⟨3, 3832, 4, 4, 4, 4⟩,
    ⟨3, 760, 49, 49, 49, 49⟩,
    ⟨4, 3096, 6, 6, 6, 6⟩
  ] : List Case).getD m.val ⟨0,0,0,0,0,0⟩
def index (m : State) := (row m).r
def phaseAt (m : State) := [2,18,4,20,5,22,8,24,9,27,12,30,15].getD (index m) 0
def k (m : State) := [0,1,0,0,1,1,0,0,2,0,2,0,2].getD (index m) 0
def dropAt (r : Nat) : Nat := [0,9,5,14,23,19,15,24,33,16,25,8,17].getD r 0

def go (m : State) (a b : Bool) : State :=
  if a then (if b then (row m).to11 else (row m).to10)
  else (if b then (row m).to01 else (row m).to00)
def data (m : State) (a b : Bool) (j : Int) : Bool :=
  if j < 0 then W (j+phaseAt m)
  else if j < 12 then (row m).w.testBit j.toNat
  else if j = 12 then a else b

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
private theorem trans : ∀ m : State, ∀ a b : Bool,
    k m ≤ 2 ∧ index (go m a b) = (index m+1)%13 ∧
    phaseAt (go m a b) = (phaseAt m+16+k m)%31 ∧
    dropAt (index (go m a b)) + 13*k m = dropAt (index m) + 9 ∧
    (row m).w.testBit 0 ≠ W (phaseAt m) ∧
    ∀ u : Fin 14, u.val < k m + 12 →
      tick (data m a b) ((u.val:Int)-1) =
        data (go m a b) false false ((u.val:Int)-k m) := by
  decide +kernel

def Saw (x : Row) (s i : Int) (m : State) : Prop :=
  ix (i+s) = phaseAt m ∧ ∀ j, j < (12:Int) → x (i+j) = data m false false j

theorem wrong {x : Row} {s i : Int} {m : State} (h : Saw x s i m) : Front x s i := by
  constructor
  · intro j hj
    have a := h.2 (j-i) (by omega)
    rw [show i+(j-i)=j by omega,data,ite_eq_left (by omega),← h.1] at a
    rw [a]; unfold ix W; congr 2; omega
  · have a := h.2 0 (by omega)
    rw [show i+0=i by omega] at a
    have e := (trans m false false).2.2.2.2.1
    rw [← h.1] at e
    rw [a,show W (i+s) = W (ix (i+s)) by unfold ix W; congr 2; omega]
    exact e


theorem step {x : Row} {s i : Int} {m : State} (h : Saw x s i m) :
    ∃ n, Saw (tick x) (s+17) (i-1+k m) n ∧ index n = (index m+1)%13 ∧
    dropAt (index n) + 13*k m = dropAt (index m) + 9 := by
  let a := x (i+12)
  let b := x (i+13)
  let n := go m a b
  obtain ⟨hk,hn,hp,hd,_,hc⟩ := trans m a b
  have he : ix (i-1+k m+(s+17)) = phaseAt n := by
    unfold n
    rw [hp,← h.1]
    unfold ix
    omega
  refine ⟨n,⟨he,?_⟩,hn,hd⟩
  have u : ∀ z : Int, z ≤ 13 → x (i+z) = data m a b z := by
    intro z hz
    by_cases lt : z < 12
    · rw [h.2 z lt]; simp [data,lt]
    rcases show z=12 ∨ z=13 by omega with e|e <;> rw [e] <;> rfl
  intro j hj
  by_cases neg : j + k m < 0
  · have f := (wrong h).1
    let v := i-1+k m+j
    change tick x v = _
    rw [tick, f (v-1) (by unfold v; omega), f v (by unfold v; omega), f (v+1) (by unfold v; omega),
        show v-1+s=v+s-1 by omega,show v+1+s=v+s+1 by omega,shift,data,
        ite_eq_left (by omega),← he]
    unfold W ix v
    congr 2; omega
  · let r : Fin 14 := ⟨(j+k m).toNat,by omega⟩
    have eq : (r.val:Int) = j+k m := by unfold r; simp; omega
    have e := hc r (by omega)
    rw [show (r.val:Int)-k m=j by omega] at e
    rw [← e, tick,tick,
      show i-1+k m+j=i+((r.val:Int)-1) by omega,
      show i+((r.val:Int)-1)-1=i+((r.val:Int)-1-1) by omega,
      show i+((r.val:Int)-1)+1=i+((r.val:Int)-1+1) by omega,
      u _ (by omega),u _ (by omega),u _ (by omega)]

theorem path {x : Row} {s i : Int} (h : Saw x s i 0) (t : Nat) :
    ∃ j m, Saw (evol x t) (s+17*t) j m ∧ index m = t%13 ∧
      13*(i-j)=4*t+dropAt (index m) := by
  induction t with
  | zero =>
    refine ⟨i,0,?_,by decide,?_⟩
    · simpa [show evol x 0 = x by rfl] using h
    · rw [show dropAt (index 0)=0 by decide]; omega
  | succ t ih =>
    obtain ⟨j,m,u,v,w⟩ := ih
    obtain ⟨n,a,b,c⟩ := step u
    rw [show evol x (t+1)=tick (evol x t) by rfl,
        show s+17*((t+1:Nat):Int)=s+17*t+17 by omega]
    exact ⟨_,_,a,by omega,by omega⟩

theorem cycles {x : Row} {s i : Int} (h : Saw x s i 0) (t : Nat) :
    Front (evol x (13*t)) (s+17*(13*t)) (i-4*t) := by
  obtain ⟨j,m,a,b,c⟩ := path h (13*t)
  rw [show index m = 0 by omega,show dropAt 0 = 0 by rfl] at c
  have f := wrong a
  rw [show j=i-4*t by omega] at f
  simpa using f

/-- Just the white cell at phase 22 has been made black. -/
def edit (i : Int) : Bool := if i=0 then true else W (i+22)
theorem changed : edit 0 ≠ W 22 := by decide +kernel

private def block57 : Nat → Nat
  | 0 => 28428881041945197321407806696522613878259148608958494392
  | t+1 => let y := block57 t; y ^^^ ((y >>> 1) ||| (y >>> 2))

private theorem packed (t j : Nat) (b : j+2*t < 186) :
    evol edit t ((j:Int)+t-114) = (block57 t).testBit j := by
  induction t generalizing j with
  | zero =>
    have h : ∀ u : Fin 186, edit ((u.val:Int)-114) = (block57 0).testBit u.val := by
      decide +kernel
    simpa [evol] using h ⟨j,by omega⟩
  | succ t ih =>
    rw [evol,block57,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
        ← ih j (by omega), ← ih (1+j) (by omega), ← ih (2+j) (by omega)]
    unfold rule
    congr 2
    · omega
    · congr 1; omega
    · congr 1; omega

theorem enter : Saw (evol edit 57) (22+17*57) 3 0 := by
  refine ⟨by decide,?_⟩
  intro j h
  by_cases z : j < -60
  · have he : evol edit 57 (3+j) = evol (fun i => W (i+22)) 57 (3+j) := by
      apply evol_window
      intro i _ g
      simp [edit,show i≠0 by omega]
    rw [he,walk,data,ite_eq_left (by omega),show phaseAt 0=2 by decide]
    unfold W
    congr 2; omega
  · let u : Fin 72 := ⟨(j+60).toNat,by omega⟩
    have hj : (u.val:Int)=j+60 := by unfold u; simp; omega
    have c : ∀ v : Fin 72, (block57 57).testBit v.val = data 0 false false (v.val-60 : Int) := by
      decide +kernel
    rw [show 3+j=(u.val:Int)+((57:Nat):Int)-114 by omega,packed 57 u.val (by omega),
      c u,show (u.val:Int)-60=j by omega]

private theorem more (x : Row) (a b : Nat) : evol x (a+b) = evol (evol x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg tick ih

theorem single_flip (t : Nat) :
    Front (evol edit (57+13*t)) (22+17*((57+13*t:Nat):Int)) (3-4*t) := by
  rw [more,show 22+17*((57+13*t:Nat):Int)=22+17*57+17*(13*(t:Int)) by omega]
  exact cycles enter t

end Sharp
end Rifts
