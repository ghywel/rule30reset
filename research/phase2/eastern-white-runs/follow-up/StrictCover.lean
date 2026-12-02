import PhaseCover
import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-! The short eastern observation can cover all phases in a genuine Rule 30
evolution whose constant runs are bounded. Any prescribed finite initial
window and the whole initial right half can agree with the singleton. -/
namespace StrictCover
open Ruliology.CellularAutomata Rule30Realization Rule30FiniteConfigs Rule30Jen
open EasternRuns EasternPhaseCover

/-- One black per aligned four ticks. Its position rotates between long epochs. -/
def word (t : Nat) : Bool := decide (t%4 = (t/4).log2%4)

private theorem both_in_seven (t : Nat) (b : Bool) :
    ∃ u, u<7 ∧ word (t+u)≠b := by
  let q := (t+3)/4
  let v := q.log2%4
  have aligned : t≤4*q ∧ 4*q≤t+3 := by dsimp [q]; omega
  have hit (j : Nat) (hj : j<4) : word (4*q+j)=decide (j=v) := by
    unfold word; dsimp [v]
    rw [show (4*q+j)%4=j by omega,show (4*q+j)/4=q by omega]
  have hv : v<4 := Nat.mod_lt _ (by decide)
  cases b with
  | false =>
    refine ⟨4*q+v-t,by omega,?_⟩
    rw [show t+(4*q+v-t)=4*q+v by omega,hit v hv]; simp
  | true =>
    let j := (v+1)%4
    refine ⟨4*q+j-t,by dsimp [j]; omega,?_⟩
    rw [show t+(4*q+j-t)=4*q+j by omega,hit j (Nat.mod_lt _ (by decide))]
    simp [j,show (v+1)%4≠v by omega]

/-- The start of a white triple visits each residue of every modulus cofinally. -/
theorem word_triples (p r T : Nat) (hp : 0<p) (hr : r<p) :
    ∃ t, T≤t ∧ t%p=r ∧ ∀ u<3, word (t+u)=false := by
  let e := 4*(p+r+T+4)+(r+3)%4
  let N := 4*2^e
  let d := 4*p
  let k := N/d+1
  let t := d*k+r
  have large : e < 2^e := Nat.lt_two_pow_self
  have dp : 0<d := by dsimp [d]; omega
  have rem := Nat.mod_lt N dp
  have splitN := Nat.mod_add_div N d
  have fits : N≤t ∧ t+2<2*N ∧ T≤t := by
    dsimp [t,k]
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [d,N,e] at *; omega
  have form : t=4*(k*p)+r := by dsimp [t,d]; rw [Nat.mul_assoc,Nat.mul_comm p k]
  have phase : t%p=r := by
    rw [form,←Nat.mul_assoc,Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt hr]
    simp [Nat.mod_eq_of_lt hr]
  refine ⟨t,fits.2.2,phase,fun u hu => ?_⟩
  have log : ((t+u)/4).log2=e := by
    apply (Nat.log2_eq_iff (by dsimp [N] at fits; omega)).mpr
    rw [Nat.pow_succ]
    dsimp [N] at fits; omega
  unfold word
  rw [log,form]
  apply decide_eq_false
  dsimp [e]; omega

private theorem trace_extension (base : Int → Bool) (c : Nat → Bool) (n : Nat)
    (h : ∀ s, s≤n → c s=evol base s 0) :
    ∃ y, (∀ i : Int, -(n:Int)≤i → y i=base i) ∧ ∀ t, evol y t 0=c t := by
  let orig := fun t => evol base t 0
  have base_eq : base=conf base orig :=
    unique (fun p hp => ((realize base orig).1 p hp).symm) (fun t => ((realize base orig).2 t).symm)
  refine ⟨conf base c,?_,(realize base c).2⟩
  intro i hi
  by_cases east : 1≤i
  · exact (realize base c).1 i east
  · rw [congrFun base_eq i]
    change (if 1≤i then _ else _)=(if 1≤i then _ else _)
    rw [ite_eq_right east,ite_eq_right east]
    exact lc_congr base (-i).toNat 0 (fun s hs => h s (by omega))

/-- Positive separation of the phase criterion from unbounded eastern surplus.
The construction is on unrestricted histories, with an arbitrarily long
singleton prefix and exact initial agreement at every site to its east. -/
theorem strict_near_seed (n : Nat) :
    ∃ x : Int → Bool, (∀ i : Int, -(n:Int)≤i → x i=seed i) ∧
      (∀ p : Nat, 0<p → Covers x 0 p) ∧ ¬Eastern x ∧
      ¬EventuallyPeriodic (fun t => evol x t 0) := by
  let base := shiftConfig seed 1
  let c := fun t => if t≤n+1 then evol base t 0 else word t
  obtain ⟨y,eq,trace⟩ := trace_extension base c (n+1) (fun t ht => ite_eq_left ht)
  let x := shiftConfig y (-1)
  have reads (t : Nat) : evol x t 1=c t := by
    exact (evol_shiftConfig y (-1) t 1).trans (trace t)
  have cover (p : Nat) (hp : 0<p) : Covers x 0 p := by
    apply covers_of_white_triples hp
    intro r hr T
    obtain ⟨t,ht,phase,w⟩ := word_triples p r (T+n+2) hp hr
    refine ⟨t,by omega,phase,fun u hu => ?_⟩
    rw [show (0:Int)+1=1 by decide,reads]
    exact (ite_eq_right (by omega)).trans (w u hu)
  have absent : ¬Eastern x := by
    intro h
    obtain ⟨a,b,run⟩ := (eastern_iff_solid x 1).mp h (n+9)
    obtain ⟨u,hu,diff⟩ := both_in_seven (a+(n+2)) b
    have on := run (n+2+u) (by omega)
    rw [reads] at on
    dsimp [c] at on
    rw [ite_eq_right (by omega),←Nat.add_assoc] at on
    exact diff on
  refine ⟨x,?_,cover,absent,?_⟩
  · intro i hi
    change y (i+(-1))=seed i
    rw [eq _ (by omega)]
    change seed (i+(-1)+1)=seed i
    rw [show i+(-1)+1=i by omega]
  · rintro ⟨T,p,hp,per⟩
    obtain ⟨A,b,tail⟩ := constant_of_cover (cover p hp) per
    apply absent
    exact (eastern_iff_solid x 0).mpr (fun k => ⟨A,b,fun u _ => tail _ (by omega)⟩)

end StrictCover
