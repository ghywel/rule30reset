module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-! ## A finite east-only implementation of the maximal omission rule

At local date t, bit zero of the packed row is the eastern neighbour and
higher bits continue east. Only the first M+1 initial bits can affect
the eastern neighbour through local date M. -/

namespace EastSearch

def push (n : Nat) (b : Bool) : Nat := 2^1*n+b.toNat

private theorem pushBit (n : Nat) (b : Bool) (j : Nat) :
    (push n b).testBit j = if j = 0 then b else n.testBit (j-1) := by
  unfold push
  rw [Nat.testBit_two_pow_mul_add n (by have := b.toNat_le; omega) j]
  cases j <;> cases b <;> simp

private theorem encode (len : Nat) (f : Nat → Bool) :
    ∃ n < 2^len, ∀ j < len, n.testBit j = f j := by
  induction len generalizing f with
  | zero => exact ⟨0,by decide,fun j hj => False.elim (by omega)⟩
  | succ len ih =>
    obtain ⟨n,lt,e⟩ := ih (fun j => f (j+1))
    refine ⟨push n (f 0), ?_, ?_⟩
    · unfold push
      rw [Nat.pow_succ]
      have := (f 0).toNat_le
      omega
    intro j hj
    rw [pushBit]
    cases j with
    | zero => rfl
    | succ j => exact e j (by omega)

/-- Use C as the fixed centre driver and n as the strict eastern launch word. -/
def run (C : Nat → Bool) (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 =>
    let e := run C n t
    push e (C t) ^^^ (e ||| (e >>> 1))

private theorem stepBit (C : Nat → Bool) (n t j : Nat) :
    (run C n (t+1)).testBit j =
      rule (if j = 0 then C t else (run C n t).testBit (j-1))
        ((run C n t).testBit j) ((run C n t).testBit (j+1)) := by
  simp only [run,Nat.testBit_xor,pushBit,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.add_comm 1,rule]

/-- On earlier white dates the eastern neighbour equals W xor the next C. -/
def accepts (M : Nat) (C W : Nat → Bool) (n : Nat) : Bool :=
  (List.range M).all fun t =>
    C t || ((run C n t).testBit 0 == (W t ^^ C (t+1)))

/-- Scan a launch word with one packed update per date. -/
def scan (C W : Nat → Bool) (n : Nat) : Nat → Nat × Bool
  | 0 => (n,true)
  | t+1 =>
    let (e,ok) := scan C W n t
    (push e (C t) ^^^ (e ||| (e >>> 1)),
      ok && (C t || (e.testBit 0 == (W t ^^ C (t+1)))))

private theorem scan_eq (C W : Nat → Bool) (n M : Nat) :
    scan C W n M = (run C n M, accepts M C W n) := by
  induction M with
  | zero => rfl
  | succ t ih => simp [scan,ih,accepts,List.range_succ,run]

/-- Does one of the 2^(M+1) launches survive with eastern bit b? -/
def possible (M : Nat) (C W : Nat → Bool) (b : Bool) : Bool :=
  Nat.any (2^(M+1)) fun n _ =>
    let (e,ok) := scan C W n M
    ok && (e.testBit 0 == b)

private theorem accepts_iff (M : Nat) (C W : Nat → Bool) (n : Nat) :
    accepts M C W n = true ↔
      ∀ t < M, C t = false → (run C n t).testBit 0 = (W t ^^ C (t+1)) := by
  simp only [accepts,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq]
  constructor
  · intro h t ht white
    exact (h t ht).resolve_left (by simp [white])
  intro h t ht
  cases e : C t with
  | true => exact Or.inl rfl
  | false => exact Or.inr (h t ht e)

private theorem drive {M n : Nat} {C : Nat → Bool} {y : Nat → Int → Bool}
    (hy : Orbit y) (launch : ∀ j ≤ M, n.testBit j = y 0 ((j:Int)+1))
    (t : Nat) (past : ∀ s < t, y s 0 = C s)
    (j : Nat) (hj : t+j ≤ M) :
    (run C n t).testBit j = y t ((j:Int)+1) := by
  induction t generalizing j with
  | zero => exact launch _ (by omega)
  | succ t ih =>
    have sub : ∀ s < t, y s 0 = C s := fun s h => past s (by omega)
    rw [stepBit,hy,ih sub j (by omega),ih sub (j+1) (by omega)]
    by_cases z : j=0
    · subst j
      rw [ite_eq_left rfl, ← past t (by omega)]
      rfl
    · rw [ite_eq_right z,ih sub (j-1) (by omega),
        show (↑(j-1 : Nat) : Int)+1=(j:Int)+1-1 by omega]
      rw [show (↑(j+1 : Nat) : Int)=(j:Int)+1 by omega]

private def join (x : Nat → Int → Bool) (a n : Nat) : Nat → Int → Bool
  | 0, j => if j ≤ 0 then x a j else n.testBit (j-1).toNat
  | t+1, j => rule (join x a n t (j-1)) (join x a n t j) (join x a n t (j+1))

private theorem joinOrbit (x : Nat → Int → Bool) (a n : Nat) : Orbit (join x a n) :=
  fun _ _ => rfl

private theorem joinLaunch (x : Nat → Int → Bool) (a n j : Nat) :
    n.testBit j = join x a n 0 ((j:Int)+1) := by
  rw [join,ite_eq_right (by omega)]
  simp

private theorem west {M a n : Nat} {x : Nat → Int → Bool} (hx : Orbit x)
    (ok : accepts M (fun i => x (a+i) 0) (fun i => x (a+i) (-1)) n = true)
    (t : Nat) (ht : t ≤ M) (j : Int) (hj : j ≤ 0) :
    join x a n t j = x (a+t) j := by
  induction t using Nat.strongRecOn generalizing j with
  | ind u ih =>
    cases u with
    | zero => rw [join,ite_eq_left hj,Nat.add_zero]
    | succ t =>
      rw [joinOrbit x a n t j,show a+(t+1) = a+t+1 by omega,hx,
        ih t (by omega) (by omega) (j-1) (by omega),ih t (by omega) (by omega) j hj]
      by_cases z : j+1 ≤ 0
      · rw [ih t (by omega) (by omega) (j+1) z]
      have : j = 0 := by omega
      subst j
      have e := drive (C := fun i => x (a+i) 0) (M := M)
        (joinOrbit x a n) (fun i _ => joinLaunch x a n i) t
        (fun s hs => ih s (by omega) (by omega) 0 (by omega)) 0 (by omega)
      change _ = join x a n t 1 at e
      rw [show (0:Int)+1=1 by decide, ← e]
      cases white : x (a+t) 0 with
      | true => simp [rule]
      | false =>
        have r := (accepts_iff _ _ _ _).mp ok t (by omega) white
        rw [show a+(t+1)=a+t+1 by omega,hx,white] at r
        rw [r]
        exact (by decide : ∀ a b : Bool, rule a false (a ^^ rule a false b) =
          rule a false b) _ _

private theorem readEast {x : Nat → Int → Bool} (hx : Orbit x) {a t : Nat}
    (white : x (a+t) 0 = false) :
    x (a+t) 1 = (x (a+t) (-1) ^^ x (a+(t+1)) 0) := by
  rw [show a+(t+1)=a+t+1 by omega,hx,white]
  exact (by decide : ∀ a b : Bool, b = (a ^^ rule a false b)) _ _

/-- Every surviving eastern word extends to a full orbit, and each admissible
full orbit is represented by its initial M+1 strict eastern bits. -/
theorem possible_iff {x : Nat → Int → Bool} (hx : Orbit x) {M v : Nat} (hv : M ≤ v)
    (b : Bool) :
    possible M (fun i => x (v-M+i) 0) (fun i => x (v-M+i) (-1)) b = true ↔
    ∃ y, Orbit y ∧ EastAgree M x v y ∧ y M 1 = b := by
  simp only [possible,Nat.any_eq_finRange_any,List.any_eq_true,scan_eq,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨n,_⟩,_,ok,last⟩
    let y := join x (v-M) n
    have hy : Orbit y := joinOrbit _ _ _
    have c (t : Nat) (ht : t ≤ M) : y t 0 = x (v-M+t) 0 := west hx ok t ht 0 (by decide)
    have e (t : Nat) (ht : t ≤ M) :
        (run (fun i => x (v-M+i) 0) n t).testBit 0 = y t 1 :=
      drive (M := M) hy (fun i _ => joinLaunch x (v-M) n i) t
        (fun i h => c i (by omega)) 0 ht
    refine ⟨y,hy,⟨?_,?_⟩,(e M (Nat.le_refl _)).symm.trans last⟩
    · intro s hs
      rw [c _ (by omega),show v-M+(M-s)=v-s by omega]
    · intro s pos hs white
      have w : x (v-M+(M-s)) 0 = false := by rwa [show v-M+(M-s)=v-s by omega]
      have r := (accepts_iff _ _ _ _).mp ok (M-s) (by omega) w
      rw [← readEast hx w,e _ (by omega),show v-M+(M-s)=v-s by omega] at r
      exact r
  · rintro ⟨y,hy,agree,last⟩
    obtain ⟨n,lt,launch⟩ := encode (M+1) (fun j => y 0 ((j:Int)+1))
    have c (t : Nat) (ht : t ≤ M) : y t 0 = x (v-M+t) 0 := by
      have h := agree.1 (M-t) (by omega)
      rwa [show M-(M-t)=t by omega,show v-(M-t)=v-M+t by omega] at h
    have e (t : Nat) (ht : t ≤ M) :
        (run (fun i => x (v-M+i) 0) n t).testBit 0 = y t 1 :=
      drive (M := M) hy (fun j hj => launch j (by omega)) t
        (fun i h => c i (by omega)) 0 ht
    refine ⟨⟨n,lt⟩,by simp,(accepts_iff _ _ _ _).mpr ?_,(e M (Nat.le_refl _)).trans last⟩
    intro t ht white
    rw [e _ (by omega), ← readEast hx white]
    have h := agree.2 (M-t) (by omega) (by omega)
      (by rwa [show v-(M-t)=v-M+t by omega])
    rwa [show M-(M-t)=t by omega,show v-(M-t)=v-M+t by omega] at h

/-- The maximal skip flag uses the centre window and the M preceding
western bits. No eastern cells are among its inputs. -/
def flag (M : Nat) (x : Nat → Int → Bool) (v : Nat) : Bool :=
  let C := fun i => x (v-M+i) 0
  let W := fun i => x (v-M+i) (-1)
  decide (M ≤ v) && !x v 0 && !(possible M C W false && possible M C W true)

theorem flag_iff_eastFixed {x : Nat → Int → Bool} (hx : Orbit x) (M v : Nat) :
    flag M x v = true ↔ EastFixed M x v := by
  unfold flag
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hv,white⟩,test⟩
    refine ⟨hv,white,fun y z hy hz ay az => ?_⟩
    have f := (possible_iff hx hv (y M 1)).mpr ⟨y,hy,ay,rfl⟩
    have g := (possible_iff hx hv (z M 1)).mpr ⟨z,hz,az,rfl⟩
    cases e : y M 1 <;> cases d : z M 1 <;> first | rfl | simp [e,d] at f g; simp [f,g] at test
  · rintro ⟨hv,white,all⟩
    refine ⟨⟨hv,white⟩,?_⟩
    apply (by decide : ∀ a b : Bool, (a = true → b = true → False) → (a && b) = false)
    intro f g
    obtain ⟨y,hy,ay,ef⟩ := (possible_iff hx hv false).mp f
    obtain ⟨z,hz,az,eg⟩ := (possible_iff hx hv true).mp g
    have e := all y z hy hz ay az
    simp [ef, eg] at e

theorem flag_iff_determined {x : Nat → Int → Bool} (hx : Orbit x) (M v : Nat) :
    flag M x v = true ↔ Determined M x v :=
  (flag_iff_eastFixed hx M v).trans (determined_iff_eastFixed hx).symm

private theorem one (C W : Nat → Bool) :
    (!(possible 1 C W false && possible 1 C W true)) = (!C 0 && (W 0 ^^ C 1)) := by
  unfold possible
  rw [show 2^(1+1)=4 by decide]
  simp only [Nat.any_succ,Nat.any_zero,scan]
  cases a : C 0 <;> cases b : C 1 <;> cases c : W 0 <;> decide

/-- At memory one the consecutive-whites rule is exhaustive. -/
theorem flag_one (x : Nat → Int → Bool) (v : Nat) :
    flag 1 x v = true ↔ 1 ≤ v ∧ x v 0 = false ∧ x (v-1) 0 = false ∧ x (v-1) (-1) = true := by
  unfold flag
  simp only [one]
  by_cases hv : 1 ≤ v
  · simp [hv, show v-1+1=v by omega]
    cases x v 0 <;> simp
  simp [hv]

theorem determined_one_iff {x : Nat → Int → Bool} (hx : Orbit x) (v : Nat) :
    Determined 1 x v ↔ 1 ≤ v ∧ x v 0 = false ∧ x (v-1) 0 = false ∧ x (v-1) (-1) = true :=
  (flag_iff_determined hx 1 v).symm.trans (flag_one x v)

theorem flag_eq (M v : Nat) : flag M cell v = determinedFlag M v := by
  unfold determinedFlag
  by_cases h : Determined M cell v
  · rw [@decide_eq_true _ (Classical.propDecidable _) h]
    exact (flag_iff_determined orbit_cell M v).mpr h
  rw [@decide_eq_false _ (Classical.propDecidable _) h]
  exact (by decide : ∀ b : Bool, (b=true → False) → b=false) _
      (fun e => h ((flag_iff_determined orbit_cell M v).mp e))

theorem flagAperiodic {D : Nat} (F : AlignedReadout D) (dual : SelfDual F) (M : Nat)
    (ep : EventuallyPeriodic (fun t => cell t 0)) :
    ¬ EventuallyPeriodic (fun v => flag M cell v || alignedMask F v) := by
  simp only [flag_eq]
  exact determinedAperiodic F dual M ep

end EastSearch
end Ruliology.CellularAutomata.Rule30DiagonalReversal
