module

public import Edge

/-! The two possible motions of the first discrepancy. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ShortPair
namespace Front
open Rule30Jen

abbrev Word := List Bool
abbrev Line := Int → Bool

def Reads (x : Line) (r : Int) : Word → Prop
  | [] => True
  | b::s => x r = b ∧ Reads x (r+1) s

def Has (x : Line) (r : Int) (a : List Word) := ∃ s ∈ a, Reads x r s

private def prefixOf : Word → Word → Bool
  | [],_ => true
  | _::_,[] => false
  | a::s,b::v => a == b && prefixOf s v

private theorem shorter {x : Line} {r : Int} {s w : Word}
    (h : prefixOf w s = true) (v : Reads x r s) : Reads x r w := by
  induction w generalizing s r with
  | nil => exact True.intro
  | cons b w ih =>
    cases s with
    | nil => contradiction
    | cons a s =>
      simp only [prefixOf,Bool.and_eq_true,beq_iff_eq] at h
      rw [Reads] at v ⊢
      exact ⟨v.1.trans h.1.symm,ih h.2 v.2⟩

/-- Complete binary prefix partition by the first mismatch or a full match. -/
private def split : Word → List Word
  | [] => [[]]
  | b::s => [!b] :: (split s).map (b::·)

private theorem total (x : Line) (r : Int) (w : Word) : Has x r (split w) := by
  induction w generalizing r with
  | nil => exact ⟨[],by simp [split],True.intro⟩
  | cons b w ih =>
    by_cases h : x r = b
    · obtain ⟨s,hs,v⟩ := ih (r+1)
      exact ⟨b::s,List.mem_cons_of_mem _ (List.mem_map_of_mem hs),by rw [Reads]; exact ⟨h,v⟩⟩
    · exact ⟨[!b],by simp [split],by simp [Reads, Bool.eq_not_of_ne h]⟩

private def push (b : Bool) : Word → Word
  | u::v::s => rule b u v :: u::v::s
  | s => s

private def inv (u v : Bool) : Word → Word
  | [] => [u,v]
  | b::s => push b (inv u v s)

private theorem inv_ok {x y : Line} (h : ∀ i, y i = rule (x (i-1)) (x i) (x (i+1)))
    {r : Int} {s : Word} (v : Reads y r s) :
    ∃ a b, Reads x (r-1) (inv a b s) ∧ 2 ≤ (inv a b s).length := by
  induction s generalizing r with
  | nil => exact ⟨x (r-1),x r,by simp [Reads,inv],by simp [inv]⟩
  | cons b s ih =>
    rw [Reads] at v
    obtain ⟨u,w,g,l⟩ := ih v.2
    rw [show r+1-1=r by omega] at g
    refine ⟨u,w,?_⟩
    rw [inv]
    generalize inv u w s = k at *
    match k with
    | [] | [_] => simp at l
    | a::c::t =>
      have e := g
      simp only [Reads] at e
      have e1 := v.1
      rw [h,e.1,e.2.1] at e1
      have e2 : x (r-1) = rule b a c := by
        rw [← e1,rule,rule]; simp
      rw [push, Reads, show r-1+1=r by omega]
      exact ⟨⟨e2,g⟩,by simp⟩

def word (s : String) : Word := s.toList.map (· == '1')
private def head5 := word "10001"
def base := word "1000001111110010011011010001"

private def step (a b : List Word) : Bool :=
  a.all fun s => [true,false].all fun u => [true,false].all fun v =>
    b.any fun w => prefixOf w (inv u v (head5 ++ s))

/-- Five extra child bits are known on the left, as the parent starts six
    places west. All four right carries are admitted independently. -/
private theorem step_ok {x y : Line} {r : Int} {a b : List Word}
    (h : ∀ i, y i = rule (x (i-1)) (x i) (x (i+1)))
    (west : ∀ i, i < r+6 → y i = Q (14+(r+6)-i))
    (test : step a b = true) (hit : Has y (r+6) a) : Has x r b := by
  obtain ⟨s,hs,read⟩ := hit
  have five : Reads y (r+1) (head5 ++ s) := by
    change Reads y (r+1) (true::false::false::false::true::s)
    simp only [Reads]
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [west _ (by omega),show 14+(r+6)-(r+1)=19 by omega]; decide +kernel
    · rw [west _ (by omega),show 14+(r+6)-(r+1+1)=18 by omega]; decide +kernel
    · rw [west _ (by omega),show 14+(r+6)-(r+1+1+1)=17 by omega]; decide +kernel
    · rw [west _ (by omega),show 14+(r+6)-(r+1+1+1+1)=16 by omega]; decide +kernel
    · rw [west _ (by omega),show 14+(r+6)-(r+1+1+1+1+1)=15 by omega]; decide +kernel
    · rw [show r+1+1+1+1+1+1=r+6 by omega]; exact read
  obtain ⟨u,v,hp,_⟩ := inv_ok h five
  rw [show r+1-1=r by omega] at hp
  have c := List.all_eq_true.mp test s hs
  have d := List.all_eq_true.mp c u (by cases u <;> simp)
  have e := List.all_eq_true.mp d v (by cases v <;> simp)
  obtain ⟨w,hw,q⟩ := List.any_eq_true.mp e
  exact ⟨w,hw,shorter q hp⟩

/-- In each family the first error is at the indicated offset from the cut. -/
def clean : List Word := [base]
def at0 : List Word := [[false]]
def at19 : List Word := [
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100"]
def at22 : List Word := [
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110"]

private def stage0 := split base
private def step1 : List Word := [
  word "0",
  word "10000010",
  word "100000110",
  word "1000001110",
  word "10000011110",
  word "100000111110",
  word "100000111111000",
  word "100000111111001000",
  word "1000001111110010010",
  word "100000111111001001100",
  word "1000001111110010011010",
  word "100000111111001001101100",
  word "1000001111110010011011010000",
  word "100000111111001001101101001",
  word "10000011111100100110110101",
  word "1000001111110010011011011",
  word "10000011111100100110111",
  word "10000011111100100111",
  word "10000011111100101",
  word "1000001111110011",
  word "10000011111101",
  word "1000001111111"]
private def stage1 := base :: step1

private def step2 : List Word := [
  word "0",
  word "1000001111101",
  word "100000111111000",
  word "100000111111001000",
  word "1000001111110010010",
  word "100000111111001001100",
  word "1000001111110010011010",
  word "100000111111001001101100",
  word "1000001111110010011011010000",
  word "100000111111001001101101001",
  word "10000011111100100110110101",
  word "1000001111110010011011011",
  word "10000011111100100110111",
  word "10000011111100100111",
  word "10000011111100101",
  word "1000001111110011"]
private def stage2 := base :: step2

private def step3 : List Word := [
  word "0",
  word "10000011111010010001",
  word "1000001111110010011010",
  word "100000111111001001101100",
  word "1000001111110010011011010000",
  word "100000111111001001101101001",
  word "10000011111100100110110101",
  word "1000001111110010011011011",
  word "10000011111100100110111",
  word "10000011111100100111"]
private def stage3 := base :: step3

private def step4 : List Word := [
  word "0",
  word "100000111111001001101101001",
  word "10000011111100100110111001",
  word "1000001111110010011100001"]
private def stage4 := base :: step4

private def step5 : List Word := [
  word "0",
  word "10000011111100100110111001111",
  word "1000001111110010011100001"]
private def stage5 := base :: step5

private def step6 : List Word := [
  word "0",
  word "10000011111100100110111001111010",
  word "10000011111100100110111001111011",
  word "10000011111100100110111001111100",
  word "10000011111100100111000010000001",
  word "100000111111001001110000110011010010",
  word "100000111111001001110000110011010011",
  word "100000111111001001110000110011100100"]
private def stage6 := base :: step6

private def step7 : List Word := [
  word "0",
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110",
  word "10000011111100100110111001111011111101",
  word "10000011111100100110111001111011111110",
  word "10000011111100100110111001111100000000",
  word "10000011111100100111000010000001110011",
  word "10000011111100100111000011001101001000",
  word "10000011111100100111000011001101001010",
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100",
  word "10000011111100100111000011001110010001"]
private def stage7 := base :: step7

private def step8 : List Word := [
  word "0",
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110",
  word "10000011111100100110111001111011111110",
  word "10000011111100100110111001111100000000",
  word "10000011111100100111000010000001110011",
  word "10000011111100100111000011001101001000",
  word "10000011111100100111000011001101001010",
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100",
  word "10000011111100100111000011001110010001"]
private def stage8 := base :: step8

private def step9 : List Word := [
  word "0",
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110",
  word "10000011111100100110111001111011111110",
  word "10000011111100100110111001111100000000",
  word "10000011111100100111000010000001110011",
  word "10000011111100100111000011001101001000",
  word "10000011111100100111000011001101001010",
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100"]
private def stage9 := base :: step9

private def step10 : List Word := [
  word "0",
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110",
  word "10000011111100100110111001111011111110",
  word "10000011111100100110111001111100000000",
  word "10000011111100100111000011001101001000",
  word "10000011111100100111000011001101001010",
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100"]
private def stage10 := base :: step10

private def step11 : List Word := [
  word "0",
  word "10000011111100100110111001111010000101",
  word "10000011111100100110111001111010000110",
  word "10000011111100100111000011001101001000",
  word "10000011111100100111000011001101001010",
  word "10000011111100100111000011001101001011",
  word "10000011111100100111000011001101001100"]
private def stage11 := base :: step11

private def stage12 := clean ++ at0 ++ at19 ++ at22

private theorem ok1 : step stage0 stage1 = true := by decide +kernel
private theorem ok2 : step stage1 stage2 = true := by decide +kernel
private theorem ok3 : step stage2 stage3 = true := by decide +kernel
private theorem ok4 : step stage3 stage4 = true := by decide +kernel
private theorem ok5 : step stage4 stage5 = true := by decide +kernel
private theorem ok6 : step stage5 stage6 = true := by decide +kernel
private theorem ok7 : step stage6 stage7 = true := by decide +kernel
private theorem ok8 : step stage7 stage8 = true := by decide +kernel
private theorem ok9 : step stage8 stage9 = true := by decide +kernel
private theorem ok10 : step stage9 stage10 = true := by decide +kernel
private theorem ok11 : step stage10 stage11 = true := by decide +kernel
private theorem ok12 : step stage11 stage12 = true := by decide +kernel

inductive Kind where
  | clear | fixed | near | far
  deriving DecidableEq

def flip : Kind → Kind
  | .clear => .clear
  | .fixed => .fixed
  | .near => .far
  | .far => .near

def code : Kind → List Word
  | .clear => clean
  | .fixed => at0
  | .near => at19
  | .far => at22

def offset : Kind → Nat
  | .clear => 28
  | .fixed => 0
  | .near => 19
  | .far => 22

def Band (x : Line) (r : Int) (k : Kind) :=
  (∀ i, i < r → x i = Q (14+r-i)) ∧ Has x r (code k)

theorem back {x y : Line} {r : Int} {k : Kind}
    (h : ∀ i, y i = rule (x (i-1)) (x i) (x (i+1)))
    (a : Band y (r+6) k) : Band x r (flip k) := by
  have west := (retreat h a.1).1
  rw [show r+6-6 = r by omega] at west
  exact ⟨west,step_ok h a.1 (by cases k <;> decide +kernel) a.2⟩

theorem classify {x : Space} (hx : Full x) {b : Int}
    (west : ∀ t : Nat, ∀ i, i < b+6*t → x t i = Q (14+(b+6*t)-i)) (t : Nat) :
    ∃ k, Band (x t) (b+6*t) k := by
  let Always := fun a => ∀ n : Nat, Has (x n) (b+6*n) a
  have next {a c} (test : step a c = true) (h : Always a) : Always c := by
    intro n
    have w := west (n+1)
    have e := h (n+1)
    rw [show b+6*((n+1:Nat):Int)=b+6*n+6 by omega] at w e
    exact step_ok (hx n) w test e
  have start : Always stage0 := fun n => total _ _ _
  have s := next ok4 (next ok3 (next ok2 (next ok1 start)))
  have v := next ok8 (next ok7 (next ok6 (next ok5 s)))
  obtain ⟨w,hw,y⟩ := next ok12 (next ok11 (next ok10 (next ok9 v))) t
  simp only [stage12,List.mem_append] at hw
  rcases hw with ((l|l)|l)|l
  · exact ⟨.clear,west t,w,l,y⟩
  · exact ⟨.fixed,west t,w,l,y⟩
  · exact ⟨.near,west t,w,l,y⟩
  · exact ⟨.far,west t,w,l,y⟩

theorem get {x : Line} {r : Int} {s : Word} (a : Reads x r s)
    (j : Nat) (h : j < s.length) : x (r+j) = s.getD j false := by
  induction s generalizing j r with
  | nil => simp at h
  | cons b w ih =>
    rw [Reads] at a
    cases j with
    | zero => simpa using a.1
    | succ j =>
      rw [show r+((j+1:Nat):Int)=r+1+j by omega]
      exact ih a.2 j (by simp at h; omega)

theorem profile {x : Line} {r : Int} {k : Kind} (a : Band x r k) :
    (∀ i, i < r+offset k → x i = Q (14+r-i)) ∧
    (k ≠ .clear → x (r+offset k) ≠ Q (14+r-(r+offset k))) := by
  have check (j : Kind) : (code j).all (fun s =>
      ((List.range (offset j)).all (fun i =>
        decide (i < s.length) && s.getD i false == Q (14-(i:Int)))) &&
      (decide (j = .clear) || (decide (offset j < s.length) &&
        s.getD (offset j) false != Q (14-(offset j:Int))))) = true := by
    cases j <;> decide +kernel
  obtain ⟨s,hs,g⟩ := a.2
  have c := List.all_eq_true.mp (check k) s hs
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at c
  constructor
  · intro i h
    by_cases w : i < r
    · exact a.1 i w
    let j := (i-r).toNat
    have y := List.all_eq_true.mp c.1 j (List.mem_range.mpr (by unfold j; omega))
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at y
    rw [show i = r+j by unfold j; omega, get g j y.1, y.2]
    exact phase (by omega)
  · intro ne
    have y := c.2.resolve_left ne
    rw [get g _ y.1,phase (i := 14+r-(r+offset k)) (j := 14-(offset k:Int)) (by omega)]
    exact y.2


end Front
end Ruliology.CellularAutomata.Rule30ShortPair
