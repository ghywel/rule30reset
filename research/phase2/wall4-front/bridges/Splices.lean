import RealBits
import Ruliology.CellularAutomata.Rule30Diagonals

/-!
Compare two finite starting rows differing at the western tip.
For each bounded window size, the exact local projections admit arbitrarily
many independently choosable sites at an arithmetic progression of ages.
This includes one hidden initial colour and any prescribed lag on the singleton.
-/

namespace PhaseTwo.Splices
open Ruliology.CellularAutomata Rule30Jen
open RealBits (evol)

abbrev Row := Int → Bool

def Right (x : Row) (r : Int) := ∀ j, r < j → x j = false
def Left (x : Row) (l : Int) := ∀ j, j < l → x j = false
def lane (x : Row) (r : Int) (t : Nat) (j : Int) := evol x t (r + t - j)

private theorem insideR {x : Row} {r : Int} (h : Right x r) (t : Nat) :
    Right (evol x t) (r+t) := by
  induction t with
  | zero => simpa [evol] using h
  | succ t ih =>
    intro j lo
    simp only [evol,RealBits.step,ih (j-1) (by omega),ih j (by omega),ih (j+1) (by omega)]
    rfl

private theorem insideL {x : Row} {l : Int} (h : Left x l) (t : Nat) :
    Left (evol x t) (l-t) ∧ evol x t (l-t) = x l := by
  induction t with
  | zero => simp [h,evol]
  | succ t ih =>
    constructor
    · intro j lo
      simp only [evol,RealBits.step,ih.1 (j-1) (by omega),ih.1 j (by omega),ih.1 (j+1) (by omega)]
      rfl
    · simp only [evol,RealBits.step,ih.1 (l-((t+1:Nat):Int)-1) (by omega),
        ih.1 (l-((t+1:Nat):Int)) (by omega),show l-((t+1:Nat):Int)+1=l-t by omega,ih.2]
      cases x l <;> rfl

private theorem move (x : Row) (r j : Int) (t : Nat) :
    lane x r (t+1) j = xor (lane x r t j) (lane x r t (j-1) || lane x r t (j-2)) := by
  simp only [lane,evol,RealBits.step,RealBits.rule]
  rw [show r+((t+1:Nat):Int)-j-1=r+t-j by omega,
    show r+((t+1:Nat):Int)-j=r+t-(j-1) by omega,show r+t-(j-1)+1=r+t-(j-2) by omega]

private theorem back {x : Row} {r : Int} (h : Right x r) (k : Nat) :
    ∀ j : Int, j ≤ k → ∀ t, lane x r (t+2^k) j = lane x r t j := by
  induction k with
  | zero =>
    intro j le t
    rw [Nat.pow_zero,move]
    unfold lane
    rw [insideR h t (r+t-(j-1)) (by omega),insideR h t (r+t-(j-2)) (by omega)]
    simp
  | succ k ih =>
    intro j le t
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Rule30Diagonals.xor_accum_periodic (x:=fun v => lane x r v j)
      (g:=fun v => lane x r v (j-1) || lane x r v (j-2)) (move x r j)
      (fun v => by rw [ih (j-1) (by omega),ih (j-2) (by omega)]) t

/-- Each interval of width w+1 is allowed by the exact projection
of the two complete candidates onto that very interval. -/
def Local (w : Nat) (u v z : Row) :=
  ∀ s : Int, (∀ j, s ≤ j → j ≤ s+w → z j = u j) ∨
    (∀ j, s ≤ j → j ≤ s+w → z j = v j)

/-- Every assignment to n designated places extends to a locally accepted row. -/
def Free (w n : Nat) (u v : Row) (d : Nat → Int) :=
  ∀ f : Nat → Bool, ∃ z : Row, Local w u v z ∧ ∀ i, i<n → z (d i) = f i

private theorem splice {w : Nat} {u v a b z : Row} (e : Int) (loc : Local w u v z)
    (au : ∀ j, j ≤ e+w → a j = u j) (bv : ∀ j, j ≤ e+w → b j = v j)
    (same : ∀ j, e < j → j ≤ e+w → u j = v j) (choice : Bool) :
    Local w a b (fun j => if j≤e then z j else if choice then a j else b j) := by
  intro s
  by_cases l : s≤e
  · have common (j : Int) (lo : s≤j) (hi : j≤s+w) (r : ¬j≤e) :
        a j = b j := by rw [au _ (by omega),bv _ (by omega),same _ (by omega) (by omega)]
    rcases loc s with h|h
    · left
      intro j lo hi
      dsimp only
      split
      · exact (h j lo hi).trans (au j (by omega)).symm
      · rw [common j lo hi (by omega)]; simp
    · right
      intro j lo hi
      dsimp only
      split
      · exact (h j lo hi).trans (bv j (by omega)).symm
      · rw [common j lo hi (by omega)]; simp
  · cases choice
    · right; intro j lo hi; simp [show ¬j≤e by omega]
    · left; intro j lo hi; simp [show ¬j≤e by omega]

private def endAt (l r : Int) (t : Nat) : Int := r-l+2*(t:Int)

private theorem shift {x : Row} {r : Int} (h : Right x r) (k t q : Nat)
    (j : Int) (le : j ≤ k) :
    lane x r (t+q*2^k) j = lane x r t j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,back h k j le,ih]

private theorem transport {x y : Row} {l r : Int} (xl : Left x l) (yl : Left y l)
    (xr : Right x r) (yr : Right y r) {t w n k : Nat} {d : Nat → Int}
    (cap : ∀ i, i<n → d i ≤ endAt l r t)
    (pack : Free w n (lane x r t) (lane y r t) d)
    (size : endAt l r t+w ≤ k) (q : Nat) (choice : Bool) (f : Nat → Bool) :
    ∃ z : Row, Local w (lane x r (t+q*2^k)) (lane y r (t+q*2^k)) z ∧
      (∀ i, i<n → z (d i)=f i) ∧
      ∀ j, endAt l r t < j →
        z j = if choice then lane x r (t+q*2^k) j else lane y r (t+q*2^k) j := by
  obtain ⟨z,loc,values⟩ := pack f
  refine ⟨_,splice (endAt l r t) loc (fun j h => shift xr k t q j (by omega))
    (fun j h => shift yr k t q j (by omega)) ?_ choice,?_,?_⟩
  · intro j lo hi
    unfold lane
    unfold endAt at lo
    rw [(insideL xl t).1 _ (by omega),(insideL yl t).1 _ (by omega)]
  · intro i hi
    simp [cap i hi,values i hi]
  · intro j lo
    simp [show ¬j≤endAt l r t by omega]

private theorem extend {x y : Row} {l r : Int} (xl : Left x l) (yl : Left y l)
    (xr : Right x r) (yr : Right y r) (tip : x l ≠ y l)
    (a M w n : Nat) (pos : 0<M) :
    ∃ (b : Nat) (d : Nat → Int),
      (∀ i, i<n → d i ≤ endAt l r (a+b*M)) ∧
      Free w n (lane x r (a+b*M)) (lane y r (a+b*M)) d := by
  induction n with
  | zero =>
    refine ⟨0,fun _ => 0,fun i hi => by omega,?_⟩
    exact fun _ => ⟨_,fun _ => Or.inl (fun _ _ _ => rfl),fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b,d,cap,pack⟩ := ih
    let t := a+b*M
    let k := (endAt l r t + w).toNat
    let t' := t+M*2^k
    have inc : t<t' := Nat.lt_add_of_pos_right (Nat.mul_pos pos (by exact Nat.pow_pos (by decide)))
    have more : endAt l r t < endAt l r t' := by unfold endAt; omega
    have value (z : Row) (hz : Left z l) : lane z r t' (endAt l r t') = z l := by
      unfold lane endAt
      rw [show r+(t':Int)-(r-l+2*(t':Int))=l-t' by omega]
      exact (insideL hz t').2
    refine ⟨b+2^k,fun i => if i=n then endAt l r t' else d i,?_⟩
    rw [show a+(b+2^k)*M=t' by rw [Nat.add_mul,Nat.mul_comm (2^k),← Nat.add_assoc]]
    constructor
    · intro i hi
      dsimp only
      split
      · exact Int.le_refl _
      · exact Int.le_trans (cap i (by omega)) (Int.le_of_lt more)
    · intro f
      have size : endAt l r t + w ≤ k := by dsimp [k]; omega
      obtain ⟨z,loc,prior,last⟩ :=
        transport xl yl xr yr cap pack size M (f n == x l) f
      refine ⟨z,loc,fun i hi => ?_⟩
      dsimp only
      split
      · rename_i eq
        subst i
        rw [last _ more]
        change (if (f n == x l) then lane x r t' (endAt l r t') else
          lane y r t' (endAt l r t')) = f n
        rw [value x xl,value y yl]
        revert tip
        cases f n <;> cases x l <;> cases y l <;> decide
      · exact prior i (by omega)

/-- Starting inside any prescribed arithmetic progression, a whole
subprogression admits n independent choices under all local projections. -/
theorem separated {x y : Row} {l r : Int} (xl : Left x l) (yl : Left y l)
    (xr : Right x r) (yr : Right y r) (tip : x l ≠ y l)
    (a M w n : Nat) (pos : 0<M) :
    ∃ (b k : Nat) (d : Nat → Int), ∀ q : Nat,
      Free w n (lane x r (a+(b+q*2^k)*M)) (lane y r (a+(b+q*2^k)*M)) d := by
  obtain ⟨b,d,cap,pack⟩ := extend xl yl xr yr tip a M w n pos
  let k := (endAt l r (a+b*M)+w).toNat
  refine ⟨b,k,d,fun q f => ?_⟩
  have size : endAt l r (a+b*M)+w ≤ k := by dsimp [k]; omega
  obtain ⟨z,loc,values,_⟩ := transport xl yl xr yr cap pack size (q*M) false f
  rw [Nat.add_mul,Nat.mul_right_comm q (2^k) M,← Nat.add_assoc]
  exact ⟨z,loc,values⟩

private theorem advance (s t : Nat) : evol (cell s) t = cell (s+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [evol,ih,← Nat.add_assoc]
    rfl

/-- Actual singleton rows at any fixed positive lag, in the same frame.
Index j is j sites west of the right edge of the later row. -/
theorem lag (p a M w n : Nat) (hp : 0<p) (hm : 0<M) :
    ∃ (b k : Nat) (d : Nat → Int), ∀ q : Nat,
      let t := a+(b+q*2^k)*M
      Free w n (fun j => cell (p+t) ((p:Int)+t-j)) (fun j => cell t ((p:Int)+t-j)) d := by
  have xl : Left (cell p) (-(p:Int)) := cell_eq_false_of_lt p
  have yl : Left (cell 0) (-(p:Int)) := fun j h => cell_eq_false_of_lt 0 j (by omega)
  have xr : Right (cell p) p := Rule30Diagonals.cell_eq_false_of_gt p
  have yr : Right (cell 0) p := fun j h => Rule30Diagonals.cell_eq_false_of_gt 0 j (by omega)
  have tip : cell p (-(p:Int)) ≠ cell 0 (-(p:Int)) := by
    rw [cell_left_edge,cell_eq_false_of_lt 0 _ (by omega)]; decide
  simpa only [show ∀ (p r t : Nat), lane (cell p) r t = fun j => cell (p+t) ((r:Int)+t-j) by
      intro p r t; funext j; rw [lane,advance], Nat.zero_add] using separated xl yl xr yr tip a M w n hm

end PhaseTwo.Splices
