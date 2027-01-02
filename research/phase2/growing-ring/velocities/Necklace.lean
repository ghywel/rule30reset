import Sharp
import Recovery

/-! Reading a variable message and the elapsed time even after an unknown rotation. -/
namespace Rifts.Necklace
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30LightCone

/-- Sites 0..r are available for an edit. Sites 0..11 start the westward motion.
    Site r must be a change. The rest of the ring, of size n, is the wave at phase 2. -/
structure Packet (x : Row) (n r : Nat) : Prop where
  positive : 0 < n
  ring : ∀ j : Int, x (j+n) = x j
  intact : ∀ j : Int, r < j%n → x j = W (j+2)
  start : ∀ j : Int, 0 ≤ j → j < 12 → x j = Sharp.data 0 false false j
  stop : x r ≠ W (r+2 : Int)

private theorem separated {n r : Nat} {a b : Int} (pos : 0 < n)
    (lo : r < b-a) (hi : b-a+r < n) (ha : a%n ≤ r) (hb : b%n ≤ r) : False := by
  have m : b%n = (a%n+(b-a))%n := by
    conv => rhs; rw [Int.add_emod,Int.emod_emod,←Int.add_emod,show a+(b-a)=b by omega]
  have u := Int.emod_nonneg a (show (n:Int) ≠ 0 by omega)
  conv at m => rhs; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem aligned {v a b : Int} (eq : ∀ i : Fin 5,
    W (v+i.val+a) = W (v+i.val+b)) (j : Int) : W (j+a) = W (j+b) := by
  have unique : ∀ p q : Fin 31, (∀ i : Fin 5,
      W (p.val+(i.val:Int)) = W (q.val+(i.val:Int))) → p = q := by decide +kernel
  have h := unique ⟨((v+a)%31).toNat,by omega⟩ ⟨((v+b)%31).toNat,by omega⟩
    (by
      intro i
      apply Eq.trans _ ((eq i).trans _)
      all_goals unfold W; congr 2; dsimp; omega)
  have := congrArg Fin.val h
  dsimp at this
  unfold W
  congr 2; omega

variable {x y : Row} {n r t : Nat}

private theorem plain (p : Packet x n r) (j : Int) (lo : r+1 ≤ j) (hi : j < n) :
    x j = W (j+2) := p.intact j (by rw [Int.emod_eq_of_lt (by omega) hi]; omega)

private theorem clear (p : Packet x n r)
    (h : 17*t+46+13*(2*r+11) < 13*n) (j : Int)
    (lo : (r:Int)+1+t ≤ j) (hi : j ≤ (r:Int)+1+t+r+9) :
    evol x t j = W (j+2+17*t) :=
  shadow (a := (r:Int)+1) (b := n) (plain p) lo (by omega)

private theorem east (p : Packet x n r)
    (h : 17*t+46+13*(2*r+11) < 13*n) :
    evol x t (r+(t:Int)) ≠ W (r+(t:Int)+2+17*t) := by
  induction t with
  | zero => simpa [evol] using p.stop
  | succ t ih =>
    have h' : 17*t+46+13*(2*r+11) < 13*n := by omega
    let j := (r:Int)+1+t
    rw [show (r:Int)+↑(t+1) = j by unfold j; omega, evol,clear p h' j (by omega) (by omega),
        clear p h' (j+1) (by omega) (by omega),
        show j+2+17*↑(t+1)=j+2+17*t+17 by omega,←shift,
        show j+1+2+17*t=j+2+17*t+1 by omega]
    intro e
    apply ih h'
    rw [show (r:Int)+t=j-1 by unfold j; omega,show j-1+2+17*t=j+2+17*t-1 by omega]
    exact Bool.xor_left_inj.mp e

private theorem west (p : Packet x n r)
    (h : 17*t+46+13*(2*r+11) < 13*n) :
    ∃ j : Int, j ≤ 0 ∧ -13*j ≤ 4*(t:Int)+33 ∧ evol x t j ≠ W (j+2+17*t) := by
  let y : Row := fun j => if j < 0 then W (j+2) else x j
  have head : Sharp.Saw y 2 0 0 := by
    refine ⟨by decide,?_⟩
    intro j hj
    rw [Int.zero_add]
    by_cases a : j < 0
    · simp [y,a,Sharp.data,show Sharp.phaseAt 0=2 by decide]
    simp [y,a,p.start j (by omega) hj]
  obtain ⟨j,m,u,_,v⟩ := Sharp.path head t
  have le : Sharp.dropAt (Sharp.index m) ≤ 33 := by
    exact (show ∀ i : Sharp.State, Sharp.dropAt (Sharp.index i) ≤ 33 by decide +kernel) m
  refine ⟨j,by omega,by omega,?_⟩
  have eq : evol x t j = evol y t j := by
    apply evol_window
    intro i left _
    by_cases z : i < 0
    · simp only [y,z,ite_true]
      apply p.intact
      have same : i%n=(i+n)%n := by rw [Int.add_emod]; simp
      rw [same, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    simp [y,z]
  rw [eq,show j+2+17*(t:Int) = j+(2+17*t) by omega]
  exact (Sharp.wrong u).2

private theorem residue (q : Packet y n r) {b a : Int} (d : y (a+b) ≠ W (a+(b+2))) :
    (a+b)%n ≤ r := by
  by_cases v : (a+b)%n ≤ r
  · exact v
  apply False.elim; apply d; rw [q.intact _ (by omega), Int.add_assoc]

/-- The phase is readable from the common clean region, regardless of rotation. -/
private theorem match_phase (p : Packet x n r) (q : Packet y n r) (b : Int)
    (h : 17*t+46+13*(2*r+11) < 13*n)
    (e : ∀ j : Int, evol x t j = y (j+b)) (j : Int) :
    W (j+2+17*t) = W (j+(b+2)) := by
  let v := (r:Int)+1+t
  have good (z : Int) (lo : v ≤ z) (hi : z ≤ v+r+5)
      (ok : ∀ i : Fin 5, r < (z+i.val+b)%n) : W (j+2+17*t) = W (j+(b+2)) := by
    rw [Int.add_assoc]
    apply aligned (v := z)
    intro i
    rw [←Int.add_assoc (z+↑i.val),←clear p h _ (by unfold v at *; omega)
      (by unfold v at *; omega),e,q.intact _ (ok i),Int.add_assoc (z+↑i.val)]
  by_cases z : ∃ i : Fin 5, (v+i.val+b)%n ≤ r
  · obtain ⟨i,bad⟩ := z
    apply good (v+r+5) (by omega) (by omega)
    intro u
    exact Int.lt_of_not_ge (fun other => separated q.positive (by omega) (by omega) bad other)
  · apply good v (by omega) (by omega)
    intro u; exact Int.lt_of_not_ge (fun bad => z ⟨u,bad⟩)

private theorem no_return (p : Packet x n r) (q : Packet y n r) (b : Int)
    (h : 17*t+46+13*(2*r+11) < 13*n)
    (e : ∀ j : Int, evol x t j = y (j+b)) : t = 0 ∧ b%n = 0 := by
  have same := match_phase p q b h e
  have g := east p h
  rw [e,same] at g
  have endpos := residue q g
  obtain ⟨j,a,c,w⟩ := west p h
  rw [e,same] at w
  have startpos := residue q w
  have d : r+(t:Int)+b-(j+b) ≤ r :=
    Int.le_of_not_gt (fun hh => separated q.positive hh (by omega) startpos endpos)
  have jt : j = 0 := by omega
  have z : t = 0 := by omega
  rw [jt, Int.zero_add] at startpos
  rw [z,Int.natCast_zero,Int.add_zero,Int.add_emod,Int.emod_eq_of_lt
    (show 0 ≤ (r:Int) by omega) (by omega)] at endpos
  have := Int.emod_nonneg b (show (n:Int) ≠ 0 by omega)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at endpos
  exact ⟨z,by omega⟩

private theorem plus (x : Row) (a u : Nat) :
    evol x (a+u) = evol (evol x a) u := by
  induction u with
  | zero => rfl
  | succ u ih => funext i; rw [Nat.add_succ,evol,ih]; rfl

private theorem rotate (x : Row) (b : Int) (u : Nat) (j : Int) :
    evol (fun i => x (i+b)) u j = evol x u (j+b) := by
  induction u generalizing j with
  | zero => rfl
  | succ u ih =>
    rw [evol,evol,ih,ih,ih,show j-1+b=j+b-1 by omega,show j+1+b=j+b+1 by omega]

/-- Distinct times, messages and rotations give distinct rows. Use t ≥ u by symmetry. -/
theorem distinguish (p : Packet x n r) (q : Packet y n r) (b : Int)
    (len : 12 ≤ r) (h : 17*t+46+13*(2*r+11) < 13*n)
    {u : Nat} (le : u ≤ t) (e : ∀ j : Int, evol x t j = evol y u (j+b)) :
    t = u ∧ b%n = 0 ∧ x = y := by
  have eq : (fun i => y (i+b)) = evol x (t-u) := by
    have per : ∀ j : Int, y (j+n+b) = y (j+b) := by
      intro j; rw [show j+n+b=j+b+n by omega,q.ring]
    apply recover_ring (n := n) (a := (r:Int)+1-b) (s := b+2)
      (H := n-r-1) (t := u) q.positive per
    · intro j l g
      rw [plain q _ (by omega) (by omega),Int.add_assoc]
    · omega
    · funext j; rw [rotate,←plus, Nat.sub_add_cancel le,e]
  obtain ⟨a,z⟩ := no_return (t := t-u) p q b (by omega) (fun j => congrFun eq.symm j)
  refine ⟨by omega,z,?_⟩
  rw [a] at eq
  have move (c : Nat) (j : Int) : y (j+c*n) = y j := by
    induction c with
    | zero => simp
    | succ c ih => rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc,q.ring,ih]
  funext j
  have w : y (j+b) = x j := congrFun eq j
  have k : b = b/n*n := by
    have m := Int.emod_add_mul_ediv b (n:Int)
    rw [z,Int.zero_add,Int.mul_comm] at m
    exact m.symm
  rw [←w]
  by_cases h : 0 ≤ b/n
  · rw [←move (b/n).toNat j,Int.toNat_of_nonneg h,←k]
  · have m := move (-(b/n)).toNat (j+b)
    rw [Int.toNat_of_nonneg (by omega),Int.neg_mul,show j+b+-(b/n*(n:Int))=j by omega] at m
    exact m.symm

end Rifts.Necklace
