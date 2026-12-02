import Ruliology.CellularAutomata.Rule30EtherEdgeZero
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30Prize

/-! A nonconstant target for the singleton. The 109-state ether wall and the
conditional singleton exclusion are from Rule30Ether. Its whole-line invariant
is Rule30EtherEdgeZero.trap_two_sided. A finite western match gives enough
clock ticks to synchronize any candidate period with the reference ether. -/
namespace EtherReturn
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30Prize
open Rule30Ether Rule30EtherEdgeZero

/-- Western match of depth N, followed on the right of a B3 site by one of
the actual 13-cell wall states. All sites further east are free. -/
structure Entry (a N j s k : Nat) : Prop where
  b3 : (j+k)%7=2
  ether : ∀ i : Int, -(N:Int)≤i → i≤(k:Int) → cell a i=etherZ j i s
  wall : (s%4,rowOf trueRight a k 13) ∈ wallStates

private theorem eq_at_nat (j p s : Nat) : etherZ j p s=ether (j+p) s :=
  etherZ_eq_ether (by omega) (by omega)

/-- Finite version of the whole-line wall invariant at the named column. -/
theorem trace_prefix {a N j s k : Nat} (h : Entry a N j s k) (u : Nat) (hu : u≤N) :
    cell (a+u) 0 = ether j (u+s) := by
  let y (i : Int) := if i < -(N:Int) then etherZ j i s else cell a i
  have agree (t : Nat) (i : Int) (hi : -(N:Int)+(t:Int)≤i) :
      cell (a+t) i=evol y t i := by
    induction t generalizing i with
    | zero => change cell a i=y i; exact (ite_eq_right (by omega)).symm
    | succ t ih =>
      rw [←Nat.add_assoc]
      change rule (cell (a+t) (i-1)) (cell (a+t) i) (cell (a+t) (i+1)) =
        rule (evol y t (i-1)) (evol y t i) (evol y t (i+1))
      rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  have left (i : Int) (hi : i≤(k:Int)) : evol y 0 i=etherZ j i (0+s) := by
    change y i=_
    simp only [Nat.zero_add,y]
    split
    · rfl
    · exact h.ether i (by omega) hi
  have wallEq : rowZ (evol y) 0 k 13=rowOf trueRight a k 13 := by
    apply seg_congr
    intro i _
    change y ((k:Int)+(i:Int)+1)=cell a ((k+i+1:Nat):Int)
    simp only [y,ite_eq_right (show ¬(k:Int)+(i:Int)+1 < -(N:Int) by omega)]
    congr 1
  have kept := trap_two_sided (G:=evol y) (fun _ _ => rfl) j k s 0 (by have := h.b3; omega) left
    (by simpa only [Nat.zero_add,wallEq] using h.wall) u
  rw [agree u 0 (by omega)]
  simpa only [Nat.zero_add,show (0:Int)=((0:Nat):Int) by rfl,eq_at_nat,Nat.add_zero] using
    kept.1 0 (by omega)

/-- Extra letters needed to synchronize an unknown P-clock with a four-clock.
This is 4-gcd(P,4). -/
def extra (P : Nat) : Nat := if P%4=0 then 0 else if P%4=2 then 2 else 3

private theorem four_phases : ∀ (j : Fin 7) (s d : Fin 4),
    (∀ r : Fin 4, r.val < extra d.val →
      ether j.val (r.val+d.val+s.val)=ether j.val (r.val+s.val)) →
    ∀ r : Fin 4, ether j.val (r.val+d.val+s.val)=ether j.val (r.val+s.val) := by decide

private theorem lock_phase {a N j s k P : Nat} (h : Entry a N j s k) (hP : 0<P)
    (enough : P+extra P≤N+1) (p : ∀ t, a≤t → cell (t+P) 0=cell t 0) :
    ∀ u, cell (a+u) 0=ether j (u+s) := by
  have sample (r : Nat) (small : r<extra P) : ether j (r+P+s)=ether j (r+s) := by
    have x := trace_prefix h r (by omega)
    have y := trace_prefix h (r+P) (by omega)
    have q := p (a+r) (by omega)
    rw [Nat.add_assoc,y,x] at q
    exact q
  have phase (v : Nat) : ether j (v+P+s)=ether j (v+s) := by
    apply (ether_congr (j':=j%7) (φ':=v%4+P%4+s%4) (by omega) (by omega)).trans
    apply Eq.trans _ (ether_congr (j:=j%7) (φ:=v%4+s%4) (by omega) (by omega))
    apply four_phases ⟨j%7,by omega⟩ ⟨s%4,by omega⟩ ⟨P%4,by omega⟩ _ ⟨v%4,by omega⟩
    intro r hr
    have less : r.val<extra P := by simpa [extra] using hr
    change ether (j%7) (r.val+P%4+s%4)=ether (j%7) (r.val+s%4)
    exact (ether_congr (j':=j) (φ':=r.val+P+s) (by omega) (by omega)).trans
      ((sample r.val less).trans (ether_congr (by omega) (by omega)))
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases short : u≤N
    · exact trace_prefix h u short
    · let v := u-P
      have vu : v+P=u := by dsimp [v]; omega
      have q := p (a+v) (by omega)
      rw [Nat.add_assoc,vu] at q
      rw [q,ih v (by dsimp [v]; omega),←phase v,vu]

/-- The sampled prefix has N+1 letters. The target phase determines a whole
P-periodic tail as soon as P plus the synchronization allowance fits. -/
theorem excludes_period_clock_budget {a N j s k P T : Nat} (h : Entry a N j s k) (hP : 0<P)
    (enough : P+extra P≤N+1) (late : T≤a) :
    ¬ (∀ t, T≤t → cell (t+P) 0=cell t 0) := by
  intro p
  have clock := lock_phase h hP enough (fun t ht => p t (by omega))
  apply ether_wall_trap a a j s k h.b3
  · intro t ht
    simpa only [show a+(t-a)=t by omega] using clock (t-a)
  · exact Nat.le_refl _
  · intro i _ hi
    simpa only [Nat.sub_self,Nat.zero_add,eq_at_nat] using h.ether i (by omega) (by omega)
  · simpa only [Nat.sub_self,Nat.zero_add] using h.wall

/-- A phase-independent western reach. -/
theorem excludes_period {a N j s k P T : Nat} (h : Entry a N j s k) (hP : 0<P)
    (enough : P+2≤N) (late : T≤a) :
    ¬ (∀ t, T≤t → cell (t+P) 0=cell t 0) :=
  excludes_period_clock_budget h hP (by unfold extra; split <;> (try split) <;> omega) late

/-- The phase and B3 site may be chosen separately at each witness. -/
theorem problem1_of_entries (entries : ∀ T N : Nat, ∃ a j s k, T≤a ∧ Entry a N j s k) :
    Problem1 := by
  rintro ⟨T,P,hP,p⟩
  obtain ⟨a,j,s,k,late,e⟩ := entries T (P+2)
  exact excludes_period e hP (Nat.le_refl _) late p

/-- Every seven ether sites contain a black. A singleton cannot match the
western end of the reference before its left light front reaches it. -/
theorem entry_age {a N j s k : Nat} (e : Entry a N j s k) : N≤a+6 := by
  have black : ∀ b : Fin 7, ∀ q : Fin 4, ∃ d : Fin 7, ether (b.val+d.val) q.val=true := by decide
  let b := (((j:Int)-(N:Int))%7).toNat
  obtain ⟨d,hit⟩ := black ⟨b,by dsimp [b]; omega⟩ ⟨s%4,by omega⟩
  change ether (b+d.val) (s%4)=true at hit
  apply Classical.byContradiction
  intro h
  have eq := e.ether (-(N:Int)+(d.val:Int)) (by omega) (by omega)
  have read := etherZ_eq_ether (c:=(j:Int)) (x:=-(N:Int)+(d.val:Int)) (φ:=s)
    (j:=b+d.val) (ψ:=s%4) (by dsimp [b]; omega) (by omega)
  rw [read,hit,cell_eq_false_of_lt _ _ (by omega)] at eq
  contradiction

/-- Unbounded western depth alone makes these singleton matches cofinal. -/
theorem problem1_of_unbounded_entries (entries : ∀ N : Nat, ∃ a j s k, Entry a N j s k) : Problem1 := by
  apply problem1_of_entries
  intro T N
  obtain ⟨a,j,s,k,e⟩ := entries (T+N+6)
  have late := entry_age e
  exact ⟨a,j,s,k,by omega,e.b3,fun i lo hi => e.ether i (by omega) hi,e.wall⟩

private theorem sparse_row (i : Int) : etherZ 2 i 0 = decide (i%7=0) := by
  have value : ∀ u : Fin 7, ether u.val 0=decide (u.val=2) := by decide
  unfold etherZ
  rw [value ⟨_,by omega⟩]
  change decide (((i+2)%7).toNat=2)=decide (i%7=0)
  congr 1
  apply propext
  omega

/-- A single concrete family. The west is black every seventh site ending at
zero. The 13 eastern cells are ws0 (black at +2 and +8 only). -/
theorem problem1_of_seven_spaced (entries : ∀ N : Nat, ∃ a,
    (∀ i : Int, -(N:Int)≤i → i≤0 → cell a i=decide (i%7=0)) ∧
    rowOf trueRight a 0 13=ws0) : Problem1 := by
  apply problem1_of_unbounded_entries
  intro N
  obtain ⟨a,left,wall⟩ := entries N
  refine ⟨a,2,0,0,by decide,fun i lo hi => (left i lo hi).trans (sparse_row i).symm,?_⟩
  rw [wall]
  exact ws0_mem

end EtherReturn
