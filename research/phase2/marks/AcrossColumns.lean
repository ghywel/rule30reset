import Ruliology.CellularAutomata.Rule30MarkedGaps
import Ruliology.CellularAutomata.Rule30DiagonalWords

/-! Lowry's mark at a named site, read along one capped gap on one row.
The diagonal triangle theorem used below is Cappallo's. -/
namespace MarksAcrossColumns
open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30DiagonalWords

def Gap (x : Int → Bool) (s : Nat) (j : Int) (l : Nat) : Prop :=
  evol x s (j-l-1)=true ∧ ∀ q : Int, j-l≤q → q<j → evol x s q=false

def MarkAt (x : Int → Bool) (s : Nat) (j : Int) (l : Nat) : Prop :=
  Gap x s j l ∧ evol x (s+l) j=true

theorem at_zero (s l : Nat) : MarkAt seed s 0 l ↔ Rule30MarkedGaps.Mark s l := by
  simp only [MarkAt, Gap, Rule30MarkedGaps.Mark, evol_seed, Int.zero_sub]
  exact ⟨fun ⟨⟨b,w⟩,h⟩ => ⟨w,b,h⟩,fun ⟨w,b,h⟩ => ⟨⟨b,w⟩,h⟩⟩

open Rule30DrivenLeft Rule30MarkedGaps

private theorem driven_at (x : Int → Bool) (s : Nat) (j : Int) (d : Nat) (q : Int) (hq : q≤0) :
    L (fun u => evol x (s+u) j) (fun p => evol x s (j+p)) d q = evol x (s+d) (j+q) := by
  by_cases z : q=0
  · subst q; simp [L_col0]
  · induction d generalizing q with
    | zero => rw [L_zero (by omega), Nat.add_zero]
    | succ d ih =>
      rw [L_succ (by omega)]
      change rule _ _ _ = rule (evol x (s+d) (j+q-1)) (evol x (s+d) (j+q)) (evol x (s+d) (j+q+1))
      have recur (p : Int) (hp : p≤0) :
          L (fun u => evol x (s+u) j) (fun p => evol x s (j+p)) d p=evol x (s+d) (j+p) := by
        by_cases zero : p=0
        · subst p; simp [L_col0]
        · exact ih _ hp zero
      rw [recur (q-1) (by omega),recur q hq,recur (q+1) (by omega),
        show j+(q-1)=j+q-1 by omega, show j+(q+1)=j+q+1 by omega]

/-- Lowry's first-failure certificate translated to any observing column
and any full-line initial configuration. -/
theorem first_failure_at {x : Int → Bool} {s l : Nat} {j : Int} (m : MarkAt x s j l) :
    FirstFailure (fun u => evol x (s+u) j) l := by
  let c := fun u => evol x (s+u) j
  let row := fun p => evol x s (j+p)
  have black (k : Nat) (on : c k=true) : L c row k (-1) = !(c (k+1)) := by
    rw [driven_at x s j k (-1) (by decide)]
    change evol x (s+k) (j+(-1)) = !rule (evol x (s+k) (j-1)) (c k) (evol x (s+k) (j+1))
    rw [on,show j+(-1)=j-1 by omega]
    cases evol x (s+k) (j-1) <;> rfl
  have h := permutive_aux (c:=c) (s:=row) (s':=fun _ => false) (k:=l)
    (fun p lo hi => m.1.2 (j+p) (by omega) (by omega))
    (by dsimp [row]; rw [show j + -((l:Int)+1)=j-l-1 by omega]; exact m.1.1)
  refine ⟨⟨m.2,?_⟩,?_⟩
  · have diff := (h l (by omega)).2
    rw [show -((l+1-l:Nat):Int) = -1 by omega,black l m.2] at diff
    change L c (fun _ => false) l (-1) ≠ !(c (l+1))
    intro eq
    rw [eq] at diff
    cases c (l+1) <;> simp_all
  · intro k hk fail
    have eq := (h k (by omega)).1 (-1) (by omega) (by decide)
    exact fail.2 (eq.symm.trans (black k fail.1))

private theorem step (x : Int → Bool) (a : Nat) (j : Int) :
    evol x (a+1) (j+1)=xor (evol x a j) (evol x a (j+1) || evol x a (j+2)) := by
  simp [evol, rule, show j+1+1=j+2 by omega]

/-- A right-going diagonal keeps its initial colour for k further steps iff
the 2k cells immediately to its east are white on its starting row. -/
theorem constant_diagonal (x : Int → Bool) (a : Nat) (j : Int) (k : Nat) :
    (∀ d : Nat, d≤k → evol x (a+d) (j+d)=evol x a j) ↔
    ∀ u : Nat, 1≤u → u≤2*k → evol x a (j+u)=false := by
  constructor
  · intro same u pos fits
    have steady (t : Nat) (ht : t+1<k+1) :
        diag x (j-a) (a+(t+1))=diag x (j-a) (a+t) := by
      unfold diag
      rw [show j-(a:Int)+((a+(t+1):Nat):Int)=j+((t+1:Nat):Int) by omega,
          show j-(a:Int)+((a+t:Nat):Int)=j+(t:Int) by omega]
      exact (same _ (by omega)).trans (same _ (by omega)).symm
    have w := diag_run_white x (j-a) a (k+1) steady u 0 pos (by omega)
    simpa using w
  · induction k generalizing a j with
    | zero => intro _ d hd; obtain rfl := Nat.eq_zero_of_le_zero hd; simp
    | succ k ih =>
      intro w d hd
      have next : evol x (a+1) (j+1)=evol x a j := by
        have w1 : evol x a (j+1)=false := w 1 (by decide) (by omega)
        have w2 : evol x a (j+2)=false := w 2 (by decide) (by omega)
        rw [step,w1,w2]
        simp
      have inner (u : Nat) (lo : 1≤u) (hi : u≤2*k) : evol x (a+1) (j+1+u)=false := by
        rw [show j+1+(u:Int)=j+u+1 by omega,step,w u lo (by omega),
          show j+(u:Int)+1=j+((u+1:Nat):Int) by omega,w (u+1) (by omega) (by omega),
          show j+(u:Int)+2=j+((u+2:Nat):Int) by omega,w (u+2) (by omega) (by omega)]
        decide
      cases d with
      | zero => simp
      | succ d =>
        have v := (ih (a+1) (j+1) inner d (by omega)).trans next
        simpa only [show a+1+d=a+(d+1) by omega,
          show j+1+(d:Int)=j+((d+1:Nat):Int) by omega] using v

/-- All candidate marks use the same starting row and western black cap.
To extend k columns, the gap must extend on that row and a second white
interval of length 2k must begin just east of the first black arrival. -/
theorem chain_iff {x : Int → Bool} {s l : Nat} {j : Int} (first : MarkAt x s j l) (k : Nat) :
    (∀ d : Nat, d≤k → MarkAt x s (j+d) (l+d)) ↔
    (∀ d : Nat, d<k → evol x s (j+d)=false) ∧
    (∀ u : Nat, 1≤u → u≤2*k → evol x (s+l) (j+u)=false) := by
  constructor
  · intro chain
    refine ⟨fun d hd => (chain k (by omega)).1.2 (j+d) (by omega) (by omega), ?_⟩
    apply (constant_diagonal x (s+l) j k).mp
    intro d hd
    rw [first.2,Nat.add_assoc]
    exact (chain d hd).2
  · rintro ⟨base,white⟩ d hd
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [show j+(d:Int)-((l+d:Nat):Int)-1=j-l-1 by omega]
      exact first.1.1
    · intro q lo hi
      by_cases before : q<j
      · exact first.1.2 q (by omega) before
      · have atQ := base (q-j).toNat (by omega)
        simpa only [show j+((q-j).toNat:Int)=q by omega] using atQ
    · rw [←Nat.add_assoc,(constant_diagonal x (s+l) j k).mpr white d hd,first.2]

/-- A row 1 0^w 1 forces its first black arrival for the common left cap at
width ceil(w/2). All shorter candidates on that diagonal arrive white. -/
theorem first_mark_in_gap {x : Int → Bool} {s w : Nat} {b : Int} (pos : 0<w)
    (cap : evol x s b=true) (right : evol x s (b+w+1)=true)
    (gap : ∀ q : Int, b<q → q≤b+w → evol x s q=false) :
    let h := (w+1)/2
    MarkAt x s (b+1+h) h ∧
      ∀ d : Nat, d<h → evol x (s+d) (b+1+d)=false := by
  dsimp only
  let h := (w+1)/2
  change MarkAt x s (b+1+h) h ∧ ∀ d : Nat, d<h → evol x (s+d) (b+1+d)=false
  have start : evol x s (b+1)=false := gap _ (by omega) (by omega)
  have early (d : Nat) (hd : d<h) : evol x (s+d) (b+1+d)=false := by
    have eq := (constant_diagonal x s (b+1) d).mpr
      (fun u lo hi => gap _ (by omega) (by dsimp [h] at hd; omega)) d (by omega)
    exact eq.trans start
  refine ⟨⟨⟨?_,?_⟩,?_⟩,early⟩
  · simpa only [show b+1+(h:Int)-h-1=b by omega] using cap
  · intro q lo hi; apply gap q (by omega) (by dsimp [h] at *; omega)
  · by_cases on : evol x (s+h) (b+1+h)=true
    · exact on
    have off := Bool.eq_false_iff.mpr on
    have same (d : Nat) (hd : d≤h) : evol x (s+d) (b+1+d)=evol x s (b+1) := by
      rw [start]
      rcases Nat.lt_or_ge d h with lt | ge
      · exact early d lt
      · simpa only [show d=h by omega] using off
    have bad := (constant_diagonal x s (b+1) h).mp same w pos (by dsimp [h]; omega)
    rw [show b+1+(w:Int)=b+w+1 by omega,right] at bad
    contradiction

private theorem white_cone (x : Int → Bool) (a : Nat) (d : Nat) (j : Int)
    (w : ∀ q : Int, j-d≤q → q≤j+d → evol x a q=false) : evol x (a+d) j=false := by
  induction d generalizing j with
  | zero => simpa using w j (by omega) (by omega)
  | succ d ih =>
    change rule (evol x (a+d) (j-1)) (evol x (a+d) j) (evol x (a+d) (j+1))=false
    rw [ih (j-1) (fun q lo hi => w q (by omega) (by omega)),
      ih j (fun q lo hi => w q (by omega) (by omega)),
      ih (j+1) (fun q lo hi => w q (by omega) (by omega))]
    rfl

/-- A chain of k consecutive hops from -k to zero leaves the centre
white on the first k arrival rows. Its last arrival is black at zero. -/
theorem centre_crossing {x : Int → Bool} {s l k : Nat}
    (chain : ∀ d : Nat, d≤k → MarkAt x s (-(k:Int)+d) (l+d)) :
    (∀ d : Nat, d<k → evol x (s+l+d) 0=false) ∧ evol x (s+l+k) 0=true := by
  have first : MarkAt x s (-(k:Int)) l := by simpa using chain 0 (by omega)
  have white := ((chain_iff first k).mp chain).2
  refine ⟨?_,?_⟩
  · intro d hd
    apply white_cone
    intro q lo hi
    have c := white (q+k).toNat (by omega) (by omega)
    simpa only [show -(k:Int)+((q+k).toNat:Int)=q by omega] using c
  · have last := (chain k (by omega)).2
    simpa only [Nat.add_assoc,show -(k:Int)+k=0 by omega] using last

end MarksAcrossColumns
