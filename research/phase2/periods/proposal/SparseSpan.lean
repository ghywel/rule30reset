module

public import Ruliology.CellularAutomata.Rule30FivePairRelay
import all Ruliology.CellularAutomata.Rule30FivePairRelay
public import Ruliology.CellularAutomata.Rule30WallPotential

/-!
# Sparse white dates in an eventual period

Look back from a white date v where the eastern neighbour differs one
period later. With d dates from an earlier white through v (excluding
the earlier white), the moving wall bounds the black run just before
that white. For four whites this leaves only 21 possible initial gaps.
The bounds apply to every column of every row with a leftmost black cell.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseSpan
open Rule30Realization Rule30Jen Rule30FastImage Rule30StripCertificates
open Rule30PulseRelay Rule30FivePairRelay

/-- Bound on the length of a segment ending at the chosen mismatch.
The argument counts white dates, including the mismatch itself. -/
def limit : Nat → Nat
  | 0 => 0
  | k+1 => if k = 0 then 9 else if k = 1 then 23 else if k = 2 then 48
    else if k = 3 then 82 else limit k + (13*(limit k/4+1)+10)/2

private def extendBlack (A : Nat) : Nat → Nat
  | 0 => A
  | k+1 => fimage 15 true (extendBlack A k)

set_option maxRecDepth 10000 in
private theorem one : test 9 9 0 (fullSet 9) = true := by decide +kernel

/- The final 23 ticks before v contain two whites. Just before them we
have q black ticks, a white, then at least 58-q blacks, reading backwards.
Each test frees the eastern input on every tick. -/
private def mask (q : Nat) := extendBlack (fimage 15 false (go 15 (58-q))) q

private def combine : List Nat → Nat
  | [] => 0
  | q :: rest => mask q ||| combine rest

private def group (q : Nat) : List Nat :=
  if 13 ≤ q then [13,14,15,16,17,18,19,20,21,22,23,24]
  else if q = 7 ∨ q = 11 then [7,11]
  else [q]

private theorem member (q : Nat) (l : List Nat) (hq : q ∈ l)
    {x : Int → Bool} {m : Int} {t : Nat} (h : Covered x m 15 t (mask q)) :
    Covered x m 15 t (combine l) := by
  induction l with
  | nil => simp at hq
  | cons a l ih =>
    rcases List.mem_cons.mp hq with e|e
    · subst a
      obtain ⟨r, enc, hr⟩ := h
      exact ⟨r, enc, by rw [combine, Nat.testBit_or, hr]; rfl⟩
    · obtain ⟨r, enc, hr⟩ := ih e
      exact ⟨r, enc, by rw [combine, Nat.testBit_or, hr, Bool.or_true]⟩

/- A branch with nine or more trailing blacks already forces agreement
at width nine. Skip all such subtrees in the width-15 computation. -/
private def pruned (w : Nat) : Nat → Nat → Nat → Bool
 | 0, _, A => agree w A
 | n+1, k, A =>
   if k=0 ∧ 8≤n then true else
   pruned w n k (fimage w true A) &&
   (k == 0 || pruned w n (k-1) (fimage w false A))

private def caseOK (q : Nat) := pruned 15 23 2 (combine (group q))

section
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
private theorem case4 : caseOK 4 = true := by decide +kernel
private theorem case5 : caseOK 5 = true := by decide +kernel
private theorem case6 : caseOK 6 = true := by decide +kernel
private theorem case7 : caseOK 7 = true := by decide +kernel
private theorem case8 : caseOK 8 = true := by decide +kernel
private theorem case9 : caseOK 9 = true := by decide +kernel
private theorem case10 : caseOK 10 = true := by decide +kernel
private theorem case12 : caseOK 12 = true := by decide +kernel
private theorem case13 : caseOK 13 = true := by decide +kernel
end

private theorem recover (q : Nat) (lo : 4 ≤ q) (hi : q ≤ 24) : caseOK q = true := by
  have : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
    q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨
    q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case7
  · exact case12
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13
  · exact case13

private theorem included (q : Nat) (lo : 4 ≤ q) (hi : q ≤ 24) : q ∈ group q := by
  have : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
    q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨
    q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem extend {x : Int → Bool} {m : Int} {t A : Nat}
    (a : Covered x m 15 t A) (q : Nat) (run : ∀ i, i<q → evol x (t+i) m=true) :
    Covered x m 15 (t+q) (extendBlack A q) := by
  induction q with
  | zero => exact a
  | succ q ih => exact push (ih (fun i hi => run i (by omega))) (run q (by omega))

private theorem reset {x : Int → Bool} {m : Int} {t q : Nat} (tm : 58-q ≤ t)
    (first : ∀ i, i<58-q → evol x (t-(58-q)+i) m=true)
    (white : evol x t m=false) (last : ∀ i, i<q → evol x (t+1+i) m=true) :
    Covered x m 15 (t+1+q) (mask q) := by
  have a := reaches x m 15 (58-q) (t-(58-q)) first
  rw [Nat.sub_add_cancel tm] at a
  have b : Covered x m 15 t (go 15 (58-q)) := a
  exact extend (push b white) q last

private def Cut (f : Nat → Bool) (T v n k : Nat) :=
  ∀ a, T ≤ a → a+n=v → count f a n ≤ k → False

private theorem cutBound {f : Nat → Bool} {T v n k : Nat} (cut : Cut f T v n k)
    {s a : Nat} (hs : T ≤ s) (finish : s+a=v) (few : count f s a ≤ k) :
    a+1 ≤ n := by
  by_cases short : a < n
  · omega
  have eq := splitCount f s (a-n) n
  rw [show a-n+n=a by omega] at eq
  exact False.elim (cut (s+(a-n)) (by omega) (by omega) (by omega))

private theorem prunedSound {x : Int → Bool} {m : Int} {w : Nat} (hw : 0<w)
    {n k A t P : Nat} (ok : pruned w n k A = true)
    (a : Covered x m w t A) (b : Covered x m w (t+P) A)
    {T v : Nat} (late : T ≤ t) (endAt : t+n=v)
    (cut : Cut (fun i => evol x i m) T v 9 0)
    (same : ∀ i, t≤i → evol x (i+P) m = evol x i m)
    (few : count (fun i => evol x i m) t n ≤ k) :
    evol x (t+n+P) (m+1) = evol x (t+n) (m+1) := by
  induction n generalizing k A t with
  | zero => exact (read hw b ok).trans (read hw a ok).symm
  | succ n ih =>
    by_cases h : k=0 ∧ 8≤n
    · have := cutBound cut late endAt (by omega)
      omega
    rw [count] at few
    rw [pruned, ite_eq_right h, Bool.and_eq_true] at ok
    rw [show t+(n+1)=t+1+n by omega]
    have h := push b (same t (Nat.le_refl _))
    rw [show t+P+1=t+1+P by omega] at h
    cases c : evol x t m with
    | true =>
      rw [c] at h few
      exact ih ok.1 (push a c) h (by omega) (by omega) (fun i hi => same i (by omega)) (by simpa using few)
    | false =>
      rw [c] at h few
      simp at few
      have extra : k ≠ 0 := by omega
      have accept : pruned w n (k-1) (fimage w false A) = true := by
        simpa [extra] using ok.2
      exact ih accept (push a c) h (by omega) (by omega) (fun i hi => same i (by omega)) (by omega)

private theorem backwards {f : Nat → Bool} {T v : Nat} (white : f v = false)
    (bound : ∀ s r d, T ≤ s → s+r+d=v → f (s+r)=false →
      (∀ a, a<r → f (s+a)=true) → 2*r < 13*(d/4+1)+9)
    (oneB : Cut f T v 9 0) (twoB : Cut f T v 23 1) (threeB : Cut f T v 48 2)
    (fourB : ∀ s r q, T ≤ s → 58-q ≤ r → 4 ≤ q → q ≤ 24 → s+r+1+q+23=v →
      f (s+r)=false → (∀ a, a<r → f (s+a)=true) →
      (∀ a, a<q → f (s+r+1+a)=true) → count f (s+r+1+q) 23 ≤ 2 → False)
    (n s : Nat) (late : T ≤ s) (finish : s+n=v+1) :
    n ≤ limit (count f s n) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨r,d,e,hit,black,cnt⟩ := firstWhite f s n (by rwa [show s+n=v by omega])
    have b := bound s r d late (by omega) hit black
    have small := backwards white bound oneB twoB threeB fourB d (s+r+1) (by omega) (by omega)
    have endCount := countEnd f s n
    rw [show s+n=v by omega, white, cnt] at endCount
    change _ = count f s n + 1 at endCount
    rw [cnt, limit]
    split
    · exact cutBound oneB late (by omega) (by omega)
    split
    · exact cutBound twoB late (by omega) (by omega)
    split
    · exact cutBound threeB late (by omega) (by omega)
    split
    · rename_i h
      rw [h] at small
      change d ≤ 48 at small
      by_cases enough : n+1 ≤ 82
      · exact enough
      have big : 28 ≤ d := by omega
      let q := d-24
      have eq := splitCount f (s+r+1) q 23
      have ec := countEnd f (s+r+1) (q+23)
      rw [show s+r+1+(q+23)=v by dsimp [q]; omega, white,
        show q+23+1=d by dsimp [q]; omega, h] at ec
      change 3 = _ + 1 at ec
      have last : 2 ≤ count f (s+r+1+q) 23 := by
        apply Classical.byContradiction
        intro fail
        exact twoB (s+r+1+q) (by omega) (by dsimp [q]; omega) (by omega)
      exact False.elim (fourB s r q late (by dsimp [q]; omega) (by dsimp [q]; omega)
        (by dsimp [q]; omega) (by dsimp [q]; omega) hit black
        (blackOfZero (by omega)) (by omega))
    · omega
termination_by n

/-- Bound any segment ending at a white date where the eastern neighbour
differs one period later. No assumption on the starting configuration is
needed once such a mismatch is given. -/
theorem segmentLimit {x : Int → Bool} {m : Int} {T P v : Nat}
    (per : ∀ n, T ≤ n → evol x (n+P) m = evol x n m)
    (white : evol x v m = false)
    (mismatch : evol x (v+P) (m+1) ≠ evol x v (m+1))
    (n s : Nat) (late : T ≤ s) (finish : s+n=v+1) :
    n ≤ limit (count (fun n => evol x n m) s n) := by
  let f := fun n => evol x n m
  have bd (s r d : Nat) (hs : T ≤ s) (he : s+r+d=v) (hw : f (s+r)=false)
      (hb : ∀ a, a<r → f (s+a)=true) : 2*r < 13*(d/4+1)+9 := by
    apply Classical.byContradiction
    intro fail
    apply mismatch
    have p : Pulse x (s+r) m r :=
      ⟨by omega, by rw [Nat.add_sub_cancel]; exact hb, hw⟩
    have q : Pulse x (s+r+P) m r := by
      refine ⟨by omega,?_,(per _ (by omega)).trans hw⟩
      intro a ha
      rw [show s+r+P-r+a=s+a+P by omega, per _ (by omega)]
      exact hb a ha
    have same := Rule30WallPotential.agreement (w:=0) (k:=d/4+1)
      (Rule30WallPotential.periodDrive per (a:=s+r) (by omega))
      (by intro i h h'; omega)
      (by simpa using Rule30WallPotential.moving q (k:=d/4+1) (by omega))
      (by simpa using Rule30WallPotential.moving p (k:=d/4+1) (by omega)) d (by omega)
    rwa [show s+r+P+d=v+P by omega, he] at same
  have oneB : Cut f T v 9 0 := by
    intro a ha hv few
    apply mismatch
    rw [← hv]
    exact testSound (by decide) one (allRows x m 9 a) (allRows x m 9 (a+P))
      (fun i hi => per i (by omega)) few
  have twoB : Cut f T v 23 1 := by
    intro a ha hv few
    apply mismatch
    rw [← hv]
    exact testSound (by decide) two (allRows x m 9 a) (allRows x m 9 (a+P))
      (fun i hi => per i (by omega)) few
  have final (a : Nat) (ha : T ≤ a) (hv : a+23=v) (few : count f a 23 ≤ 2)
      (one : Covered x m 11 a (go 11 25)) (other : Covered x m 11 (a+P) (go 11 25)) :
      False := by
    apply mismatch
    rw [← hv]
    exact testSound (by decide) three one other (fun i hi => per i (by omega)) few
  have threeB : Cut f T v 48 2 := by
    intro a ha hv few
    have eq := splitCount f a 25 23
    change count f a 48 = _ at eq
    by_cases last : count f (a+25) 23 ≤ 1
    · exact twoB (a+25) (by omega) (by omega) last
    have first := blackOfZero (f:=f) (s:=a) (n:=25) (by omega)
    apply final (a+25) (by omega) (by omega) (by omega) (reaches x m 11 25 a first)
    rw [show a+25+P=a+P+25 by omega]
    apply reaches
    intro u hu
    rw [show a+P+u=a+u+P by omega, per _ (by omega)]
    exact first u hu
  exact backwards (f:=f) white bd oneB twoB threeB (by
    intro s r q hs hr l h hv hit blk last few
    apply mismatch
    rw [← hv]
    refine prunedSound (w:=15) (by decide) (n:=23) (k:=2) (A:=combine (group q))
      (recover q l h) ?_ ?_ (by omega) hv oneB (fun i hi => per i (by omega)) few
    · apply member q _ (included q l h)
      apply reset (by omega) _ hit last
      intro i hi
      rw [show s+r-(58-q)+i=s+(r-(58-q)+i) by omega]
      exact blk _ (by omega)
    · rw [show s+r+1+q+P=s+r+P+1+q by omega]
      apply member q _ (included q l h)
      apply reset (by omega) _ ((per _ (by omega)).trans hit)
      · intro i hi
        rw [show s+r+P+1+i=s+r+1+i+P by omega, per _ (by omega)]
        exact last i hi
      · intro i hi
        rw [show s+r+P-(58-q)+i=s+(r-(58-q)+i)+P by omega, per _ (by omega)]
        exact blk _ (by omega)) n s late finish

/-- Period bound with no restriction on the transient or least period. -/
theorem periodLimit {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false)
    (T P : Nat) (pos : 0<P) (per : ∀ n, T≤n → evol x (n+P) m=evol x n m) :
    P ≤ limit (count (fun n => evol x n m) T P) := by
  let f := fun n => evol x n m
  apply Classical.byContradiction
  intro bad
  apply Rule30FiniteMaskedJen.masked_jen left below m (T:=T+P) pos
    (fun n hn => per n (by omega))
  intro v late white
  apply Classical.byContradiction
  intro mismatch
  have e := segmentLimit per white mismatch P (v+1-P) (by omega) (by omega)
  rw [countMove (f:=f) per _ (by omega)] at e
  exact bad e

theorem firstLimits : limit 1 = 9 ∧ limit 2 = 23 ∧ limit 3 = 48 ∧ limit 4 = 82 ∧
    limit 5 = 223 := by decide

end Ruliology.CellularAutomata.Rule30SparseSpan
