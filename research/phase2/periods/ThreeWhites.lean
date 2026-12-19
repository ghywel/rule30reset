module
public import SparseSpan
import all Ruliology.CellularAutomata.Rule30FivePairRelay
/-!
# Three white dates leave at most 47 ticks in a period

A marked white mismatch at v must have another white in the preceding nine
ticks and two in the preceding 23. If the period is 48 with three whites,
this leaves just 162 possible ordered pairs of black runs. Two repeats of
each input force the eastern neighbour on an open strip of width 13.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThreeWhites
open Rule30Realization Rule30Jen Rule30FivePairRelay Rule30FastImage
open Rule30StripCertificates Rule30SparseSpan
private def blacks (A : Nat) : Nat → Nat
  | 0 => A
  | r+1 => fimage 13 true (blacks A r)
private def cycle (a b A : Nat) :=
  let C := blacks (fimage 13 false A) (45-a-b)
  let D := blacks (fimage 13 false C) b
  blacks (fimage 13 false D) a
private def good (a b : Nat) :=
  agree 13 (cycle a b (cycle a b (fullSet 13)))
private def block (a b : Nat) : Nat → Bool
  | 0 => true
  | n+1 => good a (b+n) && block a b n
private structure Valid (a b n : Nat) : Prop where
  checked : block a b n = true

section
set_option maxRecDepth 20000
set_option maxHeartbeats 120000000
private theorem row0_0 : Valid 0 0 4 := ⟨by decide +kernel⟩
private theorem row0_4 : Valid 0 4 4 := ⟨by decide +kernel⟩
private theorem row0_8 : Valid 0 8 4 := ⟨by decide +kernel⟩
private theorem row0_12 : Valid 0 12 4 := ⟨by decide +kernel⟩
private theorem row0_16 : Valid 0 16 4 := ⟨by decide +kernel⟩
private theorem row0_20 : Valid 0 20 2 := ⟨by decide +kernel⟩
private theorem row1_0 : Valid 1 0 4 := ⟨by decide +kernel⟩
private theorem row1_4 : Valid 1 4 4 := ⟨by decide +kernel⟩
private theorem row1_8 : Valid 1 8 4 := ⟨by decide +kernel⟩
private theorem row1_12 : Valid 1 12 4 := ⟨by decide +kernel⟩
private theorem row1_16 : Valid 1 16 4 := ⟨by decide +kernel⟩
private theorem row1_20 : Valid 1 20 1 := ⟨by decide +kernel⟩
private theorem row2_0 : Valid 2 0 4 := ⟨by decide +kernel⟩
private theorem row2_4 : Valid 2 4 4 := ⟨by decide +kernel⟩
private theorem row2_8 : Valid 2 8 4 := ⟨by decide +kernel⟩
private theorem row2_12 : Valid 2 12 4 := ⟨by decide +kernel⟩
private theorem row2_16 : Valid 2 16 4 := ⟨by decide +kernel⟩
private theorem row3_0 : Valid 3 0 4 := ⟨by decide +kernel⟩
private theorem row3_4 : Valid 3 4 4 := ⟨by decide +kernel⟩
private theorem row3_8 : Valid 3 8 4 := ⟨by decide +kernel⟩
private theorem row3_12 : Valid 3 12 4 := ⟨by decide +kernel⟩
private theorem row3_16 : Valid 3 16 3 := ⟨by decide +kernel⟩
private theorem row4_0 : Valid 4 0 4 := ⟨by decide +kernel⟩
private theorem row4_4 : Valid 4 4 4 := ⟨by decide +kernel⟩
private theorem row4_8 : Valid 4 8 4 := ⟨by decide +kernel⟩
private theorem row4_12 : Valid 4 12 4 := ⟨by decide +kernel⟩
private theorem row4_16 : Valid 4 16 2 := ⟨by decide +kernel⟩
private theorem row5_0 : Valid 5 0 4 := ⟨by decide +kernel⟩
private theorem row5_4 : Valid 5 4 4 := ⟨by decide +kernel⟩
private theorem row5_8 : Valid 5 8 4 := ⟨by decide +kernel⟩
private theorem row5_12 : Valid 5 12 4 := ⟨by decide +kernel⟩
private theorem row5_16 : Valid 5 16 1 := ⟨by decide +kernel⟩
private theorem row6_0 : Valid 6 0 4 := ⟨by decide +kernel⟩
private theorem row6_4 : Valid 6 4 4 := ⟨by decide +kernel⟩
private theorem row6_8 : Valid 6 8 4 := ⟨by decide +kernel⟩
private theorem row6_12 : Valid 6 12 4 := ⟨by decide +kernel⟩
private theorem row7_0 : Valid 7 0 4 := ⟨by decide +kernel⟩
private theorem row7_4 : Valid 7 4 4 := ⟨by decide +kernel⟩
private theorem row7_8 : Valid 7 8 4 := ⟨by decide +kernel⟩
private theorem row7_12 : Valid 7 12 3 := ⟨by decide +kernel⟩
private theorem row8_0 : Valid 8 0 4 := ⟨by decide +kernel⟩
private theorem row8_4 : Valid 8 4 4 := ⟨by decide +kernel⟩
private theorem row8_8 : Valid 8 8 4 := ⟨by decide +kernel⟩
private theorem row8_12 : Valid 8 12 2 := ⟨by decide +kernel⟩

end

private theorem join {a b n : Nat} (front : Valid a 0 b)
    (tail : Valid a b n) : Valid a 0 (b+n) := by
  constructor
  have back := tail.checked
  clear tail
  induction n with
  | zero => exact front.checked
  | succ n ih =>
    rw [block, Bool.and_eq_true] at back
    rw [← Nat.add_assoc, block, Bool.and_eq_true, Nat.zero_add]
    exact ⟨back.1, ih back.2⟩

private theorem row (a : Nat) (ha : a ≤ 8) : Valid a 0 (22-a) := by
  have : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact join (join (join (join (join row0_0 row0_4) row0_8) row0_12) row0_16) row0_20
  · exact join (join (join (join (join row1_0 row1_4) row1_8) row1_12) row1_16) row1_20
  · exact join (join (join (join row2_0 row2_4) row2_8) row2_12) row2_16
  · exact join (join (join (join row3_0 row3_4) row3_8) row3_12) row3_16
  · exact join (join (join (join row4_0 row4_4) row4_8) row4_12) row4_16
  · exact join (join (join (join row5_0 row5_4) row5_8) row5_12) row5_16
  · exact join (join (join row6_0 row6_4) row6_8) row6_12
  · exact join (join (join row7_0 row7_4) row7_8) row7_12
  · exact join (join (join row8_0 row8_4) row8_8) row8_12

private theorem certified (a b : Nat) (ha : a ≤ 8) (hab : a+b ≤ 21) :
    good a b = true := by
  suffices ∀ n, block a 0 n = true → b < n → good a b = true from
    this (22-a) (row a ha).checked (by omega)
  intro n
  induction n with
  | zero => intro _ lt; omega
  | succ n ih =>
    intro pass lt
    rw [block, Bool.and_eq_true, Nat.zero_add] at pass
    by_cases eq : b = n
    · exact eq ▸ pass.1
    exact ih pass.2 (by omega)

private theorem run {x : Int → Bool} {m : Int} {t A : Nat}
    (a : Covered x m 13 t A) (r : Nat) (black : ∀ i, i<r → evol x (t+i) m=true) :
    Covered x m 13 (t+r) (blacks A r) := by
  induction r with
  | zero => exact a
  | succ r ih => exact push (ih (fun i hi => black i (by omega))) (black r (by omega))

/-- Read the three black runs a,b,c backwards from the marked endpoint.
The period starts at s, the white date one period before that endpoint. -/
private theorem agreeAfterTwo {x : Int → Bool} {m : Int} {T s a b c : Nat}
    (per : ∀ i, T ≤ i → evol x (i+48) m = evol x i m)
    (late : T+48 ≤ s) (ha : a ≤ 8) (hab : a+b ≤ 21) (len : a+b+c=45)
    (w₀ : evol x s m = false)
    (r₀ : ∀ i, i<c → evol x (s+1+i) m = true)
    (w₁ : evol x (s+1+c) m = false)
    (r₁ : ∀ i, i<b → evol x (s+1+c+1+i) m = true)
    (w₂ : evol x (s+1+c+1+b) m = false)
    (r₂ : ∀ i, i<a → evol x (s+1+c+1+b+1+i) m = true) :
    evol x (s+48+48) (m+1) = evol x (s+48) (m+1) := by
  have follow (u A : Nat) (same : ∀ i, evol x (u+i) m = evol x (s+i) m)
      (initial : Covered x m 13 u A) : Covered x m 13 (u+48) (cycle a b A) := by
    have eq (j k : Nat) (e : u+j=k) : evol x k m = evol x (s+j) m :=
      e ▸ same j
    have q₀ := run (push initial ((same 0).trans w₀)) c (fun i hi =>
      (eq (1+i) _ (by omega)).trans (by rw [← Nat.add_assoc]; exact r₀ i hi))
    have q₁ := run (push (b:=false) q₀ ((eq (1+c) _ (by omega)).trans
      (by rw [← Nat.add_assoc]; exact w₁))) b (fun i hi =>
      (eq (1+c+1+i) _ (by omega)).trans (by simp only [← Nat.add_assoc]; exact r₁ i hi))
    have q₂ := run (push (b:=false) q₁ ((eq (1+c+1+b) _ (by omega)).trans
      (by simp only [← Nat.add_assoc]; exact w₂))) a (fun i hi =>
      (eq (1+c+1+b+1+i) _ (by omega)).trans (by simp only [← Nat.add_assoc]; exact r₂ i hi))
    rw [show u+1+c+1+b+1+a=u+48 by omega] at q₂
    unfold cycle
    rw [show 45-a-b=c by omega]
    exact q₂
  have earlier := follow (s-48) _ (by
    intro i
    rw [← per (s-48+i) (by omega), show s-48+i+48=s+i by omega])
    (allRows x m 13 _)
  rw [Nat.sub_add_cancel (by omega : 48 ≤ s)] at earlier
  have left := follow s _ (fun _ => rfl) earlier
  have right := follow (s+48) _ (by
    intro i
    rw [show s+48+i=s+i+48 by omega, per _ (by omega)])
    (follow s _ (fun _ => rfl) (allRows x m 13 s))
  have ok := certified a b ha hab
  exact (read (by decide) right ok).trans (read (by decide) left ok).symm

private theorem no48 {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false) (T : Nat)
    (per : ∀ i, T ≤ i → evol x (i+48) m = evol x i m)
    (three : count (fun n => evol x n m) T 48 = 3) : False := by
  let f := fun n => evol x n m
  apply Rule30FiniteMaskedJen.masked_jen left below m (T:=T+96) (by decide : 0<48)
    (fun n hn => per n (by omega))
  intro v hv w
  apply Classical.byContradiction
  intro diff
  let s := v-48
  have endAt : s+48=v := by dsimp [s]; omega
  have bound (u n : Nat) (late : T ≤ u) (e : u+n=v+1) :
      n ≤ limit (count f u n) := segmentLimit per w diff n u late e
  have w₀ : evol x s m = false := by rw [← per _ (by omega), endAt, w]
  have total : count f (s+1) 48 = 3 :=
    (countMove (f:=f) per _ (by omega)).trans three
  obtain ⟨c,d,len₀,w₁,r₀,cnt₀⟩ := firstWhite f (s+1) 47 (by rw [show s+1+47=v by omega]; exact w)
  change count f (s+1) 48 = _ at cnt₀
  have cnt₁ : count f (s+1+c+1) d = 2 := by omega
  have h := bound (s+1+c+1) d (by omega) (by omega)
  rw [cnt₁] at h
  change d ≤ 23 at h
  cases d with
  | zero => simp [count] at cnt₁
  | succ d =>
    obtain ⟨b,e,len₁,w₂,r₁,cnt₂⟩ := firstWhite f (s+1+c+1) d
      (by rw [show s+1+c+1+d=v by omega]; exact w)
    change count f (s+1+c+1) (d+1) = 2 at cnt₁
    have cnt₃ : count f (s+1+c+1+b+1) e = 1 := by omega
    have i := bound (s+1+c+1+b+1) e (by omega) (by omega)
    rw [cnt₃] at i
    change e ≤ 9 at i
    cases e with
    | zero => simp [count] at cnt₃
    | succ a =>
      have r₂ : ∀ j, j<a → f (s+1+c+1+b+1+j) = true := by
        have j := countEnd f (s+1+c+1+b+1) a
        rw [show s+1+c+1+b+1+a=v by omega, show f v=false from w] at j
        change _ = _ + 1 at j
        exact blackOfZero (by omega)
      apply diff
      rw [← endAt]
      exact agreeAfterTwo (a:=a) (b:=b) (c:=c) per (by omega) (by omega)
        (by omega) (by omega) w₀ r₀ w₁ r₁ w₂ r₂

/-- Any eventual period with three white dates, at any column and any onset. -/
theorem period47 {x : Int → Bool} {lo : Int} (m : Int)
    (left : x lo=true) (below : ∀ i, i<lo → x i=false)
    (T P : Nat) (pos : 0<P) (per : ∀ i, T ≤ i → evol x (i+P) m = evol x i m)
    (three : count (fun n => evol x n m) T P = 3) : P ≤ 47 := by
  have prior := periodLimit m left below T P pos per
  rw [three] at prior
  change P ≤ 48 at prior
  by_cases eq : P = 48
  · subst P
    exact False.elim (no48 m left below T per three)
  omega

end Ruliology.CellularAutomata.Rule30ThreeWhites
