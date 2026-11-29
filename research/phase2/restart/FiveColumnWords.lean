import FiveColumnChecked
import FourWordWindow

/-! Every five-column band contains one fixed site with all four cofinal words. -/
namespace PhaseTwo.FiveColumn

open Ruliology.CellularAutomata Rule30Jen Rule30Realization Rule30MaskedJen
open PhaseTwo.GenericStrip PhaseTwo.RepeatBand PhaseTwo.DoubletCertificate

private theorem equal_edge {f : Nat → Nat} {A : Nat} (small : f A ≤ 53)
    (mono : ∀ t, A≤t → t<A+54 → f (t+1)≤f t) :
    ∃ t, A≤t ∧ t<A+54 ∧ f (t+1)=f t := by
  apply Classical.byContradiction
  intro none
  have descent (k : Nat) (hk : k≤54) : f (A+k)+k≤53 := by
    induction k with
    | zero => simpa using small
    | succ k ih =>
      have h := mono (A+k) (by omega) (by omega)
      have n : f (A+k+1) ≠ f (A+k) := fun eq => none ⟨A+k,by omega,by omega,eq⟩
      have h' := ih (by omega)
      change f (A+k+1)+(k+1)≤53
      omega
  have := descent 54 (by decide)
  omega

private def nextWindow (J A : Nat) := 2*A+J+126

/-- Exclusive endpoint for starts of repeated words in the exceptional mask. -/
def exceptionalEnd (J T : Nat) : Nat := 8*max T J+7*J+954

theorem exceptional_hit {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (J T : Nat)
    (west : -(J:Int)≤i-lo) (east : i-lo≤(J:Int)) :
    ∃ (t : Nat) (j : Fin 5), T≤t ∧ t<exceptionalEnd J T ∧
      evol x t (i+j.val)=(18 : Nat).testBit j.val ∧
      evol x (t+1) (i+j.val)=(18 : Nat).testBit j.val := by
  classical
  let A := max T J
  let B := nextWindow J A
  let C := nextWindow J B
  let D := nextWindow J C
  let r (t : Nat) := (row x 17 t i).val
  let f (t : Nat) := height (record (r t))
  have deadline : exceptionalEnd J T = D+54+18 := by simp [exceptionalEnd,D,C,B,A,nextWindow]; omega
  apply Classical.byContradiction
  intro none
  have avoid (t : Nat) (lo : T≤t) (hi : t<D+54+18) (j : Fin 5) :
      ¬(evol x t (i+j.val)=(18 : Nat).testBit j.val ∧
        evol x (t+1) (i+j.val)=(18 : Nat).testBit j.val) :=
    fun p => none ⟨t,j,lo,by simpa only [deadline] using hi,p⟩
  have rowcert (t : Nat) (lo : T≤t) (hi : t<D+54) :=
    checkedPhysicalRow (x:=x) i t (fun s hs hs' j => avoid s (by omega) (by omega) j)
  have edge (t : Nat) (ht : T≤t) (top : t<D+54) := by
    have ban : allowed (r t) (r (t+1)) = true := by
      apply allowed_of_avoids
      intro j opposed
      have bound : j.val<17 := by have := j.isLt; omega
      have pair := opposed
      simp only [r, row_bit x 17 _ i j.val bound] at pair
      exact avoid t ht (by omega) j pair
    exact edgeOK_spec _ _ (row_step x 17 t i) ban (rowOK_step _ _ (rowcert t ht top))
  have mono (t : Nat) (ht : T≤t) (top : t<D+54) : f (t+1)≤f t := (edge t ht top).1
  have find (a : Nat) (lo : T≤a) (hi : a≤D) : ∃ t, a≤t ∧ t<a+54 ∧ f (t+1)=f t :=
    equal_edge (rowOK_height (rowcert a lo (by omega))) (fun t l h => mono t (by omega) (by omega))
  have ta : T≤A := Nat.le_max_left ..
  have ja : J≤A := Nat.le_max_right ..
  have hab : A+54≤B := by dsimp [B,nextWindow]; omega
  have hbc : B+54≤C := by dsimp [C,nextWindow]; omega
  have hcd : C+54≤D := by dsimp [D,nextWindow]; omega
  obtain ⟨u₀,l₀,h₀,e₀⟩ := find A ta (by omega)
  obtain ⟨u₁,l₁,h₁,e₁⟩ := find B (by omega) (by omega)
  obtain ⟨u₂,l₂,h₂,e₂⟩ := find C (by omega) (by omega)
  obtain ⟨u₃,l₃,h₃,e₃⟩ := find D (by omega) (by omega)
  have force (a u v : Nat) (ha : A≤a) (ulo : a≤u) (uhi : u<a+54)
      (vlo : nextWindow J a≤v) (vhi : v<D+54) (eu : f (u+1)=f u) :
      f v < f u := by
    have uv : u≤v := by dsimp [nextWindow] at vlo; omega
    have monotone := between mono (by omega : T≤u) uv (by omega : v≤D+54)
    apply Nat.lt_of_le_of_ne monotone
    intro same
    have flat (t : Nat) (l : u≤t) (h : t≤v) : f t=f u := by
      have first := between mono (by omega : T≤u) l (by omega : t≤D+54)
      have last := between mono (by omega : T≤t) h (by omega : v≤D+54)
      omega
    let c (t : Nat) := classOf (record (r t))
    let q (t : Nat) := phase (record (r t))
    let w := classWord classes (c u)
    let p := period w
    have init := (edge u (by omega) (by omega)).2 eu
    have ppos : 0<p := init.2.2.2.2.1
    have pmax : p≤9 := init.2.2.2.1
    have lab (t : Nat) (l : u≤t) (h : t<v) :=
      (edge t (by omega) (by omega)).2 ((flat (t+1) (by omega) (by omega)).trans (flat t l (by omega)).symm)
    have stays (n : Nat) (hn : u+n≤v) : c (u+n) = c u := by
      induction n with
      | zero => rfl
      | succ k ih =>
        exact (lab (u+k) (by omega) (by omega)).2.1.trans (ih (by omega))
    have phase_at (t : Nat) (l : u≤t) (h : t<v) :
        q t<p ∧ q (t+1)=(q t+1)%p ∧ r t % 4 = reading w (q t) := by
      have cls : c t=c u := by simpa only [Nat.add_sub_of_le l] using stays (t-u) (by omega)
      have data := (lab t l h).2.2
      change q t < period (classWord classes (c t)) ∧
        period (classWord classes (c t))≤9 ∧ 0<period (classWord classes (c t)) ∧
        q (t+1)=(q t+1)%period (classWord classes (c t)) ∧
        r t%4=reading (classWord classes (c t)) (q t) at data
      rw [cls] at data
      exact ⟨data.1,data.2.2.2⟩
    have advance (t : Nat) (l : u≤t) (k : Nat) (h : t+k<v) : q (t+k) = (q t+k)%p := by
      induction k with
      | zero => exact (Nat.mod_eq_of_lt (phase_at t l (by omega)).1).symm
      | succ k ih =>
        change q (t+k+1) = (q t+k+1)%p
        rw [(phase_at (t+k) (by omega) (by omega)).2.1, ih (by omega)]
        exact Nat.mod_add_mod _ _ _
    let m := (i-lo+(u:Int)+(p:Int)).toNat
    have mb : m≤J+u+p := by dsimp [m]; omega
    have pair (s : Nat) (hs : s≤m) (j : Fin 2) :
        evol x (u+s) (i+j.val) = evol x (u+p+s) (i+j.val) := by
      have top : u+s+p<v := by dsimp [nextWindow] at vlo; omega
      have rotate : q (u+s+p) = q (u+s) := by
        rw [advance (u+s) (by omega) p top, Nat.add_mod_right,
          Nat.mod_eq_of_lt (phase_at (u+s) (by omega) (by omega)).1]
      have bits := ((phase_at (u+s) (by omega) (by omega)).2.2.trans
        (congrArg (reading w) rotate.symm)).trans (phase_at (u+s+p) (by omega) top).2.2.symm
      have atBit := congrArg (fun v : Nat => v.testBit j.val) bits
      have small := j.isLt
      change (r (u+s) % 2^2).testBit j.val = (r (u+s+p) % 2^2).testBit j.val at atBit
      simpa only [Nat.testBit_mod_two_pow, small, decide_true, Bool.true_and, r,
        row_bit x 17 _ i j.val (by omega : j.val<17), show u+s+p=u+p+s by omega] using atBit
    apply Rule30FiniteMaskedJen.window_jen_col black white (i:=i) (t₁:=u) (t₂:=u+p) m (by omega)
    · dsimp [m]; omega
    · intro s hs; simpa using pair s hs 0
    · intro s hs
      have w' : evol x (u+s) i = evol x (u+p+s) i := by simpa using pair s (by omega) 0
      have e' : evol x (u+s) (i+1) = evol x (u+p+s) (i+1) := by simpa using pair s (by omega) 1
      simp only [Rule30FiniteMaskedJen.orCol,w',e']
  have live (u : Nat) (lo : T≤u) (hi : u<D+54) (eq : f (u+1)=f u) :
      f u = 30 ∨ f u = 31 ∨ f u = 33 := by
    have h := ((edge u lo hi).2 eq).1
    simpa [liveLevel,or_assoc] using h
  have strict₁ := force A u₀ u₁ (by omega) l₀ h₀ l₁ (by omega) e₀
  have strict₂ := force B u₁ u₂ (by omega) l₁ h₁ l₂ (by omega) e₁
  have strict₃ := force C u₂ u₃ (by omega) l₂ h₂ l₃ (by omega) e₂
  have c₀ := live u₀ (by omega) (by omega) e₀
  have c₁ := live u₁ (by omega) (by omega) e₁
  have c₂ := live u₂ (by omega) (by omega) e₂
  have c₃ := live u₃ (by omega) (by omega) e₃
  omega

def repeatEnd (i : Int) (T : Nat) := max (exceptionalEnd i.natAbs T) (DoubletBand.tightDeadline i T)

theorem mask_hit {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) (m : Fin 32) :
    ∃ (t : Nat) (j : Fin 5), T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=m.val.testBit j.val ∧
      evol x (t+1) (i+j.val)=m.val.testBit j.val := by
  let J := (i-lo).natAbs+2
  have absBounds : -((i-lo).natAbs:Int)≤i-lo ∧ i-lo≤((i-lo).natAbs:Int) := by
    generalize i-lo=d
    cases d <;> simp_all [Int.natAbs] <;> omega
  by_cases same : m.val=18
  · obtain ⟨t,j,low,high,a,b⟩ :=
      exceptional_hit black white i _ T absBounds.1 absBounds.2
    exact ⟨t,j,low,Nat.lt_of_lt_of_le high (Nat.le_max_left ..),by simpa only [same] using a,
      by simpa only [same] using b⟩
  · obtain ⟨k,h,room,bits⟩ := DoubletBand.covers_five m same
    have wide := (DoubletBand.table_bounds h).1
    have offset : k.val≤2 := by omega
    obtain ⟨t,j,low,high,a,b⟩ := DoubletBand.template_hit_evol black white h T J (i+k.val)
      (by dsimp [J]; have := absBounds.1; omega)
      (by dsimp [J]; have := absBounds.2; omega)
    let site : Fin 5 := ⟨k.val+j.val,by have := j.isLt; omega⟩
    have pos : i+k.val+j.val=i+site.val := by dsimp [site]; omega
    have colour : m.val.testBit site.val=(DoubletTables.cert h).mask.testBit j.val := bits j
    refine ⟨t,site,low,?_,?_,?_⟩
    · apply Nat.lt_of_lt_of_le high
      apply Nat.le_trans _ (Nat.le_max_right ..)
      unfold DoubletBand.tightDeadline
      dsimp [J]
      omega
    · simpa only [pos,colour] using a
    · simpa only [pos,colour] using b

theorem both_repeats_of_check {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ b : Bool, ∃ t, T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b := by
  classical
  apply Classical.byContradiction
  intro none
  have misses (j : Fin 5) : ∃ b : Bool, ¬∃ t, T≤t ∧ t<repeatEnd (i-lo) T ∧
      evol x t (i+j.val)=b ∧ evol x (t+1) (i+j.val)=b :=
    Classical.not_forall.mp (fun atJ => none ⟨j,atJ⟩)
  obtain ⟨m,bits⟩ := DoubletBand.mask_for (fun j => Classical.choose (misses j))
  obtain ⟨t,j,low,high,a,b⟩ := mask_hit black white i T m
  rw [bits j] at a b
  exact (Classical.choose_spec (misses j)) ⟨t,low,high,a,b⟩

theorem recurrence_of_check {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 5, ∀ a b, CofinalPair (evol x) (i+j.val) a b := by
  apply all_four_of_exclusions
  intro m hm T banned
  obtain ⟨t,j,low,_,pair⟩ := mask_hit black white i T ⟨m,hm⟩
  exact banned j t low pair

end PhaseTwo.FiveColumn
