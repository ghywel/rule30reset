module
public import Seven
import all Seven
public import Ruliology.CellularAutomata.Rule30UniformEntry

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GapFive
open Rule30Jen Rule30PeriodTwo Rule30PeriodTwoCoupled Rule30Ether
open Rule30AlternatingArrivals Rule30UniformEntry

private theorem firstD (R : Nat → Bool) :
    ∃ k, 35 ≤ k ∧ k ≤ 39 ∧ gate (drv altCol R) 0 k=true := by
  apply Classical.byContradiction
  intro no
  apply gate_words (drv_isR30 _ _) (alt_drv R) [false,false,false,false,false] (by decide) 0
  intro j hj
  have j5 : j < 5 := by simpa using hj
  have tab : ([false,false,false,false,false] : List Bool).getD j false=false := by
    have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [tab]
  exact Bool.eq_false_iff.mpr (fun bad => no ⟨35+(0+j),by omega,by omega,bad⟩)

section
variable {F : Nat → Nat → Bool}

private theorem unique {k d e : Nat} (a : NextKick F 0 k d) (b : NextKick F 0 k e) : d=e := by
  rcases Nat.lt_trichotomy d e with lt|eq|gt
  · have := b.2.2 d a.1 lt
    rw [a.2.1] at this
    contradiction
  · exact eq
  · have := a.2.2 e b.1 gt
    rw [b.2.1] at this
    contradiction

variable (rule : IsR30 F) (alt : Alt F 0)
include rule alt

private theorem following {k d : Nat} (age : 35≤k) (on : gate F 0 k=true) (g : NextKick F 0 k d) :
    ∃ e, NextKick F 0 (k+d) e ∧ (d,e) ∈ gapPairs := by
  obtain ⟨x,e,f,h,pair⟩ := nine_pairs rule alt age on
  rw [unique g f]
  exact ⟨e,h,pair⟩

private theorem after4 {k : Nat} (age : 35≤k) (on : gate F 0 k=true) (g : NextKick F 0 k 4) :
    NextKick F 0 (k+4) 5 := by
  obtain ⟨e,h,p⟩ := following rule alt age on g
  have eq : e=5 := by simp [gapPairs] at p; exact p
  rwa [← eq]

private theorem find5 {k d s : Nat} (age : 35 ≤ k) (on : gate F 0 k=true)
    (g : NextKick F 0 k d) (hd : d=2 ∨ d=3)
    (lo : k ≤ s) (bad : gate F 0 (s+d) ≠ gate F 0 s) :
    ∃ y, k ≤ y ∧ y+d ≤ s+6 ∧ gate F 0 y=true ∧ NextKick F 0 y 5 := by
  obtain ⟨e,next,p⟩ := following rule alt age on g
  have options : d=e ∨ (d=2 ∧ e=4) ∨ e=5 := by
    simp [gapPairs] at p
    omega
  have step : k+d ≤ s := by
    have h : d ≤ e := by omega
    by_cases same : k=s
    · subst s
      exact False.elim (bad (g.2.1.trans on.symm))
    apply Classical.byContradiction
    intro ht
    apply bad
    rw [show s+d=k+d+(s-k) by omega,next.2.2 _ (by omega) (by omega)]
    exact (by have x := g.2.2 (s-k) (by omega) (by omega)
              rw [show k+(s-k)=s by omega] at x; exact x.symm)
  rcases options with eq|⟨d2,e4⟩|e5
  · subst e
    obtain ⟨y,h,h',r,t⟩ := find5 (by omega) g.2.1 next hd step bad
    exact ⟨y,by omega,h',r,t⟩
  · subst e
    exact ⟨k+d+4,by omega,by omega,next.2.1,after4 rule alt (by omega) g.2.1 next⟩
  · subst e
    exact ⟨k+d,by omega,by omega,g.2.1,next⟩
termination_by s-k
decreasing_by omega
end

def right (b : Nat) : Nat → Nat → Bool := drv altCol (fun p => cell b p)
def Phase (b m : Nat) : Prop := ∀ t, b ≤ t → t < m → cell t 0=((t-b)%2==0)

private theorem along {b m : Nat} (phase : Phase b m) (t : Nat) (ht : b+t < m)
    (p : Nat) : right b t p = cell (b+t) p := by
  induction t generalizing p with
  | zero =>
    cases p with
    | zero => exact (phase b (by omega) (by omega) |>.trans (by simp [right,drv,altCol])).symm
    | succ p => rfl
  | succ t ih =>
    cases p with
    | zero =>
      change altCol (t+1) = cell (b+(t+1)) 0
      rw [phase _ (by omega) ht,show b+(t+1)-b=t+1 by omega]
      rfl
    | succ p =>
      change Rule30Jen.rule (right b t p) (right b t (p+1)) (right b t (p+2)) = _
      rw [ih (by omega),ih (by omega),ih (by omega)]
      exact (step' (b+t) _ p (p+1:Nat) (p+2:Nat) (by omega) (by omega) (by omega)).symm

private theorem atGate {b m : Nat} (phase : Phase b m) (i : Nat) (hi : b+2*i+1 < m) :
    gate (right b) 0 i=cell (b+2*i+1) 1 := by
  unfold gate
  rw [Nat.zero_add,along phase (2*i+1) (by omega),← Nat.add_assoc]
  rfl

private theorem change {b m k d : Nat} (phase : Phase b m)
    (hd : 0<d) (bound : 2*(b+2*k+1+2*d)<m) :
    ∃ s, k ≤ s ∧ b+2*(s+d)+1 < 2*(b+2*k+1+2*d) ∧
         gate (right b) 0 (s+d) ≠ gate (right b) 0 s := by
  apply Classical.byContradiction
  intro none
  let n := b+2*k+1+2*d
  have periodic (t : Nat) (lo : n-2*d ≤ t) (hi : t+2*d ≤ 2*n) :
      cell (t+2*d) 0=cell t 0 := by
    unfold n at lo hi
    rw [phase _ (by omega) (by omega),phase t (by omega) (by omega),
        show (t+2*d-b)%2=(t-b)%2 by omega]
  apply Rule30MaskedJen.finitary_jen (P:=2*d) (n:=n) (by omega) (by unfold n;omega) periodic
  intro t lo hi
  unfold Rule30MaskedJen.orCol
  rw [periodic t lo (by omega)]
  unfold n at lo hi
  cases w : cell t 0 with
  | true => rfl
  | false =>
    have odd : (t-b)%2=1 := by
      rw [phase _ (by omega) (by omega)] at w
      simp at w
      omega
    let s := (t-b)/2
    have et : t=b+2*s+1 := by unfold s; omega
    have eq : gate (right b) 0 (s+d)=gate (right b) 0 s := by
      apply Classical.byContradiction
      intro bad
      apply none
      exact ⟨s,by omega,by omega,bad⟩
    rw [atGate phase _ (by omega),atGate phase _ (by omega),← et,
        show b+2*(s+d)+1=t+2*d by omega] at eq
    change (false || cell (t+2*d) 1) = (false || cell t 1)
    rw [eq]

theorem five_in_window {b m : Nat} (phase : Phase b m) (room : 2*b+182 ≤ m) :
    ∃ y, 35 ≤ y ∧ b+2*y+1+12 < m ∧ gate (right b) 0 y=true ∧ NextKick (right b) 0 y 5 := by
  have ok : IsR30 (right b) := drv_isR30 _ _
  have drive : Alt (right b) 0 := alt_drv _
  obtain ⟨k,lo,hi,on⟩ := firstD (fun p => cell b p)
  change gate (right b) 0 k=true at on
  obtain ⟨d,e,g,h,p⟩ := nine_pairs ok drive lo on
  have options : (d=2 ∨ d=3) ∨ (d=4 ∧ e=5) ∨ d=5 := by
    simp [gapPairs] at p
    omega
  rcases options with hd|⟨d4,e5⟩|d5
  · obtain ⟨s,lower,upper,bad⟩ := change (k:=k) (d:=d) phase (by omega) (by omega)
    obtain ⟨y,low,up,first,last⟩ := find5 ok drive lo on g hd lower bad
    exact ⟨y,by omega,by omega,first,last⟩
  · subst e
    exact ⟨k+d,by omega,by omega,g.2.1,h⟩
  · subst d
    exact ⟨k,by omega,by omega,on,g⟩


/-- The local part of readMarker needs only 16 alternating centre ticks,
plus the first and last pulses and two interior non-pulses. -/
private theorem localMarker {s : Nat} (white : ∀ i, i < 16 → cell (s+i) 0=(i%2==1))
    (y4 : cell (s+4) 1=true) (y8 : cell (s+8) 1=false)
    (y10 : cell (s+10) 1=false) (y14 : cell (s+14) 1=true) : Reads (s+1) := by
  have w : cell s 0=false := white 0 (by decide)
  have ev (n : Nat) (even : n%2=0) (hi : n≤12) (i : Nat) (hi' : i<4) :
      Rule30Prize.center (s+n+i)=(i%2==1) := by
    rw [Nat.add_assoc,Rule30Prize.center,white _ (by omega),Nat.add_mod,even]
    simp
  obtain ⟨y2,y3,y5,y6⟩ := pulse (ev 2 (by decide) (by decide)) y4
  obtain ⟨y12,y13,y15,y16⟩ := pulse (ev 12 (by decide) (by decide)) y14
  have y11 := forcePair (ev 10 (by decide) (by decide)) y10 y12
  rw [y13] at y11
  have y9 := forcePair (ev 8 (by decide) (by decide)) y8 y10
  rw [y11] at y9
  have y7 := forcePair (ev 6 (by decide) (by decide)) y6 y8
  rw [y9] at y7
  have y1 : cell (s+1) 1=true := by
    cases z : cell s 1 with
    | false =>
      have e := forcePair (ev 0 (by decide) (by decide)) z y2
      rw [y3] at e
      exact e
    | true => rw [nextEast z,w]; rfl
  unfold Reads
  change [cell (s+1) 1,cell (s+2) 1,cell (s+3) 1,cell (s+4) 1,
    cell (s+5) 1,cell (s+6) 1,cell (s+7) 1,cell (s+8) 1,
    cell (s+9) 1,cell (s+10) 1,cell (s+11) 1,cell (s+12) 1,
    cell (s+13) 1,cell (s+14) 1,cell (s+15) 1,cell (s+16) 1] = marker
  rw [y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11,y12,y13,y14,y15,y16]
  rfl

theorem physical_marker {b m : Nat} (phase : Phase b m) (room : 2*b+182 ≤ m) :
    ∃ t, b ≤ t ∧ t+15 < m ∧ Reads t := by
  obtain ⟨y,lo,hi,on,next⟩ := five_in_window phase room
  let s := b+2*y+1-4
  have st : b+2*y+1=s+4 := by unfold s; omega
  refine ⟨s+1,by omega,by omega,localMarker ?_ ?_ ?_ ?_ ?_⟩
  · intro i h
    rw [phase _ (by omega) (by omega)]
    cases eq : ((s+i-b)%2==0) <;> cases e : (i%2==1) <;> try rfl
    all_goals simp at eq e; omega
  · rw [atGate phase _ (by omega),st] at on
    exact on
  · have x := next.2.2 2 (by decide) (by decide)
    rw [atGate phase _ (by omega),show b+2*(y+2)+1=s+8 by omega] at x
    exact x
  · have x := next.2.2 3 (by decide) (by decide)
    rw [atGate phase _ (by omega),show b+2*(y+3)+1=s+10 by omega] at x
    exact x
  · have x := next.2.1
    rw [atGate phase _ (by omega),show b+2*(y+5)+1=s+14 by omega] at x
    exact x

private theorem start {a m : Nat} (room : a+1 < m)
    (flip : ∀ t, a ≤ t → t+1 < m → cell (t+1) 0 ≠ cell t 0) :
    ∃ b, a ≤ b ∧ b ≤ a+1 ∧ Phase b m := by
  have first : ∃ b, a ≤ b ∧ b ≤ a+1 ∧ cell b 0=true := by
    cases h : cell a 0 with
    | true => exact ⟨a,by omega,by omega,h⟩
    | false =>
      have g := flip a (by omega) room
      rw [h] at g
      exact ⟨a+1,by omega,by omega,by simpa using g⟩
  obtain ⟨b,lo,hi,on⟩ := first
  refine ⟨b,lo,hi,fun t ht up => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  induction j with
  | zero => simpa using on
  | succ j ih =>
    have diff := flip (b+j) (by omega) (by omega)
    rw [ih (by omega) (by omega)] at diff
    rcases (show (b+j-b)%2=0 ∨ (b+j-b)%2=1 by omega) with eq|eq
    · rw [eq] at diff
      rw [show (b+(j+1)-b)%2=1 by omega]
      exact Bool.eq_false_iff.mpr diff
    · rw [eq] at diff
      rw [show (b+(j+1)-b)%2=0 by omega]
      simpa [Nat.add_assoc] using diff

/-- Unconditionally on the single seed, one of the two explicit signals
occurs in full inside every interval [a,2a+184). -/
theorem alternative (a : Nat) :
    (∃ t, a ≤ t ∧ t+1 < 2*a+184 ∧ cell (t+1) 0=cell t 0) ∨
    (∃ t, a ≤ t ∧ t+15 < 2*a+184 ∧ Reads t) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no
  obtain ⟨b,lo,hi,h⟩ := start (a:=a) (m:=2*a+184) (by omega)
    (fun t l u eq => no ⟨t,l,u,eq⟩)
  obtain ⟨t,lt,up,e⟩ := physical_marker h (by omega)
  exact ⟨t,by omega,up,e⟩

end Ruliology.CellularAutomata.Rule30GapFive
