import Nine

/-! A single flip is visible within six complete 101 masks.
    Nine's state table still applies. Compare only the low six time bits.
    All spatial inputs beyond the first disagreement are now shared. -/
namespace Six
open Nine DamagePyramid DamagePyramid.Discount

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

def tryBits (f : Pair → Pair → Bool) (s t : Pair) (x y : Bool) : Bool :=
  let p := go s x
  let q := go t y
  (p.2 % 64 != q.2 % 64) || f p.1 q.1

def forced : Nat → Pair → Pair → Bool
  | 0, _, _ => false
  | n+1, s, t => tryBits (forced n) s t false false && tryBits (forced n) s t true true

def verify (i : Nat) := tryBits (forced 12) (state i) (state i) false true
theorem certificate : (List.range 1466).all verify = true := by decide +kernel

private theorem crop (n m : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    pack f (n+m) % 2^n = pack g (n+m) % 2^n := by
  induction n generalizing f g with
  | zero => simp; omega
  | succ n ih =>
    have q := ih (fun t => f (t+1)) (fun t => g (t+1)) (fun i l => h _ (by omega))
    rw [Nat.succ_add,pack,pack,h 0 (by omega),Nat.pow_succ',Nat.add_mod,Nat.add_mod (g 0).toNat,
      Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,q]

private theorem branch {a b : Row} {j : Nat} {f : Pair → Pair → Bool}
    (h : tryBits f (memory a j) (memory b j) (a j) (b j) = true)
    (e : seen a j % 64 = seen b j % 64) : f (memory a (j+1)) (memory b (j+1)) = true := by
  simpa only [tryBits,update,e,bne_self_eq_false,Bool.false_or] using h

private theorem blocked (n : Nat) (a b : Row) (j : Nat)
    (h : forced n (memory a j) (memory b j) = true)
    (same : ∀ i, j ≤ i → a i = b i)
    (e : ∀ i, seen a i % 64 = seen b i % 64) : False := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    simp only [forced,Bool.and_eq_true] at h
    have q : tryBits (forced n) (memory a j) (memory b j) (a j) (b j) = true := by
      rw [same j (by omega)]
      cases b j
      · exact h.1
      · exact h.2
    exact ih (j+1) (branch q (e j)) (fun i l => same i (by omega))

private theorem reject (a b : Row) (j : Nat)
    (same : ∀ i, i ≠ j → a i = b i) (x : a j = false) (y : b j = true)
    (e : ∀ t, t < 6 → mark (run a t) = mark (run b t)) : False := by
  have eq : ∀ k, k ≤ j → memory a k = memory b k := by
    intro k
    induction k with
    | zero => intro; rw [empty,empty]
    | succ k ih =>
      intro l
      have z := congrArg Prod.fst (update a k)
      rw [ih (by omega),same k (by omega),update] at z
      exact z.symm
  obtain ⟨i,hi,q⟩ := reachable b j
  have p : tryBits (forced 12) (memory a j) (memory b j) (a j) (b j) = true := by
    rw [eq j (by omega),q,x,y]
    exact List.all_eq_true.mp certificate i (List.mem_range.mpr hi)
  have low (k : Nat) : seen a k % 64 = seen b k % 64 :=
    crop 6 3 (fun t => mark (run a t) k) (fun t => mark (run b t) k)
      (fun t ht => congrFun (e t ht) k)
  exact blocked 12 a b (j+1) (branch p (low j)) (fun i l => same i (by omega)) low

theorem six {a b : Row} {j : Nat} (same : ∀ i, i ≠ j → a i = b i) (ne : a j ≠ b j) :
    ∃ t, t < 6 ∧ mark (run a t) ≠ mark (run b t) := by
  apply Classical.byContradiction
  intro h
  have e (t : Nat) (ht : t < 6) : mark (run a t) = mark (run b t) :=
    Classical.byContradiction fun no => h ⟨t,ht,no⟩
  cases x : a j <;> cases y : b j
  · exact ne (x.trans y.symm)
  · exact reject a b j same x y e
  · exact reject b a j (fun i l => (same i l).symm) y x (fun t ht => (e t ht).symm)
  · exact ne (x.trans y.symm)

/-- A single flip forces a correction to tripling on one of the first six steps. -/
theorem no_six {a b : Row} {j n : Nat} (same : ∀ i, i ≠ j → a i = b i)
    (ne : a j ≠ b j) (hj : j < n) :
    ∃ t, t < 6 ∧ damage a b n (t+1) ≠ 3 * damage a b n t := by
  obtain ⟨k,h⟩ := tracks_exist (a:=a) (b:=b) (n:=n) (fun eq => ne (congrFun eq j))
    (fun i hi => same i (by omega))
  obtain ⟨t,ht,d⟩ := six same ne
  refine ⟨t,ht,fun eq => d ?_⟩
  funext i
  have f := (h t).2
  by_cases hi : i < n+2*t+2
  · apply Classical.byContradiction
    intro he
    have m : 2^i < 2 * (change a b n t).natAbs := mark_bound _ _ _ he _ hi
    have := h.tick t
    have hp : 0 < (2 : Nat)^i := Nat.pow_pos (by decide)
    omega
  · obtain ⟨l,rfl⟩ : ∃ l, i=l+2 := ⟨i-2,by omega⟩
    have := (h t).1
    simp only [mark,prev,f.1 l (by omega),f.1 (l+1) (by omega),f.1 (l+2) (by omega)]

end Six
