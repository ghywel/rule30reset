import CubeTable

/-! Uniform cube expectations are unchanged by rotation of the free bits.
The exterior of the cube is held fixed. -/
namespace CubeBoundary

def rot (n j : Nat) (u : Row) (i : Nat) :=
  if i<n then u ((i+j)%n) else u i

def points : Nat → Row → List Row
  | 0,x => [x]
  | n+1,x => points n (write x n false) ++ points n (write x n true)

theorem points_spec (n : Nat) (x u : Row) :
    u ∈ points n x ↔ ∀ i, n≤i → u i=x i := by
  induction n generalizing x with
  | zero =>
    simp only [points,List.mem_singleton]
    exact ⟨fun h i _ => congrFun h i, fun h => funext (fun i => h i (Nat.zero_le i))⟩
  | succ n ih =>
    simp only [points,List.mem_append,ih]
    constructor
    · rintro (h|h) i hi <;> simpa [write,show i≠n by omega] using h i (by omega)
    · intro h
      have base : ∀ i, n≤i → u i=write x n (u n) i := by
        intro i hi
        by_cases eq : i=n
        · simp [eq,write]
        · simpa [write,eq] using h i (by omega)
      cases b : u n
      · exact Or.inl (by simpa [b] using base)
      · exact Or.inr (by simpa [b] using base)

theorem points_nodup (n : Nat) (x : Row) : (points n x).Nodup := by
  induction n generalizing x with
  | zero => simp [points]
  | succ n ih =>
    rw [points,List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro a ha b hb e
    obtain aa := (points_spec n _ a).1 ha n (Nat.le_refl n)
    obtain bb := (points_spec n _ b).1 hb n (Nat.le_refl n)
    simp [write] at aa bb
    rw [e,bb] at aa
    contradiction

theorem points_sum (n : Nat) (x : Row) (f : Row → Nat) :
    ((points n x).map f).sum = sumx n x f := by
  induction n generalizing x with
  | zero => simp [points,sumx]
  | succ n ih => simp [points,sumx,List.map_append,ih]

private theorem compose (n i j : Nat) (x : Row) (hn : 0<n) :
    rot n i (rot n j x) = rot n (i+j) x := by
  funext q
  by_cases hq : q<n
  · simp [rot,hq,Nat.mod_lt _ hn,Nat.mod_add_mod,Nat.add_assoc]
  · simp [rot,hq]

private theorem cancel_rot (n j : Nat) (hn : 0<n) (x : Row) :
    rot n (n-j%n) (rot n j x) = x ∧ rot n j (rot n (n-j%n) x) = x := by
  rw [compose _ _ _ _ hn, compose _ _ _ _ hn, Nat.add_comm j]
  refine ⟨?_,?_⟩ <;> funext i <;> by_cases h : i<n
  all_goals try simp [rot,h]
  all_goals
    have calcmod : (i+(n-j%n+j))%n=i := by
      rw [←Nat.add_assoc,←Nat.add_mod_mod (i+(n-j%n)) j n]
      rw [show i+(n-j%n)+j%n=i+n by have := Nat.mod_lt j hn; omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]
    rw [calcmod]

/-- Rotation permutes all completions of the n free sites at fixed exterior,
for every function on completed rows. -/
theorem sumx_rotate (n j : Nat) (x : Row) (f : Row → Nat) (hn : 0<n) :
    sumx n x (fun u => f (rot n j u)) = sumx n x f := by
  have inv := cancel_rot n j hn
  have dn : ((points n x).map (rot n j)).Nodup := by
    change List.Pairwise (· ≠ ·) ((points n x).map (rot n j))
    rw [List.pairwise_map]
    apply List.Pairwise.imp (l:=points n x) _ (points_nodup n x)
    intro a b h e
    apply h
    have h1 := congrArg (rot n (n-j%n)) e
    rwa [(inv a).1,(inv b).1] at h1
  have perm := (List.perm_ext_iff_of_nodup dn (points_nodup n x)).2 (by
    intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨u,hu,rfl⟩
      apply (points_spec n _ _).2
      intro i hi
      simpa [rot,show ¬i<n by omega] using (points_spec n _ _).1 hu i hi
    · intro hv
      refine ⟨rot n (n-j%n) v, ?_,(inv v).2⟩
      apply (points_spec n _ _).2
      intro i hi
      simpa [rot, show ¬i<n by omega] using (points_spec n _ _).1 hv i hi)
  have sums := (perm.map f).sum_nat
  rw [List.map_map] at sums
  simpa only [Function.comp_def,points_sum] using sums

end CubeBoundary
