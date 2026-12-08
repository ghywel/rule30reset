import PhysicalEntropy

/-! Exact controls of the strict bound. At L=1 the entropy and record
coincide; at L=2 the integer product attains the universal factor 27/16
on all four certified faces. The kernel evaluates the physical table. -/
namespace CornerSharp
open CubeBoundary (tab total factors)

def table (L : Nat) := tab (2*L+2) (fun _ => false) (PhysicalEntropy.label L)
def internal (L : Nat) := total (4^(L+1)) (fun i => ((table L).fibre i).edges)
def massProduct (L : Nat) := factors (4^(L+1)) (fun i => ((table L).fibre i).mass ^ ((table L).fibre i).mass)

set_option maxRecDepth 10000 in
theorem product_one : 2^(internal 1) = massProduct 1 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem product_two : 2^(internal 2) * 27^((2:Nat)^2) = massProduct 2 * 16^((2:Nat)^2) := by decide

end CornerSharp
