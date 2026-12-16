"""Optional kit-only S45 decoder build. Run on a disposable copy of the decoder
after kit_form.py. The signed row, the decoder and all five headlines are untouched.
"""
import sys
from pathlib import Path

module = Path(sys.argv[1])
assert module.name == "NegabinaryDecoder.lean"
src = module.read_text(encoding="utf-8")
before = """set_option maxRecDepth 100000 in
theorem base : allCases = true := by decide +kernel"""
after = """-- Split the first two binary choices. Each proof still tests all 32768 rows.
private theorem branches {g : Nat → Bool} {a b : Nat} (l : g a = true) (r : g b = true) :
    [a, b].all g = true := by
  rw [List.all_eq_true]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · exact l
  · exact r

private def group (a c : Nat) := [0, ALL].all fun e =>
  [0, ALL].all fun c' => [0, ALL].all fun e' => caseOk a c e c' e'

section
set_option Elab.async false
set_option maxRecDepth 100000
private theorem group00 : group 0 0 = true := by decide +kernel
private theorem group01 : group 0 ALL = true := by decide +kernel
private theorem group10 : group ALL 0 = true := by decide +kernel
private theorem group11 : group ALL ALL = true := by decide +kernel
end

theorem base : allCases = true := by
  unfold allCases
  apply branches
  · apply branches
    · exact group00
    · exact group01
  · apply branches
    · exact group10
    · exact group11"""
assert src.count(before) == 1
src = src.replace(before, after)
src = src.replace("one bit-sliced evaluation by", "four bit-sliced evaluations by")
module.write_text(src, encoding="utf-8")
