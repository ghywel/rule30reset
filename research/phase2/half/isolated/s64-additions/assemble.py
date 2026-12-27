"""Generate the proposed eight-theorem S64 core for a kit-side read."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
names = set("""
sumFrom spin lead inverseRadius suffixRadius soloScale slack Flat
controlWeighted control follow_alone isolated restless stages everywhere trackCurves
soloScale_eq suffixRadius_mul
""".split())

def assemble():
    main = (here / "ColumnControl.lean").read_text()
    extra = (here / "LeadCurves.lean").read_text()
    extra = extra.removeprefix("import ColumnControl\n")
    body = (main + extra).replace("This variant of M366 counts", "The block estimate counts")
    start = body.index('theorem evol_shift ')
    stop = body.index('/-- The spin sum of column', start)
    body = body[:start] + """theorem evol_shift (x : Int → Bool) (a : Int) (t : Nat) (p : Int) :
    Rule30Realization.evol (fun j => x (j-a)) t p = Rule30Realization.evol x t (p-a) := by
  simpa only [Int.sub_eq_add_neg] using
    (Rule30ZeroBoundaryBarriers.evol_shift_all (x := fun j => x (j + -a))
      (x' := x) (d := -a) (fun _ => rfl) t p).symm

""" + body[stop:]
    print("module\n")
    print("public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers")
    declared = set()
    for line in body.splitlines():
        if line.startswith("#print"):
            continue
        if line.startswith("import "):
            line = "public " + line
            if line.endswith("Rule30GapBirthArrival"):
                line += "\n\n@[expose] public section"
        if line in ("namespace Rule30ColumnControl", "end Rule30ColumnControl"):
            line = line.replace("Rule30ColumnControl", "Ruliology.CellularAutomata.Rule30ColumnControl")
        match = re.match(r"^(?:noncomputable )?(?:def|theorem|structure) (\S+)", line)
        if match:
            name = match.group(1)
            if name in names:
                declared.add(name)
            else:
                line = "private " + line
        print(line)
    assert names == declared, names - declared

if __name__ == "__main__":
    assemble()
