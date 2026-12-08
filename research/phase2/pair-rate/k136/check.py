"""Rebuild the two K136 modules on the kit and the S44 sources, then audit their headlines.

usage: python3 check.py [BUILD_DIR]     (needs lean v4.35.0 on PATH; BUILD_DIR defaults to a temp dir)
"""
import os, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
KIT = ROOT / "Rule30PrizeKit" / "lean"
ROOTS = [HERE, ROOT / "research" / "phase2" / "pair-rate" / "intel"]
HEADS = ["HealingRecord.record_le_frontier", "HealingRecord.halfline_le_frontier",
         "ArrivalMultiplicity.pair_sum", "ArrivalMultiplicity.cube_cs",
         "ArrivalMultiplicity.multiplicity_forecast_bound"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def main():
    out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix="k136-"))
    env = {**os.environ, "LEAN_PATH": str(out)}
    built = set()
    def locate(name):
        file = Path(*name.split(".")).with_suffix(".lean")
        if name.startswith("Ruliology."):
            return KIT, KIT / file
        for root in ROOTS:
            if (root / file).is_file():
                return root, root / file
        raise FileNotFoundError(name)
    def build(name):
        if name in built or name == "Init" or name.split(".")[0] in ("Mathlib", "Std", "Lean"):
            return
        root, source = locate(name)
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", source.read_text(encoding="utf-8"), re.M):
            build(dep)
        target = out / Path(*name.split(".")).with_suffix(".olean")
        if not (target.is_file() and target.stat().st_mtime > source.stat().st_mtime):
            target.parent.mkdir(parents=True, exist_ok=True)
            print("building", name, flush=True)
            subprocess.run(["lean", "-R", str(root), "-o", str(target), str(source)], env=env, check=True)
        built.add(name)
    for m in ("HealingRecord", "ArrivalMultiplicity"):
        build(m)
    audit = out / "K136Audit.lean"
    audit.write_text("import HealingRecord\nimport ArrivalMultiplicity\n" +
                     "".join(f"#print axioms {h}\n" for h in HEADS), encoding="utf-8")
    res = subprocess.run(["lean", str(audit)], env=env, capture_output=True, text=True, check=True)
    ok = True
    for h in HEADS:
        m = re.search(rf"'{re.escape(h)}' depends on axioms: \[([^\]]*)\]", res.stdout)
        axioms = {a.strip() for a in m.group(1).split(",")} if m else None
        good = axioms is not None and axioms <= ALLOWED
        ok &= good
        print(("ok  " if good else "BAD ") + h, sorted(axioms) if axioms else res.stdout[:200])
    print("ALL HEADLINES PASS" if ok else "AUDIT FAILED")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
