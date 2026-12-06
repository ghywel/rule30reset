"""Rebuild the core Lean proof and its kit dependencies in a temporary directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request


# Until kit PR #594 lands, use the upstream author's exact module.
WIRE_MODULE = "Ruliology.CellularAutomata.Rule30ReusableWire"
WIRE_REF = "7490c49c7f3140533304e18c2d01631d879b0782"
WIRE_PATH = "lean/Ruliology/CellularAutomata/Rule30ReusableWire.lean"
WIRE_SHA = "37e918004da390d1a26afb9204dcb4fae455d113be9f24733330d616b8338a58"


def wire_source(kit_root):
    obj = subprocess.run(["git", "-C", kit_root, "show", f"{WIRE_REF}:{WIRE_PATH}"],
                         capture_output=True)
    if obj.returncode == 0:
        data = obj.stdout
    else:
        url = f"https://raw.githubusercontent.com/WolframInstitute/Rule30PrizeKit/{WIRE_REF}/{WIRE_PATH}"
        with urllib.request.urlopen(url, timeout=40) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != WIRE_SHA:
        raise ValueError("Unexpected source digest for Galindo's Rule30ReusableWire")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = Path(__file__).resolve().parent
    parser.add_argument("--kit", type=Path, default=src.parents[3] / "Rule30PrizeKit")
    parser.add_argument("modules", nargs="*", default=["HybridCentre", "WhitePhase", "WestControl", "FrontAudit", "HybridCylinders"])
    args = parser.parse_args()
    kit = args.kit.resolve() / "lean"
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory() as directory:
        output = Path(directory)
        env = {**os.environ, "LEAN_PATH": str(output)}
        built = set()

        def build(module):
            if module in built or module == "Init":
                return
            root = kit if module.startswith("Ruliology.") else src
            path = Path(*module.split(".")).with_suffix(".lean")
            if module == WIRE_MODULE:
                root = output / "upstream"
                source = root / path
                source.parent.mkdir(parents=True, exist_ok=True)
                source.write_bytes(wire_source(kit))
            else:
                source = root / path
            for dep in re.findall(r"^(?:public )?import ([\w.]+)", source.read_text(encoding="utf-8"), re.M):
                build(dep)
            target = output / path.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "-R", root, "-o", target, source], env=env, check=True)
            built.add(module)

        for module in args.modules:
            build(module)
        checks = {
            "HybridCentre": ["Rung4.hybrid_centre_not_eventually_periodic"],
            "WindowMargin": ["Rung4.masked_margin_loglog", "Rung4.free_masked_margin_loglog"],
            "WhitePhase": ["Rung4.free_white_phase_break"],
            "WestControl": ["RungFour.Control.free_wall", "RungFour.Control.mirror_defeats_white_margin"],
            "WindowLog": ["Rung4.WindowLog.masked_margin_log"],
            "WireLog": ["Rung4.WireLog.masked_margin_log_three"],
            "LeftmostWindow": ["Rung4.leftmost_masked_margin_log_three", "Rung4.restarted_masked_window_at"],
            "TailNinety": ["TailNinety.periodic_tail_windows"],
            "HybridObservers": ["Rung4.hybrid_eastern_columns_aperiodic", "Rung4.finite_hybrid_eastern_columns_aperiodic"],
            "TailControl": ["TailControl.arbitrary_east_counterexample"],
            "DenseControl": ["DenseControl.eventually_white_completion"],
            "HybridCylinders": ["Rung4.Cylinders.finite_prefix_forces_break", "Rung4.Cylinders.finite_prefix_allows_white"],
            "FrontAudit": ["RungFour.Audit.only_four"],
        }
        audited = [m for m in checks if m in built]
        if audited:
            audit = output / "Audit.lean"
            lines = [f"import {m}" for m in audited]
            names = [name for m in audited for name in checks[m]]
            lines.extend(f"#print axioms {name}" for name in names)
            audit.write_text("\n".join(lines) + "\n", encoding="utf-8")
            report = subprocess.check_output(["lean", audit], env=env, encoding="utf-8")
            print(report, end="")
            allowed = {"propext", "Classical.choice", "Quot.sound"}
            for name in names:
                match = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", report)
                if match:
                    unexpected = set(match[1].split(", ")) - allowed
                    if unexpected:
                        raise ValueError(f"{name} depends on {unexpected}")
                elif f"'{name}' does not depend on any axioms" not in report:
                    raise ValueError(f"Missing axiom report for {name}")
        print(f"Rebuilt {len(built)} modules.")


if __name__ == "__main__":
    main()
