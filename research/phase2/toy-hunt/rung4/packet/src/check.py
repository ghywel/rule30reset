"""Rebuild the core Lean proof and its kit dependencies in a temporary directory."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = Path(__file__).resolve().parent
    parser.add_argument("--kit", type=Path, default=src.parents[5] / "Rule30PrizeKit")
    parser.add_argument("modules", nargs="*", default=["HybridCentre", "WhitePhase", "WestControl", "FrontAudit"])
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
            "HybridCentre": ["DrivenWindow.hybrid_centre_not_eventually_periodic"],
            "WindowMargin": ["DrivenWindow.masked_margin_loglog", "DrivenWindow.free_masked_margin_loglog"],
            "WhitePhase": ["DrivenWindow.free_white_phase_break"],
            "WestControl": ["DrivenWest.Control.free_wall", "DrivenWest.Control.mirror_defeats_white_margin"],
            "FrontAudit": ["DrivenWest.Audit.only_four"],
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
