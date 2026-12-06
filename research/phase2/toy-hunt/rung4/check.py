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
    parser.add_argument("--kit", type=Path, default=src.parents[3] / "Rule30PrizeKit")
    parser.add_argument("modules", nargs="*", default=["HybridCentre"])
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
        if "HybridCentre" in built:
            audit = output / "Audit.lean"
            audit.write_text("import HybridCentre\n#print axioms Rung4.hybrid_centre_not_eventually_periodic\n"
                             "#print axioms Rung4.masked_window_margin\n", encoding="utf-8")
            subprocess.run(["lean", audit], env=env, check=True)
        print(f"Rebuilt {len(built)} modules.")


if __name__ == "__main__":
    main()
