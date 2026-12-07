"""Build the M269 certificates from the pinned kit and replay them with core Lean 4.35.0."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

from finite_packets import generate


KIT_REF = "bbb85a183e8f0f4d15f14bf9c04e4851a37e3a4f"


def main():
    source = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit", type=Path, default=source.parents[2] / "Rule30PrizeKit")
    parser.add_argument("--late-only", action="store_true", help="skip the finite transition and sharp cutoff")
    args = parser.parse_args()
    kit = args.kit.resolve()
    git = ["git", "-C", str(kit)]
    if subprocess.run([*git, "cat-file", "-e", KIT_REF], capture_output=True).returncode:
        subprocess.run([*git, "fetch", "--no-tags", "origin", KIT_REF], check=True)
    with tempfile.TemporaryDirectory(prefix="m269-") as temp:
        work = Path(temp)
        upstream, generated, lib = (work / name for name in ("upstream", "generated", "lib"))
        lib.mkdir()
        env = {**os.environ, "LEAN_PATH": str(lib)}
        if not args.late_only:
            generate(generated)
        built = []

        def build(name):
            if name in built or name.split(".")[0] in ("Init", "Lean", "Std"):
                return
            path = Path(*name.split(".")).with_suffix(".lean")
            if name.startswith("Ruliology."):
                root = upstream
                f = root / path
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_bytes(subprocess.check_output([*git, "show", f"{KIT_REF}:lean/{path}"]))
            else:
                root = generated if (generated / path).is_file() else source
                f = root / path
            for dep in re.findall(r"^(?:public )?import ([\w.]+)", f.read_text(), re.M):
                build(dep)
            obj = (lib / path).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            print("building", name, flush=True)
            subprocess.run(["lean", "-j1", "-R", root, "-o", obj, f], env=env, check=True)
            built.append(name)

        build("ForestCutoff" if args.late_only else "ForestResult")
        local = [name for name in built if not name.startswith("Ruliology.")]
        for name in local:
            print("kernel replay", name, flush=True)
            subprocess.run(["leanchecker", name], env=env, cwd=lib, check=True)
        print(f"PASS: {len(built)} modules built; standalone replay of all {len(local)} research modules.")


if __name__ == "__main__":
    main()
