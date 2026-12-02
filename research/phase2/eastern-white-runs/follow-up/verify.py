"""Rebuild the follow-up against the kit and packet b, then replay every public theorem."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    kit, output = args.kit.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    root = Path(__file__).resolve().parent
    files = {p.stem: p for p in sorted(root.glob("*.lean"))}
    files["EasternRuns"] = root.parent / "packet-b/EasternRuns.lean"
    source = {m: f.read_text(encoding="utf-8") for m, f in files.items()}
    imports = {m: set(re.findall(r"^import (\S+)", s, re.M)) for m, s in source.items()}
    external = sorted(set.union(*imports.values()).difference(files))
    subprocess.run(["lake", "build", *external], cwd=kit / "lean", check=True)
    library = kit / "lean/.lake/build/lib/lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (library, output))))
    order = TopologicalSorter({m: deps.intersection(files) for m, deps in imports.items()})
    for m in order.static_order():
        build = subprocess.run(["lean", "-o", output / (m+".olean"), files[m]],
                               cwd=files[m].parent, env=env, capture_output=True, text=True)
        if build.returncode or build.stdout.strip() or build.stderr.strip():
            raise RuntimeError(f"{m}\n{build.stdout}\n{build.stderr}")
        ns, = re.findall(r"^namespace (\S+)", source[m], re.M)
        heads = re.findall(r"^theorem (\w+)", source[m], re.M)
        cmd = ["lean", "--run", kit / "Check.lean", m, "--claim", "partial"]
        for head in heads:
            cmd.extend(["--headline", ns+"."+head])
        out = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, check=True)
        result = json.loads(out.stdout.strip().splitlines()[-1])
        if result["verdict"] != "pass" or not result["replay"]["ok"] or result["newAxioms"]:
            raise RuntimeError(result)
        (output / (m+"-check.json")).write_text(json.dumps(result)+"\n", encoding="utf-8")
        print(f"{m}: {len(heads)} heads, {result['replay']['constants']} declarations", flush=True)


if __name__ == "__main__":
    main()
