"""Build this block against a built prize kit and kernel-replay its public theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit", type=Path, help="Rule30PrizeKit checkout with its core library built")
    parser.add_argument("output", type=Path, help="directory for compiled Lean modules")
    args = parser.parse_args()
    kit = args.kit.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    library = kit / "lean/.lake/build/lib/lean"
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (output, library))))
    root = Path(__file__).resolve().parent
    files = {path.stem: path for path in root.rglob("*.lean")}
    sources = {name: path.read_text(encoding="utf-8") for name, path in files.items()}
    order = TopologicalSorter({
        name: set(re.findall(r"^import (\S+)", src, re.M)).intersection(files)
        for name, src in sources.items()
    })

    def check(name):
        subprocess.run(["lean", "-o", output / (name + ".olean"), files[name]],
                       cwd=root, env=env, check=True)
        source = sources[name]
        prefix, = re.findall(r"^namespace (\S+)", source, re.M)
        headlines = re.findall(r"^theorem (\w+)", source, re.M)
        command = ["lean", "--run", kit / "Check.lean", name, "--claim", "partial"]
        for headline in headlines:
            command.extend(["--headline", prefix + "." + headline])
        result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError(f"{name} failed\n{result.stdout}\n{result.stderr}")
        report = json.loads(result.stdout.strip().splitlines()[-1])
        if report["verdict"] != "pass" or report["newAxioms"] or not report["replay"]["ok"]:
            raise RuntimeError(report)
        print(f'{name}: {len(headlines)} theorems, {report["replay"]["constants"]} declarations',
              flush=True)
        return len(headlines), report["replay"]["constants"]

    order.prepare()
    results = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        while order.is_active():
            ready = order.get_ready()
            results.extend(pool.map(check, ready))
            order.done(*ready)
    print(f'{len(results)} modules, {sum(n for n, _ in results)} public theorems, '
          f'{sum(n for _, n in results)} declarations, zero new axioms')


if __name__ == "__main__":
    main()
