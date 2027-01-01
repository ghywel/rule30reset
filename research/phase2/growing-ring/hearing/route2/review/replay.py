"""python3 replay.py KIT [> replay.txt]: compile the files of this folder over a built checkout of the prize kit, print the
axioms, run the separate kernel checker, the changed tables and the simulation. Writes only to a temporary folder."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import monotonic
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RING = HERE.parents[2]                                   # growing-ring, with the earlier Lean files below it
MINE = "Columns Fronts Rows Held".split()
KIT = Path(sys.argv[1]).resolve()
LIB = KIT/"lean/.lake/build/lib/lean"
assert LIB.is_dir(), "build the kit first"
found = {p.stem: p for p in [*RING.glob("*.lean"), *(RING/"hearing").glob("*.lean"), *(RING/"hearing/route2").glob("*.lean"),
                             *HERE.glob("*.lean")]}


def main(out):
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0", LEAN_PATH="%s:%s" % (LIB, out),
               PATH=str(Path.home()/".elan/bin")+os.pathsep+os.environ["PATH"])

    def run(*args):
        start = monotonic()
        p = subprocess.run(args, cwd=out, env=env, text=True, capture_output=True)
        if p.returncode:
            sys.exit(p.stdout+p.stderr)
        return p.stdout, monotonic()-start

    done = []

    def need(name):
        if name in done:
            return
        source = found[name].read_text()
        for other in re.findall(r"^(?:public )?import (\w+)$", source, re.M):
            need(other)
        shutil.copy(found[name], out/(name+".lean"))
        flag = ["-DwarningAsError=true"] if name in MINE+["Exact"] else []
        _, took = run("lean", *flag, "-o", name+".olean", "-i", name+".ilean", name+".lean")
        done.append(name)
        if name in MINE+["Exact"]:
            print("%-8s %s compiled in %.2f s" % (name, hashlib.sha256(source.encode()).hexdigest()[:16], took), flush=True)

    for name in MINE+["Exact"]:
        need(name)
    for name in ("Say", "Mutate"):
        shutil.copy(found[name], out/(name+".lean"))
        text, _ = run("lean", name+".lean")
        text = re.sub(r"\s*\n\s+", " ", text).replace("Ruliology.CellularAutomata.", "")
        used = set(re.findall(r"propext|Classical\.choice|Quot\.sound|sorryAx|ofReduceBool", text))
        print(name, "axioms used: "+", ".join(sorted(used)) if name == "Say" else "\n"+text.strip(), flush=True)
    with ThreadPoolExecutor(3) as pool:
        for name, (text, took) in zip(MINE+["Exact"], pool.map(lambda m: run("leanchecker", m), MINE+["Exact"])):
            print("leanchecker", name, text.strip() or "clean", "%.2f s" % took, flush=True)
    jobs = [["1", "2", "3", "4", "5", "6"], ["8"], ["10"], ["7", "9"], ["11"], ["12"]]
    with ThreadPoolExecutor(6) as pool:
        for text, _ in pool.map(lambda j: run(sys.executable, "-I", str(HERE/"tools/periods.py"), *j), jobs):
            print(text.strip(), flush=True)


with tempfile.TemporaryDirectory() as tmp:
    main(Path(tmp))
