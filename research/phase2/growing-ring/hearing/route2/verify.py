"""python3 verify.py KIT OUT. OUT must be new. No network or changes in KIT."""
from pathlib import Path
from time import monotonic
import hashlib
import json
import os
import re
import subprocess
import sys
import bundle

NAME = "Rule30ShortPair"
HEADS = bundle.HEADS


def run(kit, out):
    out.mkdir(parents=True)
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0",
               LEAN_PATH=str(out), PATH=str(Path.home()/".elan/bin")+os.pathsep+os.environ["PATH"])

    def command(*args, expect=True):
        p = subprocess.run(args, cwd=out, env=env, text=True, capture_output=True)
        if expect and p.returncode:
            sys.stderr.write(p.stdout+p.stderr)
            p.check_returncode()
        return p.stdout

    seen = set()

    def need(mod):
        if mod in seen:
            return
        path = Path(*mod.split(".")).with_suffix(".lean")
        src = (kit/"lean"/path).read_text()
        for d in re.findall(r"^(?:public )?import (Ruliology[\w.]+)", src, re.M):
            need(d)
        (out/path).parent.mkdir(parents=True, exist_ok=True)
        (out/path).write_text(src)
        command("lean", "-o", str(path.with_suffix(".olean")), str(path))
        seen.add(mod)

    def check(names):
        args = ["lean", "--run", str(kit/"Check.lean"), NAME, "--claim", "partial"]
        for h in names:
            args.extend(["--headline", bundle.NS+"."+h])
        text = command(*args, expect=names == HEADS)
        return json.loads(text[text.index('{"claim"'):].splitlines()[0])

    print(command("lean", "--version").strip(), flush=True)
    for m in bundle.IMPORTS:
        need("Ruliology.CellularAutomata."+m)
    print("Built", len(seen), "kit modules", flush=True)
    src = bundle.draft().encode()
    (out/(NAME+".lean")).write_bytes(src)
    print(NAME, hashlib.sha256(src).hexdigest(), flush=True)
    for args in (["lean", "-DwarningAsError=true", "-o", NAME+".olean", NAME+".lean"],
                 ["leanchecker", NAME]):
        start = monotonic()
        command(*args)
        print(args[0], "passed in %.2f s" % (monotonic()-start), flush=True)
    report = check(HEADS)
    (out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    assert report["verdict"] == "pass" and not report["newAxioms"] and report["replay"]["ok"], report
    assert len(report["headlines"]) == len(HEADS) and all(i["ok"] for i in report["headlines"])
    print("Check.lean passed", len(HEADS), "headlines,", report["replay"]["constants"],
          "constants replayed, no new axioms", flush=True)
    assert check(["missing_headline"])["verdict"] == "fail"
    print("Missing headline rejected")


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
