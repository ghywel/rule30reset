#!/usr/bin/env python3
"""Verify Rule30WhiteRunAlgebra.lean against kit 402ede6 with lean -DwarningAsError=true,
leanchecker, Check.lean (with missing-name control), and KitScope.
"""
from __future__ import annotations
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
ALG = Path(__file__).resolve().parent / "Rule30WhiteRunAlgebra.lean"
KITLIB = ROOT / "Rule30PrizeKit/lean/.lake/build/lib/lean"
KITSRC = ROOT / "Rule30PrizeKit/lean/Ruliology/CellularAutomata"
CHECK = ROOT / "Rule30PrizeKit/Check.lean"
KITSCOPE = ROOT / "tools/KitScope.lean"


def run(cmd: list[str], cwd: Path, env: dict[str, str], check: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, check=check)


def main():
    fast_mode = "--fast" in sys.argv
    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")

    cache_dir = Path(tempfile.gettempdir()) / "r30_algebra_kit_cache"
    if fast_mode:
        cache_dir.mkdir(parents=True, exist_ok=True)
        work_ctx = None
        work = cache_dir
    else:
        work_ctx = tempfile.TemporaryDirectory(prefix="white_run_algebra_")
        work = Path(work_ctx.name)

    try:
        shutil.copy2(ROOT / "Rule30PrizeKit/lean/lean-toolchain", work / "lean-toolchain")
        ca_dir = work / "Ruliology/CellularAutomata"
        ca_dir.mkdir(parents=True, exist_ok=True)

        for f in (KITLIB / "Ruliology/CellularAutomata").iterdir():
            if f.is_file() and ".olean" in f.name:
                dst = ca_dir / f.name
                if not dst.exists():
                    dst.symlink_to(f)

        env["LEAN_PATH"] = str(work)
        built: set[str] = set()

        def ensure_dep(mod_name: str) -> None:
            if mod_name in built or (ca_dir / f"{mod_name}.olean").exists():
                built.add(mod_name)
                return
            src_f = KITSRC / f"{mod_name}.lean"
            for line in src_f.read_text().splitlines():
                if "import Ruliology.CellularAutomata." in line:
                    dep_mod = line.split("Ruliology.CellularAutomata.", 1)[1].strip()
                    ensure_dep(dep_mod)
            shutil.copy2(src_f, ca_dir / f"{mod_name}.lean")
            res = run(["lean", "-R", ".", "-o", f"Ruliology/CellularAutomata/{mod_name}.olean",
                       f"Ruliology/CellularAutomata/{mod_name}.lean"], cwd=work, env=env, check=False)
            if res.returncode != 0:
                print(f"Failed building kit dep {mod_name}:\n{res.stdout}\n{res.stderr}")
                sys.exit(1)
            built.add(mod_name)

        ensure_dep("Rule30BulkStationaryDensity")
        ensure_dep("Rule30ZeroBoundaryBarriers")

        mod_path = ca_dir / "Rule30WhiteRunAlgebra.lean"
        shutil.copy2(ALG, mod_path)

        src = ALG.read_text()
        theorems = [
            line.split()[1]
            for line in src.splitlines()
            if line.startswith("theorem ")
        ]
        max_len = max((len(l) for l in src.splitlines()), default=0)
        print(f"Rule30WhiteRunAlgebra.lean: {len(src.splitlines())} lines, max line len={max_len}, "
              f"{len(theorems)} public theorems: {theorems}")

        t0 = time.monotonic()
        res = run(["lean", "-R", ".", "-DwarningAsError=true",
                   "-o", "Ruliology/CellularAutomata/Rule30WhiteRunAlgebra.olean",
                   "Ruliology/CellularAutomata/Rule30WhiteRunAlgebra.lean"], cwd=work, env=env, check=False)
        t_comp = time.monotonic() - t0
        if res.returncode != 0:
            print(f"COMPILE FAILED ({t_comp:.2f}s):\n{res.stdout}\n{res.stderr}")
            sys.exit(1)
        print(f"Compile (-DwarningAsError=true): PASS in {t_comp:.2f}s")

        t0 = time.monotonic()
        res = run(["leanchecker", "Ruliology.CellularAutomata.Rule30WhiteRunAlgebra"], cwd=work, env=env, check=False)
        t_chk = time.monotonic() - t0
        if res.returncode != 0:
            print(f"LEANCHECKER FAILED:\n{res.stdout}\n{res.stderr}")
            sys.exit(1)
        print(f"leanchecker: PASS in {t_chk:.2f}s")

        heads = []
        for h in theorems:
            heads += ["--headline", f"Ruliology.CellularAutomata.Rule30WhiteRunAlgebra.{h}"]
        res = run(["lean", "--run", str(CHECK), "Ruliology.CellularAutomata.Rule30WhiteRunAlgebra",
                   "--claim", "partial", *heads], cwd=work, env=env, check=False)
        txt = res.stdout
        a = json.loads(txt[txt.index('{"claim"'):])
        ok_cnt = sum(1 for h in a["headlines"] if h["ok"])
        axioms_used = sorted({ax for h in a["headlines"] for ax in h.get("axioms", [])})
        print(f"Check.lean: verdict={a['verdict']} | {ok_cnt}/{len(a['headlines'])} headlines | "
              f"constants={a['replay']['constants']} | newAxioms={a['newAxioms']} | axioms={axioms_used}")
        assert a["verdict"] == "pass" and ok_cnt == len(theorems) and len(a["newAxioms"]) == 0

        res_bad = run(["lean", "--run", str(CHECK), "Ruliology.CellularAutomata.Rule30WhiteRunAlgebra",
                       "--claim", "partial", "--headline",
                       "Ruliology.CellularAutomata.Rule30WhiteRunAlgebra.missing_control"],
                      cwd=work, env=env, check=False)
        b = json.loads(res_bad.stdout[res_bad.stdout.index('{"claim"'):])
        print(f"Check.lean missing-name control: verdict={b['verdict']}")
        assert b["verdict"] == "fail"

        ks_args = ["lean", "--run", str(KITSCOPE), "Ruliology.CellularAutomata.Rule30WhiteRunAlgebra"] + [
            f"Ruliology.CellularAutomata.Rule30WhiteRunAlgebra.{h}" for h in theorems
        ]
        res_ks = run(ks_args, cwd=work, env=env, check=False)
        print("KitScope output:\n" + res_ks.stdout.strip())
    finally:
        if work_ctx is not None:
            work_ctx.cleanup()


if __name__ == "__main__":
    main()
