#!/usr/bin/env python3
"""Assemble and verify K154 + R462-467 (Capture.lean.inc) + E13.6 (StrikeForest.lean.inc)
against kit 402ede6 with lean -DwarningAsError=true, leanchecker, Check.lean, and KitScope.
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
S68_KIT = ROOT / "research/phase2/strikes/s68/kit/Rule30Strikes.lean"
CAPTURE = ROOT / "research/phase2/strikes/review/Capture.lean.inc"
FOREST = Path(__file__).resolve().parent / "StrikeForest.lean.inc"
KITLIB = ROOT / "Rule30PrizeKit/lean/.lake/build/lib/lean"
KITSRC = ROOT / "Rule30PrizeKit/lean/Ruliology/CellularAutomata"
CHECK = ROOT / "Rule30PrizeKit/Check.lean"
KITSCOPE = ROOT / "tools/KitScope.lean"

def run(cmd: list[str], cwd: Path, env: dict[str, str], check: bool = True) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True, check=check)

def main():
    env = os.environ.copy()
    env["PATH"] = str(Path.home() / ".elan/bin") + ":" + env.get("PATH", "")

    with tempfile.TemporaryDirectory(prefix="strike_forest_") as tmp:
        work = Path(tmp)
        shutil.copy2(ROOT / "Rule30PrizeKit/lean/lean-toolchain", work / "lean-toolchain")
        ca_dir = work / "Ruliology/CellularAutomata"
        ca_dir.mkdir(parents=True)

        # Symlink existing prebuilt kit oleans into scratch overlay (never touching Rule30PrizeKit)
        for f in (KITLIB / "Ruliology/CellularAutomata").iterdir():
            if f.is_file() and ".olean" in f.name:
                (ca_dir / f.name).symlink_to(f)

        # Rebuild the 3 modules updated since Dec 23 into scratch overlay
        updated = ["Rule30FirstLossBounds", "Rule30ForcingSets", "Rule30ClockReach"]
        env["LEAN_PATH"] = str(work)
        for m in updated:
            for old in ca_dir.glob(f"{m}.olean*"):
                old.unlink()
            shutil.copy2(KITSRC / f"{m}.lean", ca_dir / f"{m}.lean")
            res = run(["lean", "-R", ".", "-o", f"Ruliology/CellularAutomata/{m}.olean",
                       f"Ruliology/CellularAutomata/{m}.lean"], cwd=work, env=env, check=False)
            if res.returncode != 0:
                print(f"Failed rebuilding kit dep {m}:\n{res.stdout}\n{res.stderr}", file=sys.stderr)
                sys.exit(1)

        # Assemble combined Rule30Strikes.lean
        base = S68_KIT.read_text()
        anchor = "end LeftEdge\n"
        assert base.count(anchor) == 1
        combined = base.replace(
            anchor,
            anchor + "\n" + CAPTURE.read_text() + "\n" + FOREST.read_text() + "\n",
        )
        mod_path = ca_dir / "Rule30Strikes.lean"
        mod_path.write_text(combined)

        # Extract all public theorem names in namespace Ruliology.CellularAutomata.Rule30Strikes
        body = combined.split("namespace Ruliology.CellularAutomata.Rule30Strikes\n", 1)[1]
        theorems = [
            line.split()[1]
            for line in body.splitlines()
            if line.startswith("theorem ") and not line.startswith("theorem Linked.")
        ]
        print(f"Assembled Rule30Strikes.lean ({len(combined.splitlines())} lines, {len(theorems)} public theorems)")

        t0 = time.monotonic()
        res = run(["lean", "-R", ".", "-DwarningAsError=true",
                   "-o", "Ruliology/CellularAutomata/Rule30Strikes.olean",
                   "Ruliology/CellularAutomata/Rule30Strikes.lean"], cwd=work, env=env, check=False)
        t_comp = time.monotonic() - t0
        if res.returncode != 0:
            print(f"COMPILE FAILED ({t_comp:.2f}s):\n{res.stdout}\n{res.stderr}")
            sys.exit(1)
        print(f"Compile (-DwarningAsError=true): PASS in {t_comp:.2f}s")

        t0 = time.monotonic()
        res = run(["leanchecker", "Ruliology.CellularAutomata.Rule30Strikes"], cwd=work, env=env, check=False)
        t_chk = time.monotonic() - t0
        if res.returncode != 0:
            print(f"LEANCHECKER FAILED:\n{res.stdout}\n{res.stderr}")
            sys.exit(1)
        print(f"leanchecker: PASS in {t_chk:.2f}s")

        # Run Check.lean on all public theorems + missing-name control
        heads = []
        for h in theorems:
            heads += ["--headline", f"Ruliology.CellularAutomata.Rule30Strikes.{h}"]
        res = run(["lean", "--run", str(CHECK), "Ruliology.CellularAutomata.Rule30Strikes",
                   "--claim", "partial", *heads], cwd=work, env=env, check=False)
        txt = res.stdout
        a = json.loads(txt[txt.index('{"claim"'):])
        ok_cnt = sum(1 for h in a["headlines"] if h["ok"])
        axioms_used = sorted({ax for h in a["headlines"] for ax in h.get("axioms", [])})
        print(f"Check.lean: verdict={a['verdict']} | {ok_cnt}/{len(a['headlines'])} headlines | "
              f"constants={a['replay']['constants']} | newAxioms={a['newAxioms']} | axioms={axioms_used}")
        assert a["verdict"] == "pass" and ok_cnt == len(theorems) and len(a["newAxioms"]) == 0

        res_bad = run(["lean", "--run", str(CHECK), "Ruliology.CellularAutomata.Rule30Strikes",
                       "--claim", "partial", "--headline",
                       "Ruliology.CellularAutomata.Rule30Strikes.missing_control"],
                      cwd=work, env=env, check=False)
        b = json.loads(res_bad.stdout[res_bad.stdout.index('{"claim"'):])
        print(f"Check.lean missing-name control: verdict={b['verdict']}")
        assert b["verdict"] == "fail"

        # Run KitScope
        ks_args = ["lean", "--run", str(KITSCOPE), "Ruliology.CellularAutomata.Rule30Strikes"] + [
            f"Ruliology.CellularAutomata.Rule30Strikes.{h}" for h in theorems
        ]
        res_ks = run(ks_args, cwd=work, env=env, check=False)
        print("KitScope output:\n" + res_ks.stdout.strip())
        if res_ks.stderr.strip():
            print("KitScope stderr:\n" + res_ks.stderr.strip())

if __name__ == "__main__":
    main()
