"""Write the unsealed S43 research candidate as one portal-namespaced Lean file."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import zipfile

from check import wire_source


def main():
    root = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--kit", type=Path, default=root.parents[3] / "Rule30PrizeKit")
    cli.add_argument("--check-with", type=Path, metavar="PIN_KIT",
                     help="run leanchecker and the old plus new stock headlines at the verifier pin")
    args = cli.parse_args()
    packet = root / "S43-packet-a.zip"
    if hashlib.sha256(packet.read_bytes()).hexdigest() != "7821a73cf58f3a0bffcdae02f155374c262bb4c683b22fc2aca979220139007f":
        raise ValueError("S43 packet a digest differs")
    with zipfile.ZipFile(packet) as archive:
        base = archive.read("S43-packet-a/packet/Rule30Submission.lean").decode()
    # The dated verifier lacks this module. Carry the upstream body in its
    # own namespace, retaining the public author and source reference.
    wire = wire_source(args.kit).decode()
    cut = wire.index("/-!")
    wire = wire[cut:].replace("@[expose] public section", "", 1)
    parts = ["import Ruliology.CellularAutomata.Rule30FiniteConfigs\n", base,
             "\n/-! Dusty Galindo with OpenAI Codex, R30-20261206-132fcf, kit PR #594. -/\n",
             wire]
    for module in ("WindowLog", "WireLog", "LeftmostWindow", "TailNinety",
                   "HybridObservers", "TailControl", "DenseControl", "HybridCylinders"):
        body = (root / f"{module}.lean").read_text()
        body = re.sub(r"^import [^\n]+\n", "", body, flags=re.M)
        body = re.sub(r"\bRungFour\b", "DrivenWest", body)
        body = re.sub(r"\bRung4\b", "DrivenWindow", body)
        parts.extend(["\nnamespace Rule30Submission\nopen Ruliology.CellularAutomata\n",
                      body, "\nend Rule30Submission\n"])
    candidate = "".join(parts)
    args.output.write_text(candidate)
    if args.check_with is not None:
        pin = args.check_with.resolve()
        revision = subprocess.check_output(["git", "-C", pin, "rev-parse", "HEAD"], text=True).strip()
        if revision != "5fb591588cfa869bfdc47946799b5ddd70a903d1":
            raise ValueError("The S43 release review used verifier kit 5fb5915")
        names = (root / "packet/headlines.txt").read_text().splitlines()
        names += (root / "strengthening/headlines.txt").read_text().splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "Rule30Submission.lean").write_text(candidate)
            search = os.pathsep.join([tmp, str(pin / "lean/.lake/build/lib/lean")])
            env = {**os.environ, "LEAN_PATH": search}
            subprocess.run(["lean", "-o", "Rule30Submission.olean", "Rule30Submission.lean"],
                           cwd=work, env=env, check=True)
            subprocess.run(["leanchecker", "Rule30Submission"], cwd=work, env=env, check=True)
            cmd = ["lean", "--run", str(pin / "Check.lean"), "Rule30Submission", "--claim", "partial"]
            for name in names:
                cmd.extend(["--headline", name])
            subprocess.run(cmd, cwd=work, env=env, check=True)


if __name__ == "__main__":
    main()
