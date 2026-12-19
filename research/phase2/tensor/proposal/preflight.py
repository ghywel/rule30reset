"""Derive the verifier source from the proposed kit module, without a working kit."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1])
OUT.mkdir(parents=True, exist_ok=False)
name = "Rule30DiagonalReversal"
kit = "Ruliology.CellularAutomata."
src = (HERE / (name + ".lean")).read_text()
old = "module\n\npublic import " + kit + "Rule30Prize\n"
new = f"import {kit}Rule30Prize\n"
for a, b in [(old, new), ("@[expose] public section", "open Ruliology.CellularAutomata"),
             ("namespace " + kit + name, "namespace Rule30Submission." + name),
             ("end " + kit + name, "end Rule30Submission." + name)]:
    assert src.count(a) == 1, a
    src = src.replace(a, b)
assert '"' not in src and chr(92) not in src
heads = (HERE / "headlines.txt").read_text()
assert all(h.startswith("Rule30Submission." + name + ".") for h in heads.splitlines())
(OUT / "Rule30Submission.lean").write_text(src)
(OUT / "headlines.txt").write_text(heads)
