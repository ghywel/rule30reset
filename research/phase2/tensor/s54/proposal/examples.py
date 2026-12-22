"""Cross-check the essay against the local truth table and Lean's exclusions."""
import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("assertions required")
here = Path(__file__).resolve().parent
log = here.parent.parent / "schedule" / "checks" / "schedule.txt"
lean = (here / "Rule30Quiet.lean").read_text()
rejects = ast.literal_eval(lean.split("def rejected", 1)[1].split(":=", 1)[1].split("/--", 1)[0].strip())
excluded = re.findall(r"^excluded ([01]{28}) at length 101$", log.read_text(), re.M)
assert len(excluded) == 20 and rejects == [[i for i, b in enumerate(w) if b == "1"] for w in excluded]
print("The 20 designated phases in Lean match the C++ run in chronological bit order.")


def read(x, n):
    row = [(x >> j) & 1 for j in range(4*(n-1)+1)]
    values = []
    for t in range(4*(n-1)+1):
        if t % 4 == 0:
            values.append(row[0])
        parent = [int(t % 4 > 0)] + row
        row = [(30 >> (4*a+2*b+c)) & 1 for a, b, c in zip(parent, parent[1:], parent[2:])]
    return values


m = [int(c) for c in "1001001000000000101000000000"]
patterns = [[0]*28] + [(m+m)[k:k+28] for k in range(28)]
assert len({tuple(p[:14]) for p in patterns}) == 29
assert len({tuple(p[:13]) for p in patterns}) < 29
example = read(12002928, 149)[15:]
assert example == (m*6)[7:7+134]
bits = read(4376908629123008917481190333061586491749648110879221399, 43)
windows = [bits[i:i+28] for i in range(16)]
hits = [w in patterns for w in windows]
assert hits == [True]+[False]*14+[True] and bits[14] != bits[42]
rows = [bits] + [[2]*i + w + [2]*(15-i) for i, w in enumerate(windows)]
print("Truth table matches the 134-sample run, the 43-sample example and all 16 window decisions.")

if "--wl" in sys.argv:
    draft = (here / "essay-draft.md").read_text()
    cells = re.findall(r"^```wl\n(.*?)^```", draft, re.M | re.S)
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp)/"examples.wl"
        output = Path(tmp)/"values.json"
        script.write_text(";\n".join(c.rstrip() for c in cells[:2]) + ';\nExport["' + str(output) +
                          '", {patterns, example, bits, hits, rows}, "RawJSON"];\n')
        subprocess.run(["wolframscript", "-file", script], check=True)
        assert json.loads(output.read_text()) == [patterns, example, bits, hits, rows]
    print("Wolfram agrees on the patterns, both sample sequences, every decision and the displayed masks.")
