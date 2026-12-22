"""Check the assembly's release digests and compare both review builds, given their output paths."""
from pathlib import Path
from hashlib import sha256
import json
import re
import sys

here = Path(__file__).resolve().parent
base = here.parent
original, revision = map(Path, sys.argv[1:])
a = original / "S53-packet-a"
pins = json.loads((a / "packet/pins.json").read_text())
assert pins["kitCommit"] == "5fb591588cfa869bfdc47946799b5ddd70a903d1"
seal = re.findall(r"\| `([^`]+)` \| `([a-f0-9]{64})` \|", (base / "README.md").read_text())
assert len(pins["files"]) == 12 and len(seal) == 13
for name, digest in [*seal, *(("packet/" + n, s) for n, s in pins["files"].items())]:
    assert sha256((a / name).read_bytes()).hexdigest() == digest, name
manifest = (here / "packet-a.sha256").read_text().splitlines()
assert len(manifest) == 33
for line in manifest:
    digest, name = line.split("  ", 1)
    assert sha256((a / name).read_bytes()).hexdigest() == digest, name
for sealed, src in [("kit/pr-body.md", "kit/pr-body.md"), ("build/essay-draft.md", "essay-draft.md"),
                    ("build/kit_form.py", "kit/kit_form.py")]:
    assert (a / sealed).read_bytes() == (base / "assembly" / src).read_bytes()
print("Packet a matches all 33 manifest entries, all 12 posting pins and all 13 release digests.")
for key in ("pin", "main"):
    types = (original / (key + ".types")).read_text()
    revised = (revision / (key + ".types")).read_text()
    assert revised.startswith(types)
    assert all(("Rule30Settling." + name) in revised[len(types):]
               for name in ("edge_by_age", "locations_iff", "first_edge_count"))
    print(key, "retains all twelve original types and adds three.")
