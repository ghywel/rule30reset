"""Verify M323's exact release files, the regenerated essay and the scope-only PR correction."""
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

here = Path(__file__).resolve().parent
base = here.parent
run = Path(sys.argv[1]).resolve()
packet = run / "S53-packet-b"
post = packet / "packet"
kit = packet / "kit"
build = packet / "build"
previous = base / "release/revision"
assembly = base / "assembly"
archive = base / "S53-packet-b.zip"
section = (base / "README.md").read_text().split("## 5. Packet b (M323)")[1]
seal = re.findall(r"\| `([^`]+)` \| `([a-f0-9]{64})` \|", section)
digest = sha256(archive.read_bytes()).hexdigest()
assert digest == "cabba4dd3f09ea1eca7ee119caf01ceb641f9d6a8f82b6581b2a0f217622793c"
assert digest in section and archive.stat().st_size == 219071
pins = json.loads((post / "pins.json").read_text())
assert pins["kitCommit"] == "5fb591588cfa869bfdc47946799b5ddd70a903d1"
assert (pins["problem"], pins["claim"]) == ("1", "partial")
assert pins["repository"] == "https://github.com/ghywel/rule30reset" and "supersedes" not in pins
assert len(pins["files"]) == 12 and len(seal) == 13
manifest = (here / "packet-b.sha256").read_text().splitlines()
assert len(manifest) == 35
paths = {Path(s.split("  ", 1)[1]): s.split("  ", 1)[0] for s in manifest}
with ZipFile(archive) as z:
    assert z.testzip() is None
    files = [Path(n).relative_to(packet.name) for n in z.namelist() if not n.endswith("/")]
    assert len(files) == len(set(files)) and set(files) == set(paths) | {Path("SHA256SUMS")}
    for f in files:
        data = z.read(f"{packet.name}/{f}")
        assert data == (packet / f).read_bytes()
        assert all(x not in data for x in (b"/Users/", b"/private/tmp/")), f
        if f in paths:
            assert sha256(data).hexdigest() == paths[f], f
for name, h in [*seal, *(("packet/" + n, s) for n, s in pins["files"].items())]:
    assert sha256((packet / name).read_bytes()).hexdigest() == h, name
print("Packet b", digest)
print("35 checksums, 12 posting pins, 13 release digests and full archive inventory agree.")
for name in ("abstract.txt", "title.txt", "authors.txt", "headlines.txt"):
    assert (post / name).read_bytes() == (previous / name).read_bytes() == (assembly / name).read_bytes()
assert (build / "row.md").read_bytes() == (previous / "kit/row.md").read_bytes() == (assembly / "kit/row.md").read_bytes()
assert len((post / "abstract.txt").read_text().split()) == 200
assert len((post / "headlines.txt").read_text().splitlines()) == 15
assert (kit / "headlines.txt").read_text() == (post / "headlines.txt").read_text().replace(
    "Rule30Submission.", "Ruliology.CellularAutomata.")
for name in ("portal_form.py", "essay-draft.md"):
    assert (build / name).read_bytes() == (assembly / name).read_bytes()
for name in ("kit_check.sh", "kit_form.py"):
    assert (build / name).read_bytes() == (assembly / "kit" / name).read_bytes()
line = "The kit's `Rule30HealingBound.front_ge` gives a sharper western bound that can be read from the background. "
s = (build / "essay-draft.md").read_text()
assert s.count(line) == 1 and s.replace(line, "") == (previous / "essay-draft.md").read_text()
with tempfile.TemporaryDirectory() as work:
    for name in ("abstract.txt", "authors.txt", "headlines.txt", "Rule30Submission.lean"):
        shutil.copyfile(post / name, Path(work) / name)
    subprocess.run([sys.executable, "-I", str(build / "claudeM5_fill_essay.py"),
                    str(build / "essay-draft.md"), work], check=True, capture_output=True)
    assert (Path(work) / "essay.md").read_bytes() == (post / "essay.md").read_bytes()
print("Title, byline, abstract, headlines and kit row unchanged from R357. Full essay regenerated exactly.")
nb = json.loads((post / "build.json").read_text())
assert nb["notebook_sha256"] == sha256((post / "essay.nb").read_bytes()).hexdigest()
assert nb["embedded_source_sha256"] == [pins["files"]["Rule30Submission.lean"]]
assert nb["abstract_matches"] and nb["kernelcheck_ok"] and nb["output_cells"] == 8
assert all(nb[k] == 0 for k in ("local_paths", "message_cells", "failed_outputs"))
for key, receipt in [("pin", post / "receipts/check-pin.json"), ("main", kit / "check-row-headlines.json")]:
    a = json.loads((run / (key + ".json")).read_text())
    assert a == json.loads(receipt.read_text())
    assert a["replay"]["constants"] == {"pin": 611, "main": 295}[key]
def fourteen(p):
    x = p.read_text().split("Ruliology.CellularAutomata.Rule30Settling.first_edge_count :")
    assert len(x) == 2
    return x[0]
assert fourteen(previous / "checks/main.types") == fourteen(run / "main.types")
print("Both full checker receipts match the sealed JSON. First fourteen types unchanged from R357.")
def git(*args):
    return subprocess.check_output(["git", "-C", str(run / "main"), *args]).decode().strip()
assert git("rev-parse", "HEAD") == (kit / "base.txt").read_text().strip()
git("add", "--", "lean/README.md", "lean/Ruliology.lean", "lean/Ruliology/CellularAutomata/Rule30Settling.lean")
git("diff", "--cached", "--check")
tree = git("write-tree")
assert tree == "c4757023f7c051964100f04ddca24ba83743a50d"
assert (build / "row.md").read_text().strip() in (run / "main/lean/README.md").read_text().splitlines()
print("Patched tree", tree)
body = (kit / "pr-body.md").read_bytes()
assert body == (assembly / "kit/pr-body.md").read_bytes()
old = b"Only generated equations and splitters fall outside the dependencies of the fifteen claims."
new = b"All 24 declarations outside the dependencies of the fifteen claims are compiler-generated."
assert body.count(old) == 1 and body.replace(old, new) == (here / "pr-body.md").read_bytes()
assert all(p.read_text().count("{PORTAL_ID}") == 2 for p in (kit / "s53-kit.patch", here / "pr-body.md"))
print("Revised PR body differs only in the scope sentence", sha256((here / "pr-body.md").read_bytes()).hexdigest())
