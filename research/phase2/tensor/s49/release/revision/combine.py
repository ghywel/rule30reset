"""Create the two proposed sources from M298 and the scoped additions. No publication."""
from pathlib import Path
import hashlib
import importlib.util
import sys

HERE = Path(__file__).resolve().parent
OUT = Path(sys.argv[1])
OUT.mkdir(parents=True, exist_ok=True)
ASSEMBLY = HERE.parents[1]/"assembly"
NS = "Ruliology.CellularAutomata.Rule30DiagonalReversal"

def load(name):
    spec = importlib.util.spec_from_file_location(name, ASSEMBLY/(name+".py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def sha(s):
    return hashlib.sha256(s.encode("utf8")).hexdigest()

def body(file, extra=""):
    src = (HERE/file).read_text()
    name = NS+extra
    b = src.split("namespace "+name+"\n",1)[1].rsplit("end "+name,1)[0].strip()
    return b.removeprefix("open Rule30Jen").strip()

module = load("module_form").generate()
portal = load("portal_form").portal
assert sha(module)=="5d8abc83c9d46876b01435899ad012bf577eef044e8ab228f7f37ae160a97dae"
assert sha(portal(module))=="6172ac6e0c0241284ea61da6577891a1541176e244fea4593237a54c86e31a46"
end = "end "+NS
assert module.count(end)==1
src = module.split(end)[0]
base = src.index("The proof uses the inverse rule")
src = src[:base]+"""* `EastSearch.flag_iff_determined` gives an executable test using M+1
  eastern launch bits. The exact one-tick rule extends the eastern
  forcing identity in Rule30OneColumnCapacity. Two and three ticks of
  memory always give the same answer once both are available.
* `Full.freeLabelsAperiodic` allows every fixed full-history lossless
  observer of positive depth. At dates already settled by the patch
  or with a black centre, labels are arbitrary. The available memory can
  grow up to the base-two logarithm of the date plus any fixed constant.
  `EastSearch.logarithmicFlag` uses the executable test at that memory.

"""+src[base:]
src += body("EastSearch.lean")+"\n\n"
src += "namespace EastSearch\n\n"+body("Two.lean",".EastSearch")+"\n\n"
src += body("Plateau.lean",".EastSearch")+"\n\nend EastSearch\n\n"
src += body("Growth.lean")+"\n\n"+end+"\n"
for name, data in [("Rule30DiagonalReversal.lean",src),("Rule30Submission.lean",portal(src))]:
    (OUT/name).write_text(data)
    print(name,len(data.encode()),sha(data))
heads = (HERE/"headlines.txt").read_text()
assert len(set(heads.splitlines()))==len(heads.splitlines())==20
(OUT/"headlines.txt").write_text(heads)
(OUT/"kit-headlines.txt").write_text(heads.replace("Rule30Submission.","Ruliology.CellularAutomata."))
