"""Extract a single draft against public kit imports, without importing ring work."""
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
NS = "Ruliology.CellularAutomata.Rule30ShortPair"
IMPORTS = ("Rule30Jen", "Rule30Realization", "Rule30MultiStrainHealing",
           "Rule30HealingBound", "Rule30BlackRuns", "Rule30BinaryLimits", "Rule30CanonicalFactors")


HEADS = """outside outside_short short_iff every_fourteen onset periodic_right rhythms_exist
gap_two_short masked_short full_unfrozen pair_min unfrozen depth_pair_min depth_unfrozen
tip_min sharp sharp_at_every_depth""".split()
PUBLIC = set(HEADS + """Space Full Q tile Through History tip added Driven size words example36
LeftOf First Motion Copies Pair Short frontAt stay lanes28 keep""".split())


def part(text, begin, end=None):
    start = text.index(begin)
    stop = text.index(end, start + len(begin)) if end else len(text)
    return text[start:stop].strip()


def section(source, body):
    return f"-- From {source}.lean\nsection\n{body.strip()}\nend"


def draft():
    chunks = ["module\n\n" + "\n".join(
        f"public import Ruliology.CellularAutomata.{m}" for m in IMPORTS), f"""/-!
# Two neighbouring columns beside an eventually black left-moving diagonal

* The full-line classification and transition times are in short_iff, onset and
  periodic_right. Both possible front motions occur by rhythms_exist.
* A constant right boundary of either colour rules out the exceptional pattern.
  See pair_min, unfrozen, depth_pair_min, depth_unfrozen, sharp and sharp_at_every_depth.

Research draft by claudeM5 and gptM5. The lane argument and short-period search
are from M396–397. The rigidity, motion and two-colour wall results are from
R537 onward. See the accompanying note for prior work and precise scope.
-/
@[expose] public section
namespace {NS}
open Rule30Jen Rule30Realization"""]
    h = (PARENT / "Hearing.lean").read_text()
    chunks.append(section("Hearing", "\n\n".join([
        part(h, "private theorem twoStep", "variable {n n'"),
        part(h, "/-- All later lanes", "theorem lane_ln"),
        part(h, "private theorem peel", "/-- The same for the stationary"),
        part(h, "/-- A lane reads", "/-- What a returning last cell"),
        part(h, "theorem mul_period", "/-- **Irregular additions")
    ])))
    chunks.append(section("Outside", part((PARENT / "Outside.lean").read_text(),
                                         "/-- Rule 30 at every", "end Ruliology.")))
    l = (PARENT / "Least.lean").read_text()
    chunks.append(section("Least", part(l, "/-! ### Many words", "theorem col_rule")
                          + "\n\n" + part(l, "/-- Lanes that close after", "/-- **Beside a black wall")))
    for name in ("Rigidity", "Fast", "Unfrozen", "Growth", "Sharp", "Edge",
                 "Rhythm", "Motion", "Swing", "Genesis", "Gaps"):
        text = (HERE / (name + ".lean")).read_text()
        body = part(text, "namespace " + NS, "end " + NS).split("\n", 1)[1]
        body = body.replace(" Rule30Hearing", "").replace(" Rule30GrowingRing", "")
        if name == "Rigidity":
            body = re.sub(r"^def Full .*", "abbrev Full := Rule30HealingBound.IsR30Z",
                          body, flags=re.MULTILINE)
        if name == "Unfrozen":
            body = re.sub(r"\bpack\b", "packFive", body)
        if name == "Growth":
            # Bridge to the earlier black-only model is not needed by the kit.
            body = body[:body.index("theorem black_iff")] + part(body, "def trace", "theorem black_unfrozen")
            body = """abbrev History := Nat → Nat → Bool
abbrev tip (s : History) (t : Nat) := s t 0
""" + part(h, "/-- The cell added at tick", "theorem west_iff") + "\n\n" + body
        if name == "Edge":
            # The general witnesses below subsume the earlier compactness argument.
            body = body[:body.index("private theorem finite_edges")]
        chunks.append(section(name, body))
    text = "\n\n".join(chunks + ["end " + NS]) + "\n"
    # Earlier alternate proofs remain available in the working modules.
    for lo, hi in [("private theorem cancel'", "/-- Lane"),
                   ("private theorem two {", "private theorem left_cell"),
                   ("/-- Jen's theorem for two neighbours", "\nend\n"),
                   ("/-- First disagreement at", "/-- Read the parent"),
                   ("/-- On the whole line a short repeating pair", "\nend\n")]:
        text = text.replace(part(text, lo, hi), "")
    text = text.replace("using two with", "using twoStep with").replace("**", "")
    text = re.sub(r"\n\n\n+", "\n\n", text)
    def private(m):
        return ("" if m.group(2) in PUBLIC else "private ") + m.group(0)

    return re.sub(r"^(def|theorem|abbrev|structure|inductive) (\w+)", private, text, flags=re.M)


if __name__ == "__main__":
    sys.stdout.write(draft())
