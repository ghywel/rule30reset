"""Check the two essay computations from Rule 30's truth table. Optional WL comparison."""
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def cell(a, b, c):
    return (30 >> (4*a + 2*b + c)) & 1


def shrink(row):
    return [cell(*q) for q in zip(row, row[1:], row[2:])]


def death(word):
    seen = set()
    while any(word):
        if tuple(word) in seen:
            return "never"
        seen.add(tuple(word))
        word = shrink(word[-1:] + word + word[:1])
    return len(seen)


def bits(word):
    return [int(c) for c in word]


def panel(edit):
    x = bits("000011")
    row = [x[j % 6] for j in range(-26, 27)]
    row[26] = edit
    out = []
    for t in range(14):
        out.append(row[13-t:40-t])
        row = shrink(row)
    return out


def locations(word, last):
    # First difference at zero. At the extinction tick t the region
    # strictly west of -t is white by locality. Cover -t through last,
    # varying every free input bit in its backward cone.
    x = bits(word)
    t = death(x)
    assert isinstance(t, int) and last >= -t
    result = {}
    for suffix in product((0, 1), repeat=last+t):
        row = [x[j % len(x)] for j in range(-2*t, 0)] + [1-x[0]] + list(suffix)
        for _ in range(t):
            row = shrink(row)
        e = row.index(1) - t
        result[e] = result.get(e, 0) + 1
    print(f"{word} at tick {t}, first edge site and number of suffixes = {result}")
    return set(result)


panels = [panel(0), panel(1)]
assert panels[0][9] == [1]*27 and panels[0][10] == [0]*27
assert panels[1][10].index(1) - 13 == -5
dates = [death(list(w)) for w in product((0, 1), repeat=6)]
assert death(bits("000011")) == 10
assert [i for i, t in enumerate(dates) if t == "never"] == [0b010101, 0b101010]
print("Six-site ring, 62 die and only 010101 and 101010 remain nonwhite.")
assert locations("000011", -5) == {-5}
assert locations("100", 0) == {-1, 0}

if "--wl" in sys.argv:
    draft = Path(__file__).with_name("essay-draft.md").read_text()
    cells = re.findall(r'^```wl\n(.*?)^\x60\x60\x60', draft, re.M | re.S)
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp)/"examples.wl"
        output = Path(tmp)/"values.json"
        script.write_text(";\n".join(c.rstrip() for c in cells[:2]) + ';\nExport["' + str(output) +
                          '", {panels, dates}, "RawJSON"];\n')
        subprocess.run(["wolframscript", "-file", script], check=True)
        assert json.loads(output.read_text()) == [panels, dates]
    print("Essay Wolfram code agrees at every displayed cell (756) and every ring date (64).")
