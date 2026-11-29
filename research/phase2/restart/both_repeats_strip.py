"""Look for a site with both temporal 00 and 11 arbitrarily late.

A calendar letter 0 bans 00 at its site, a 1 bans 11. A rejected subword
rules out every extension even with unconstrained exterior cells.
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
from claudeM5_two_certs import classes_for, heights, scc, step


def viable(word, padding=0):
    width = len(word) + 2*padding
    ban_black = sum(1 << (i + padding) for i, v in enumerate(word) if v == "1")
    ban_white = sum(1 << (i + padding) for i, v in enumerate(word) if v == "0")
    edges = []
    for row in range(1 << width):
        outputs = {step(width, a, b, row) for a in (0, 1) for b in (0, 1)}
        edges.append([v for v in outputs if not row & v & ban_black and (row | v) & ban_white == ban_white])
    groups, count = scc(edges)
    _, members = heights(edges, groups, count)
    classes = classes_for(edges, groups, count, members, width)
    for _, rows, pair in classes.values():
        if pair is not None:
            continue
        covered = 0
        for row in rows:
            covered |= row & (row >> 1)
        if covered == (1 << (width-1)) - 1:
            return True
    return False


if __name__ == "__main__":
    survivors = {"0", "1"}
    for width in range(2, 13):
        candidates = sorted(w+c for w in survivors for c in "01" if w[1:]+c in survivors)
        survivors = {w for w in candidates if viable(w)}
        print(width, len(candidates), len(survivors), " ".join(sorted(survivors)), flush=True)
        if not survivors:
            break
