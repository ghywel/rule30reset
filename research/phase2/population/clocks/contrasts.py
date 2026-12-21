"""Adversarial information tests for event codes and post-flip words."""

import runpy
from itertools import product
from pathlib import Path

base = Path(__file__)
ev = runpy.run_path(str(base.with_name("events.py")))
fn = runpy.run_path(str(base.with_name("jump.py")))
delay = runpy.run_path(str(base.parents[1] / "rain" / "flips.py"))["delays"]
tick, tagged, Record, west, descend = (
    ev["tick"],
    ev["tagged"],
    fn["Record"],
    fn["west"],
    fn["descend"],
)


def recode(s):
    x = {j for j, a in enumerate(s) if a}
    y = tick(x)
    return "".join(
        "F" if i in x ^ y else "1" if i in x else "0" for i in range(1, len(s) - 1)
    )


def check():
    for R in range(1, 65):
        p = set(range(-R - 4, 0))
        q = (p - {-1}) | set(range(1, R + 5, 2))
        p.add(4 * R + 11)
        q.add(4 * R + 11)
        xp, xq = delay(p), delay(q)
        assert all(xp[i] == xq[i] for i in range(-R - 4, R + 1))
        assert (0 in tick(p) ^ tick(tick(p))) != (0 in tick(q) ^ tick(tick(q)))
    print("Uncoloured first-clock witness through radius 64")
    by = {}
    for s in product((0, 1), repeat=7):
        pattern = recode(s)
        assert len(pattern) == 5
        p = {j for j, k in enumerate(s) if k}
        q = tick(p)
        w = tuple(int(j in q) for j in range(1, 6))
        out = recode(w)[0]
        assert by.setdefault(pattern, out) == out
    print("Three states, west 1 east 3, 128 raw words", len(by), "patterns")
    for code in ["1111001", "1111111"]:
        p = {i for i, c in enumerate(code) if c == "1"}
        y = tick(p)
        assert recode(list(map(int, code))) == "FFFFF"
        print("Five flips", code, "next centre flip", int(3 in (y ^ tick(y))))
    # The complete word map is triangular in fresh western input.
    for h in range(1, 9):
        for L in (9, 31, 66, 10**12 + 17):
            for mode in (-1, 0, 1, 2, 3):
                right = (1 << h) // 3 if mode == -1 else (37 * mode + L) % (1 << h)
                out = [
                    descend(west(x, h, L, mode), int(mode != -1), right, h)
                    for x in range(1 << h)
                ]
                assert len(set(out)) == 1 << h
                for x in range(1 << h):
                    for j in range(h):
                        d = out[x] ^ out[x ^ (1 << j)]
                        assert (d & -d) == 1 << j
    print("Triangular word maps through h=8, all five modes")
    for L in (9, 25, 10**12 + 9):
        for x in range(16):
            row = {-L - 1 - i for i in range(4) if x >> i & 1}
            assert Record(True, L).post(row, 4) == descend(west(x, 4, 9, -1), 0, 10, 4)
    print("All 16 maps agree at L=9,25,1000000000009")
    print("L=9, west input and four post-death bits, nearest or earliest first")
    for x in range(16):
        w = west(x, 4, 9, -1)
        y = descend(w, 0, 10, 4)
        print(format(x, "04b")[::-1], format(y, "04b")[::-1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
