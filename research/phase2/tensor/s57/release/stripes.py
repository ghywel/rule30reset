"""Replay the restricted witness costs. Enumerate permitted phases directly for small p."""
from pathlib import Path


def cost(p, phase):
    time = phase
    jumps = []
    for u in range(1, 2*p+1):
        top = u//2+1
        first = (u+phase) % 2
        dt = min((r-time-1) % p + 1 for r in range(first, top+1, 2))
        if dt > 1:
            jumps.append((u, dt-1))
        time += dt
    return time-phase, jumps


def check():
    original = (Path(__file__).resolve().parents[1] / "review" / "extension_cost.txt").read_text().splitlines()
    print("p, cost after first, phase 0 and phase 1")
    for e in range(1, 12):
        p = 1 << e
        for phase in (0, 1):
            c, jumps = cost(p, phase)
            assert jumps == [(2**(i+1)-1-2*phase, p-2**i) for i in range(1,e)]
            assert c == p*e+2
            if e <= 9:
                assert int(original[e].split()[4]) == c
        print(p, c, "both pass")


if __name__ == "__main__":
    check()
