"""R555. Compare three sufficient tests on the same maximal 31-wave matches.

Only the prediction uses a restricted window. Verification evolves the entire single seed.
"""

import re
from functools import lru_cache
from pathlib import Path

M = "0000111010110111110011000101001"
# Read the kernel-checked table in order of (phase, next bit).
src = Path(__file__).with_name("Speed.lean").read_text()
D = list(
    map(int, src.split("def west ", 1)[1].split("[", 1)[1].split("]", 1)[0].split(","))
)
assert len(D) == 62 and max(D) == 46


def costs(p):
    return D[2 * (p % 31) : 2 * (p % 31) + 2]


@lru_cache(None)
def phase_border(p, h):
    """First unprotected index relative to the end of a match. Cap at that end."""
    u = min(13 * i + min(costs(p + i)) for i in range(4))
    for j in range(max(-h, -((4 * h + 46) // 13)), 0):
        if 13 * j + 4 * h + max(costs(p + j + 17 * h)) >= u:
            return j
    return 0


def search(n=8192, minimum=12):
    patterns = [M[i:] + M[:i] for i in range(31)]
    key = {s[:5]: i for i, s in enumerate(patterns)}
    assert len(key) == 31 and 5 <= minimum <= 31
    find = re.compile("(?=(" + "|".join(s[:minimum] for s in patterns) + "))").finditer
    # In each flag, compare with the same starting match. A site counts at most once
    # per test over the survey, including when it receives several certificates.
    labels = (
        "uniform vs cone",
        "uniform vs one step",
        "phase vs cone",
        "phase vs one step",
    )
    totals = [0] * 4
    centre = [0] * 4
    pending = {}
    best = [(), ()]
    positives = []
    count = 0
    longest = ()
    x = 1
    for t in range(n):
        s = format(x, "0" + str(2 * t + 1) + "b")[::-1]
        for j, (bit, flags) in pending.pop(t, {}).items():
            assert s[t + j] == bit
            for k in range(4):
                if flags >> k & 1:
                    totals[k] += 1
                    centre[k] += int(j == 0)
        for hit in find(s):
            a = hit.start()
            p = key[s[a : a + 5]]
            if a > 0 and s[a - 1] == M[p - 1]:
                continue
            b = a + minimum
            while b < len(s) and s[b] == M[(p + b - a) % 31]:
                b += 1
            count += 1
            longest = max(longest, (b - a, -t, a - t, p))
            guard = b
            for h in range(1, min(b - a, n - t)):
                if M[(p + guard - 1 - a + 17 * (h - 1)) % 31] == "0":
                    guard -= 1
                lo = max(a + h, b - h)
                uniform = b - (4 * h + 46) // 13
                stop = b + phase_border((p + b - a) % 31, h)
                assert stop >= uniform
                if stop <= lo:
                    continue
                if stop > guard:
                    best[1] = max(
                        best[1],
                        (
                            stop - max(guard, lo),
                            -t,
                            a - t,
                            b - t,
                            p,
                            h,
                            guard - t,
                            stop - t,
                        ),
                    )
                best[0] = max(
                    best[0], (stop - lo, -t, a - t, b - t, p, h, lo - t, stop - t)
                )
                dest = pending.setdefault(t + h, {})
                for i in range(lo, stop):
                    bit = M[(p + i - a + 17 * h) % 31]
                    flags = (1 if i < uniform else 0) | 4
                    if i >= guard:
                        flags |= flags << 1
                        if i == t:
                            positives.append((t + h, t, a - t, b - t, p, h, bit))
                    old, mask = dest.get(i - t, (bit, 0))
                    assert old == bit
                    dest[i - t] = (bit, flags | mask)
        x = (x << 2) ^ ((x << 1) | x)
    assert not pending
    print(
        "rows", n, "matches >=", minimum, count, "longest (length,-t,x,phase)", longest
    )
    for label, all_sites, mid in zip(labels, totals, centre):
        print(label, all_sites, "centre", mid)
    print("best phase (gain,-t,a,b,p,h,old,new)", best)
    print(
        "first centre gains over one step (target,t,a,b,p,h,bit)", sorted(positives)[:3]
    )


if __name__ == "__main__":
    search()
    search(minimum=10)
