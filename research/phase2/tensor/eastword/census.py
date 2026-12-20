"""The observed orbit and two random-row controls. Count starts, including overlaps."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from sys import argv

WORD = b"1001101000100110"
FULL = "5e5fcdd57084df4fd4763fb181e87364c92e87800821d62eb4235ce194f1e604"
SHORT = (
    "643332e300bb4c345bed3af980fff6aa2ac4d2dbe5b93da4047bcf9972d392e9",
    "b6af3472a6131d05a18a988d593f995d7579f7c7f8b6566f9625aa143cf5873f",
    "72eb379e6d08049798ae857b293d65e93b11a2ad9f9bd2b71f188ed5eeb2b007",
)


def read(path, digest):
    b = path.read_bytes()
    if sha256(b).hexdigest() != digest:
        raise ValueError(f"Wrong input {path.name}")
    return b


def starts(e):
    t = e.find(WORD)
    while t >= 0:
        yield t
        t = e.find(WORD, t+1)


def holes(n, hits):
    # Exactly u < a and 2a+168 < v, with sentinel v=n-15.
    return [(u+1, (v-169)//2)
            for u, v in zip([-1]+hits, hits+[n-15]) if 2*u+171 <= v]


def verify(e, hits, gaps):
    # Independent rolling code, then check each window directly.
    scanned = []
    word = 0
    for t, bit in enumerate(e):
        word = ((word << 1) + bit - 48) & 65535
        if t >= 15 and word == 0x9a26:
            scanned.append(t-15)
    assert scanned == hits
    j = 0
    missing = []
    for a in range((len(e)-184)//2 + 1):
        if j < len(scanned) and scanned[j] < a:
            j += 1
        if j == len(scanned) or scanned[j]+16 > 2*a+184:
            missing.append(a)
    assert missing == [x for lo, hi in gaps for x in range(lo, hi+1)]
    # Disjoint fixed-window coverage follows only if hits are far enough apart.
    assert all(y-x > 106 for x, y in zip(hits, hits[1:]))
    covered = sum(min(t, len(e)-121) - max(0, t-105) + 1 for t in hits)
    return len(missing), len(e)-120-covered


def report(label, c, e):
    n = len(e)
    h = list(starts(e))
    alt = [t for t in h if c[t:t+16] == b"10"*8]
    assert all(c[t] == 49 for t in h)
    gaps = holes(n, h)
    empty, fixed = verify(e, h, gaps)
    print(label, n, "ticks,", len(h), "hits,", len(alt), "with alternating centre")
    print("  Empty growing windows", empty, "of", (n-184)//2+1, "inclusive ranges", gaps)
    print("  Empty 121-tick windows", fixed, "of", n-120)
    print("  Closest starts (distance, first, next)", min((v-u,u,v) for u,v in zip(h,h[1:])))
    if label != "single":
        return
    print("  First hits", h[:10], "last", h[-1])
    chain = [1901547,1918173,1925279,1943557]
    assert h[h.index(chain[0]):][:4] == chain
    d = [(v-u)//2 for u,v in zip(chain,chain[1:])]
    assert all(a%2 for a in chain) and all(n > 53 and n%3 != 2 and n%2 for n in d)
    print("  Four successive odd starts",chain,"sample spacings",d)
    print("  Alternating centre", alt, "empty if required", holes(n,alt))
    print("  Start parities", Counter(t%2 for t in h))
    for b in (0, 1):
        print("  Empty for parity", b, holes(n,[t for t in h if t%2 == b]))
    print("  Simultaneous 11 at centre", sum(c[t+1]==49 for t in h))
    print("  Hits per 2^20 start positions (last bin has 241)", [sum(i<=t<i+2**20 for t in h)
                                        for i in range(0, n, 2**20)])
    print("  First hit centre", c[h[0]:h[0]+16].decode())
    for a in (111415,111416):
        print("  Boundary", a, 2*a+184, [a+t for t in starts(e[a:2*a+184])])


def main():
    b = read(Path(argv[1]), FULL)
    c, e = b[::4], b[2::4]
    assert len(e) == 12583168 and b[3::4] == b"\n"*len(e)
    assert c[1:] == bytes(48+((w ^ (x|y)) & 1)
                          for x, w, y in zip(c[:-1], b[1:-4:4], e[:-1]))
    report("single", c, e)
    for i, name in enumerate(("seed","ctrl1","ctrl2")):
        q = read(Path(argv[2])/(name+".quad"), SHORT[i])
        x, y = (bytes(48+((z >> j) & 1) for z in q) for j in (1,0))
        if not i:
            assert (x,y) == (c[:len(q)],e[:len(q)])
        report(name, x, y)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
