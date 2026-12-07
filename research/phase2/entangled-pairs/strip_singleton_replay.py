"""Independent whole-row and scalar replay of the frozen singleton test."""
import collections
import json
import sys
from pathlib import Path

MASK = 2**64-1
WARM, SCORED = 512, 8192
AGES = (16384, 131072)


def mix(z):
    z &= MASK
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)


def rule(row):
    return (row << 1) ^ (row | (row >> 1))


def model():
    counts = collections.defaultdict(lambda: [0, 0])
    ticks = SCORED+1
    pad = (ticks//64+2)*64
    size = (2*pad+17+63)//64
    for stream in range(32):
        row = int.from_bytes(b"".join(
            mix(0xc821c08bfa03867b+0x9e3779b97f4a7c15*((stream<<32)+k+1)).to_bytes(8, "little")
            for k in range(size)), "little")
        h = 0
        for t in range(SCORED):
            w, b = (row>>pad)&1, (row>>(pad+1))&1
            h = ((h<<2)|(2*w+b))&65535
            row = rule(row)
            answer = (row>>(pad+1))&1
            for k in range(1,min(t+1,8)+1):
                counts[k, h%4**k][answer] += 1
    return counts


def windows():
    last = AGES[-1]+WARM+SCORED
    pad = last+32
    row = 1<<pad
    result = {a: [] for a in AGES}
    for t in range(last+1):
        for a in AGES:
            if a <= t <= a+WARM+SCORED:
                result[a].append((row>>(pad-16))&131071)
        row = rule(row)
    return result


def replay(raw_path):
    table = model()
    exported = {(r["row"],r["gap"]): r for r in map(json.loads, raw_path.read_text().splitlines())}
    for a, rows in windows().items():
        checksum = 0xcbf29ce484222325
        for row in rows:
            checksum = ((checksum^row)*0x100000001b3)&MASK
        for d in (1,4,8,12,16):
            states = set(range(2**(d-1)))
            first = None
            history = []
            hits = 0
            for t in range(WARM+SCORED):
                west, east = (rows[t]>>(16-d))&1, rows[t]>>16
                if first is None and len(states)==1:
                    first = t
                neighbours = {(v>>(d-2)) if d>1 else west for v in states}
                confident = len(neighbours)==1
                direct = (rows[t]>>15)&1
                if confident:
                    near, = neighbours
                    assert near == direct
                    history.append(2*near+east)
                    history = history[-8:]
                else:
                    history = []
                guess = 0
                if east and confident:
                    guess = 1-direct
                else:
                    for k in range(len(history),0,-1):
                        code = sum(x*4**j for j,x in enumerate(reversed(history[-k:])))
                        n0,n1 = table[k,code]
                        if n0+n1>=16:
                            guess = int(n1>n0)
                            break
                answer = rows[t+1]>>16
                hits += (t>=WARM and guess==answer)
                new = set()
                for v in states:
                    k = (v>>(d-2)) if d>1 else west
                    if east and k==answer:
                        continue
                    lattice = west|(v<<1)|(east<<d)
                    new.add((rule(lattice)>>1)%(1<<(d-1)))
                states = new
            got = exported[a,d]
            assert first==got["first_unique_tick"] and hits==got["correct"]
        print(f"{a}: 17-site checksum {checksum:x}; all five acquisition times and scores agree")


if __name__ == "__main__":
    replay(Path(sys.argv[1]))
