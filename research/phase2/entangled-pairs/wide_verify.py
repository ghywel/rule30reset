"""Scalar check of the wide scanner, plus replay of all recorded witnesses."""
import argparse
import csv
import io
import json
from pathlib import Path
import random
import subprocess
import tempfile

RADIUS = 131072
TICKS = 384
PERIODS = (1, 3, 7)


def busy(word):
    tail = word[-32:]
    return len({tail[i:i+4] for i in range(29)}) >= 10


def rows_from_csv(data):
    return [{key: (value if key == "region" else int(value)) for key, value in row.items()}
            for row in csv.DictReader(io.StringIO(data))]


def synthetic_check(exe):
    radius, ticks = 12, 80
    rng = random.Random(431)
    cols = {x: [rng.randrange(2) for _ in range(ticks)] for x in range(-radius, radius+1)}
    for x, start, end, period, mask in [(-12, 1, 79, 1, 1), (3, 3, 70, 3, 5), (9, 10, 73, 7, 71)]:
        for t in range(start, end):
            cols[x][t] = cols[0][t] ^ (mask >> (t % period) & 1)
    with tempfile.TemporaryDirectory() as tmp:
        data = Path(tmp)/"test.bin"
        packed = [sum(c[t] << (x+radius) for x, c in cols.items()) for t in range(ticks)]
        data.write_bytes(b"".join(v.to_bytes((2*radius+8)//8, "little") for v in packed))
        for p in PERIODS:
            found = rows_from_csv(subprocess.check_output([exe, data, str(radius), str(ticks), str(p)],
                                                          encoding="ascii"))
            candidates = {r: {} for r in ("all", "inner", "centre")}
            for x, left in cols.items():
                for y, right in cols.items():
                    if y <= x:
                        continue
                    mismatch = [a ^ b for a, b in zip(left, right)]
                    length = p
                    for t in range(p, ticks):
                        length = length + 1 if mismatch[t] == mismatch[t-p] else p
                        if length < 32 or not all(busy(tuple(v[t-31:t+1])) for v in (left, right)):
                            continue
                        regions = ["all"]
                        if x >= -(radius//8) and y <= 3*radius//4:
                            regions.append("inner")
                        if 0 in (x, y):
                            regions.append("centre")
                        for region in regions:
                            record = candidates[region]
                            record[length] = max(y-x, record.get(length, 0))
            for region, record in candidates.items():
                best = 0
                expected = []
                for length, distance in sorted(record.items(), reverse=True):
                    if distance > best:
                        best = distance
                        expected.append((length, distance))
                assert [(r["length"], r["gap"]) for r in found if r["region"] == region] == expected


def replay(directory):
    result = []
    for kind in ("singleton", "fair", "iid"):
        data = (directory / f"{kind}.bin").read_bytes()
        stride = (2*RADIUS+8)//8
        assert len(data) == TICKS*stride

        def column(x, start, end):
            byte, bit = divmod(x+RADIUS, 8)
            return "".join(str(data[t*stride + byte] >> bit & 1) for t in range(start, end+1))

        for p in PERIODS:
            for record in rows_from_csv((directory/f"{kind}-{p}.csv").read_text()):
                end = record.pop("end_offset")
                length, x, y = record["length"], record["x"], record["y"]
                start = end + 1 - length
                u, v = column(x, start, end), column(y, start, end)
                mask = "".join(str(int(a)^int(b)) for a, b in zip(u, v))
                assert 0 <= start <= end < TICKS and -RADIUS <= x < y <= RADIUS
                assert len(u) == length and y-x == record["gap"] and busy(u) and busy(v)
                assert mask[p:] == mask[:-p]
                if record["region"] == "inner":
                    assert -RADIUS//8 <= x < y <= 3*RADIUS//4
                if record["region"] == "centre":
                    assert 0 in (x,y)
                least = next(k for k in range(1,p+1) if mask[k:] == mask[:-k])
                result.append(dict(kind=kind, start=start+(RADIUS if kind=="singleton" else 0),
                                   mask=mask[:least], left=u, right=v, **record))
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scratch", type=Path)
    ap.add_argument("executable", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    synthetic_check(args.executable)
    records = replay(args.scratch)
    args.output.write_text(json.dumps(records, indent=2)+"\n", encoding="utf-8", newline="\n")
    print(f"All synthetic frontiers and {len(records)} published witnesses passed.")
