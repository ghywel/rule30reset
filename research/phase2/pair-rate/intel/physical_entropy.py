"""Certify pair entropy bounds from physical preimage multiplicities.

The only logarithms in the checker are bounded by integer arithmetic. Each
physical n-tick pair has mass m/4**n. The probability of identical readings
for two independent eastern starts with the same driver is recovered from
the pair histogram at n=L+1 by the exact recoding in K135.
"""
import argparse
import hashlib
import importlib.util
from functools import cache
from pathlib import Path

OLD = Path(__file__).resolve().parents[3] / "rule4/k83b/count-entropy.py"
spec = importlib.util.spec_from_file_location("physical_log_intervals", OLD)
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
Q = 1 << 12
P = old.PRECISION
ceil_div = old.ceil_div


@cache
def anchor(j):
    lo, hi = old.log2_integer(j)
    return lo - 12*P, hi - 12*P


def log_integer(m):
    k = m.bit_length()-1
    b = 1 << k
    j, rem = divmod(m*Q, b)
    al, ah = anchor(j)
    if rem == 0:
        return k*P+al, k*P+ah
    # ln(1+r), with 0<r=rem/(j*b)<1/Q. The fourth Taylor partial sum
    # is a lower bound and the fifth an upper bound. Bound each term outward.
    den = j*b
    u, v = rem, den
    low = high = 0
    for t in range(1, 6):
        floor, remainder = divmod(P*u, t*v)
        ceiling = floor + int(remainder != 0)
        if t % 2:
            if t != 5:
                low += floor
            high += ceiling
        else:
            low -= ceiling
            high -= floor
        u *= rem
        v *= den
    # low is nonnegative for all positive integer m in supported levels.
    assert low >= 0
    return (k*P + al + (P*low)//old.LN2[1],
            k*P + ah + ceil_div(P*high, old.LN2[0]))


def bounds(path):
    count = total = collision = weighted_lo = weighted_hi = 0
    prev = 0
    last_n = None
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        assert stream.readline().rstrip() == b"n\trows_per_word\tpair_words"
        for line in stream:
            digest.update(line.rstrip(b"\r\n") + b"\n")
            n, m, f = map(int, line.split())
            assert prev < m and f > 0 and (last_n is None or last_n == n)
            last_n, prev = n, m
            lo, hi = log_integer(m)
            weight = m*f
            total += weight
            count += f
            collision += m*weight
            weighted_lo += lo*weight
            weighted_hi += hi*weight
    n = last_n
    assert total == 4**n
    hlo = 2*n*P - ceil_div(weighted_hi, total)
    hhi = 2*n*P - weighted_lo//total
    return n, count, hlo, hhi, collision, digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("histogram", type=Path, nargs="+")
    args = parser.parse_args()
    print("n\tpair_words\tH_low\tH_high\teta_low\teta_high\tS(n-1)_numerator\tS(n-1)_denominator\thistogram_rows_sha256")
    prior = None
    for p in args.histogram:
        n, count, hlo, hhi, collision, checksum = bounds(p)
        f = old.decimal
        elo = ehi = "-"
        if prior is not None and prior[0]+1 == n:
            elo, ehi = f(hlo-prior[2]-P,False), f(hhi-prior[1]-P,True)
        print(n,count,f(hlo,False),f(hhi,True),elo,ehi,collision,2**(3*n-1),checksum,sep="\t",flush=True)
        prior = n,hlo,hhi


if __name__ == "__main__":
    main()
