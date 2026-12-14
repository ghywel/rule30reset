"""Exact correction births in Rule 30 without time stepping. Python 3.10+.

Input bit j = cell j positions to the left of a common right bound R.
Output bit j = new correction at R+h-j on tick h >= 1, not accumulated error.
Polynomials are sets of pairs (a,b) for C(r,a) C(t,b) mod 2.
r+1 is emission time, t is observation time, h=t+1.
"""
import argparse
from functools import lru_cache

ONE = {(0, 0)}


def toggle(p, term):
    if term in p:
        p.remove(term)
    else:
        p.add(term)


def mul(p, q):
    """Lucas multiplication, with parity cancellation."""
    if len(p) * len(q) > 100_000:
        cols = 1 << max(b for terms in (p, q) for _, b in terms).bit_length()
        rows = 1 << max(a for terms in (p, q) for a, _ in terms).bit_length()
        if rows * cols <= min(1 << 24, len(p) * len(q)):
            return packed_product(p, q, rows * cols, cols)
    out = set()
    for a, b in p:
        for c, d in q:
            toggle(out, (a | c, b | d))
    return out


@lru_cache(maxsize=32)
def stages(n):
    """Lower half of each aligned block, for parallel subset XOR."""
    masks = []
    step = 1
    while step < n:
        mask = (1 << step) - 1
        span = step * 2
        while span < n:
            mask |= mask << span
            span *= 2
        masks.append((step, mask))
        step *= 2
    return masks


def packed_product(p, q, n, cols):
    """OR convolution by the self-inverse subset transform over GF(2)."""
    def pack(terms):
        buf = bytearray((n + 7) // 8)
        for a, b in terms:
            k = a * cols + b
            buf[k // 8] |= 1 << (k % 8)
        return int.from_bytes(buf, 'little')

    def transform(w):
        for step, mask in stages(n):
            w ^= (w & mask) << step
        return w

    product = transform(transform(pack(p)) & transform(pack(q)))
    out = set()
    for i, byte in enumerate(product.to_bytes((n + 7) // 8, 'little')):
        while byte:
            out.add(divmod(i * 8 + byte.bit_length() - 1, cols))
            byte ^= 1 << (byte.bit_length() - 1)
    return out


def integrate(p):
    """XOR over u = r+1,...,t-1 of p(r,u)."""
    out = set()
    for a, b in p:
        toggle(out, (a, b + 1))
        toggle(out, (a | (b + 1), 0))
        toggle(out, (a | b, 0))
    return out


def collect(kernel, earlier):
    """XOR over r = 0,...,t-1 of kernel(r,t) * earlier(r)."""
    out = set()
    for a, b in kernel:
        for _, c in earlier:
            toggle(out, (0, ((a | c) + 1) | b))
    return out


def trace(x, width):
    """Physical prefix as univariate functions of time. No time iteration."""
    out = []
    far = near = set()
    for j in range(width):
        forcing = near ^ far ^ mul(near, far)
        here = {(0, b + 1) for _, b in forcing}
        if x >> j & 1:
            here.add((0, 0))
        out.append(here)
        far, near = near, here
    return out


def emitted(base, k):
    """Yield a single depth-k pulse's response at depths k,k+1,..."""
    far, near = set(), ONE
    yield near
    for j in range(k + 1, len(base)):
        drive = (near ^ far ^ mul(near, far) ^ mul(near, base[j-2])
                 ^ mul(far, base[j-1]))
        far, near = near, integrate(drive)
        yield near


def compile_births(x, flips, depth):
    """Return binomial supports at depths 0..depth for all positive ticks."""
    if min(x, flips, depth) < 0:
        raise ValueError("use nonnegative masks and depth")
    base = trace(x, depth)
    births = [set() for _ in range(depth + 1)]
    # Pair products of the true damage, then of each original single flip.
    for mask in [flips] + [1 << k for k in range(depth) if flips >> k & 1]:
        alt = trace(x ^ mask, depth)
        w = [a ^ b for a, b in zip(alt, base)]
        for j in range(2, depth + 1):
            births[j] ^= mul(w[j-1], w[j-2])
    # Once k is reached, all its incoming contributions are final.
    for k in range(2, depth - 1):
        if not births[k]:
            continue
        flow = emitted(base, k)
        prev = next(flow)
        for j, here in enumerate(flow, start=k + 2):
            births[j] ^= collect(mul(prev, here), births[k])
            prev = here
    return [{b for _, b in p} for p in births]


def evaluate(supports, h):
    if h < 1:
        raise ValueError("a new correction requires h >= 1")
    t = h - 1
    return sum((sum((b & t) == b for b in p) & 1) << j
               for j, p in enumerate(supports))


def period(p):
    return 1 << max(p, default=0).bit_length()


def next_birth(p, h):
    """First positive emission tick strictly after h. None if never."""
    if h < 0:
        raise ValueError("negative tick")
    if not p:
        return None
    length = period(p)
    offset = h % length  # first eligible parent time is h
    cycle = h - offset
    if not offset:
        return h + min(p) + 1
    while offset < length:
        block = offset & -offset
        low = block - 1
        residual = set()
        for b in p:
            if b & ~low & ~offset == 0:
                toggle(residual, b & low)
        if residual:
            return cycle + offset + min(residual) + 1
        offset += block
    return cycle + length + min(p) + 1


def natural(age, depth):
    """Initial single-seed row and its true changes with R=age+1."""
    if age < 0:
        raise ValueError("age must be nonnegative")
    table = [{b for _, b in p} for p in trace(1, depth + 1)]
    x = (evaluate(table, age + 1) << 1) & ((1 << (depth + 1)) - 1)
    return x, x ^ evaluate(table, age + 2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tick", type=int, help="elapsed ticks from the chosen initial pair")
    parser.add_argument("--depth", type=int, default=12, help="maximum depth from right edge")
    parser.add_argument("--age", type=int, default=0, help="initial age of natural seed changes")
    parser.add_argument("--masks", type=lambda x: int(x, 0), nargs=2, metavar=("X", "FLIPS"),
                        help="explicit base and flip masks instead, right bound R=0")
    args = parser.parse_args()
    if args.tick < 1 or args.depth < 0 or args.age < 0:
        parser.error("tick must be positive, depth and age nonnegative")
    if args.masks is None:
        x, flips = natural(args.age, args.depth)
        right = args.age + 1
    else:
        x, flips = args.masks
        right = 0
    support = compile_births(x, flips, args.depth)
    mask = evaluate(support, args.tick)
    print("depth  period  birth  site  next_tick  binomial indices at tick-1")
    for j, terms in enumerate(support):
        print(f"{j:5} {period(terms):7} {mask >> j & 1:6} {right + args.tick - j:5}",
              next_birth(terms, args.tick) or "never", sorted(terms))


if __name__ == "__main__":
    main()
