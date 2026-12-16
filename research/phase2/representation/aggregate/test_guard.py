"""An explicit simulator as both a restricted interval oracle and a control.
Only the test harness sees the entire masks or the true terminal row.
"""
from guard import certify, resolve
from check import weight

N = 1024


def run():
    rows = [1]
    for _ in range(N):
        row = rows[-1]
        rows.append(row ^ ((row << 1) | (row << 2)))
    masks = [x & ~(x << 1) & (x << 2) for x in rows[:-1]]

    def read(t,l,u):
        return weight(masks[t] & ((1 << u)-(1 << l)))

    for g in (1, 3, 5, 8, 12):
        resolved = 0
        facts = 0
        total = 0
        first = None
        for n in range(g, N+1):
            bit, link, omitted = certify(n, g, read)
            real = (rows[n] >> n) & 1
            if bit is None:
                for i in range(1, g+1):
                    colour = (rows[n] >> (n-i)) & 1
                    assert resolve(link, i, colour) == real
                    facts += 1
                if first is None:
                    first = n, link, real
            else:
                resolved += 1
                assert bit == real
            if n == N:
                total = sum(min(2*t+1,n) for t in range(n))
        print("guard", g, "determined", resolved, "of", N+1-g,
              "verified links", facts, "first tie", first,
              "at final horizon omitted", omitted, "of", total)


if __name__ == "__main__":
    run()
