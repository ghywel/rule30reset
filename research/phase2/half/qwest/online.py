"""Check the streaming western column algorithm against every prefix of direct rows."""
import numpy as np


def check(rows, stop, cadence):
    # x = -d. On the west, explicit[d] is needed only for 1 <= d < m.
    explicit = np.zeros(stop, dtype=np.int64)
    truth = np.zeros_like(explicit)
    P = 32
    S, F = [0]*P, [0]*P
    w = K = 0
    m = 1
    for t in range(stop):
        if t == stop//2:
            P *= 2
            S, F, phase = S+S, F+F, phase+phase
        if t % cadence == 0:
            delta = rows[t] ^ rows[t+P]
            wnew = min(t, (delta & -delta).bit_length()-1)
            assert wnew >= w
            w = wnew
            # The first w bits evolve autonomously. Remember a cycle in absolute phases.
            phase = [rows[t+(r-t)%P] for r in range(P)]
        assert K <= w
        if t:
            if K == w:
                # Column -m has K earlier ticks, all certified. Count this tick explicitly.
                assert m == t-w
                explicit[m] = S[m%P]
                m += 1
            else:
                # One longer prefix is now certified. Only one new diagonal is needed.
                for r in range(P):
                    S[r] += 2*((phase[(K+r)%P] >> K) & 1)-1
                K += 1
                for r in range(P):
                    F[r] += S[(r-K)%P]**4
        n = t+1
        assert K == n-m and K <= w
        raw = np.frombuffer(rows[t].to_bytes((2*t+8)//8, 'little'), dtype='u1')
        west = np.unpackbits(raw, bitorder='little')[:t][::-1].astype('i8')*2-1
        explicit[1:m] += west[:m-1]
        truth[1:n] += west
        assert np.array_equal(explicit[1:m], truth[1:m])
        assert F[n%P] == int((truth[m:n]**4).sum())
    print('online checks',stop,'cadence',cadence,'final certified',K,'explicit west',m-1)


if __name__ == '__main__':
    stop = 2048
    rows = [1]
    for _ in range(stop+64):
        x = rows[-1]
        rows.append((x<<2) ^ (x | (x<<1)))
    for cadence in (1, 7, 97, 512):
        check(rows, stop, cadence)
