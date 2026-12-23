"""Check the integral linear span of three-row word counts from one seed."""
from itertools import product
from math import gcd
from sympy import Matrix, gcdex

WORDS = [''.join(w) for k in range(1, 5) for w in product('01', repeat=k)]
FREE = '0 00 000 010 0000 0010 0100 0110'.split()
BASE = [0, 1] + [2 + 30*i + WORDS.index(w)
                 for i in range(3) for w in (FREE if i == 0 else FREE[2:])]


def tick(s):
    p = '00' + s + '00'
    return ''.join(str(int((a == '1') ^ ('1' in (b, c))))
                   for a, b, c in zip(p, p[1:], p[2:]))


def vector(s):
    return [sum(s.startswith(w, i) for i in range(len(s))) for w in WORDS]


def measurements():
    s, x, a, total = '1', 1, 0, 0
    rows = []
    for j in range(90):
        u = tick(s)
        v = tick(u)
        assert x == int(s, 2)
        for expected in (u, v):
            x ^= (x << 1) | (x << 2)
            assert int(expected, 2) == x
        assert a == 2*j*(j+1) - total
        if j >= 4:
            assert all(w.startswith('110') for w in (s, u, v))
            assert s.endswith('001') and u.endswith('111') and v.endswith('001')
            rows.append([1, j] + vector(s) + vector(u) + vector(v) + [j*(j-1)//2, a])
        total += s.count('1') + u.count('1')
        a += sum((s[k:k+4] == '0000') - (s[k:k+4] == '1001') for k in range(len(s)))
        s = v
    return Matrix(rows)


def certify(data, cols):
    """Two-sided verification by exact matrix products, including all 92 columns."""
    x = data[:, cols]
    k = len(cols)
    inv = Matrix.zeros(k, data.rows)
    g = 0
    for i in range(data.rows - k + 1):
        sub = x[i:i+k, :]
        det = int(sub.det(method='bareiss'))
        if gcd(g, det) == g:
            continue
        a, b, h = map(int, gcdex(g, det))
        assert a*g + b*det == h
        inv *= a
        inv[:, i:i+k] += b * det * sub.inv()
        g = h
        print('columns', k, 'j', 4+i, 'to', 3+i+k, 'det', det, 'gcd', g)
        if g == 1:
            break
    assert g == 1 and all(z.is_Integer for z in inv) and inv*x == Matrix.eye(k)
    basis = inv*data
    assert x*basis == data
    if cols[-1] == 93:
        assert basis[-1, :] == Matrix.eye(data.cols)[-1, :]
        print('isolated change of A, all other coordinates exactly zero')
    return basis


if __name__ == '__main__':
    data = measurements()
    assert data.shape == (86, 94)
    print('Original signed minors', *(int(data[i:i+22, BASE].det(method='bareiss')) for i in (0, 4)))
    certify(data[:, :92], BASE)
    certify(data, BASE + [92, 93])
