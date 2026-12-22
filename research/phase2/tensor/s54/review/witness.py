"""claudeM5 (M325): genuine eastern rows that read 1001 between white stretches inside Condrey's component A.

usage: python3 -I witness.py

Each row is an integer with site +1 in bit 0. The centre is supplied as 0111 0111 ..., white at ticks 0, 4, 8, ...
Sample k is site +1 at tick 4k. The script recomputes A (the 20-cell prefixes reachable both ways with 825650 under
four updates with c = 0, 1, 1, 1 and free incoming bits), then simulates each row directly and checks that

  * the samples are 0^a 1001 0^b, and
  * the 20-cell prefix at every sample lies in A.

The cells beyond each integer are not part of the witness. The run is repeated with eight random fillings of them,
and the readings and prefixes must not change.
"""
import random

import numpy as np

if not __debug__:
    raise SystemExit("assertions required")

ROWS = {
    (28, 28): 73403913712941516741728035139436084442697993794943798773067240304789110581042,
    (40, 40): 20450518267377450345954439082964273206638006652370639154,
    (60, 28): 2528575671635119631827510194072487143475458765278145712055304498,
    (28, 128): int('172903190795925690157192061753309798032897822640832727095684925053735272673973280089205078557853'
                   '119831244559873151748589339283346662701593904892950555564319217767238166503141665648822536787922'
                   '377010'),
    (56, 128): int('630307280277568613463887685617830720209902491086896666347383372864307926298925582419060154405311'
                   '085840611905608921769207047884135809642244249151646294242391010700327381636295714284584104499424'
                   '293338500543323846530910038774277511474'),
}

N = 1 << 20


def block(v):
    for i in range(4):
        v = ((v << 1) | (1 if i else 0)) ^ (v | (v >> 1))
    return v


def component():
    x = np.arange(N, dtype=np.int64)
    succ = np.stack([block(x | (z << 20)) & (N - 1) for z in range(16)], 1)
    fwd = np.zeros(N, bool)
    fwd[825650] = True
    front = np.array([825650])
    while len(front):
        y = np.unique(succ[front].ravel())
        y = y[~fwd[y]]
        fwd[y] = True
        front = y
    back = np.zeros(N, bool)
    back[825650] = True
    while True:
        new = back | back[succ].any(1)
        if (new == back).all():
            break
        back = new
    a = fwd & back
    assert a.sum() == 14179
    return a


def readings(row, samples):
    """Explicit rows: cell i of the list is site i+1; the wall is the centre at site 0."""
    out, prefixes = [], []
    for t in range(4 * (samples - 1) + 1):
        if t % 4 == 0:
            out.append(row[0])
            prefixes.append(sum(c << j for j, c in enumerate(row[:20])))
        wall = 0 if t % 4 == 0 else 1
        p = [wall] + row
        row = [p[i] ^ (p[i + 1] | p[i + 2]) for i in range(len(row) - 1)]
    return out, prefixes


A = component()
rng = random.Random(54)
for (a, b), x in ROWS.items():
    word = [0] * a + [1, 0, 0, 1] + [0] * b
    n = len(word)
    width = 20 + 4 * (n - 1)
    cells = x.bit_length()
    base = None
    for trial in range(9):
        tail = [0] * width if trial == 0 else [rng.getrandbits(1) for _ in range(width)]
        row = [(x >> j) & 1 if j < cells else tail[j] for j in range(width)]
        got = readings(row, n)
        if base is None:
            base = got
        assert got == base, 'the reading depends on cells beyond the witness'
    out, prefixes = base
    assert out == word
    assert all(A[v] for v in prefixes)
    print(f'{a} whites, 1001, {b} whites: {n} samples, every prefix in A, {cells} cells, unchanged under 8 random tails')
