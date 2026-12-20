"""Two nonoverlapping copies of H cannot occur in one alternating right half.
H = 3^17 5 or 2^23 4, with digits measuring gaps in white samples.
The last pulse of the first copy may be the first pulse of the second.

Run with python3 two_returns.py (NumPy and SciPy). No seed restrictions.
"""
import numpy as np
from scipy import sparse
from scipy.sparse.csgraph import breadth_first_order


def successors(states, width):
    # Low bits are +1 through +W. The two free bits are +W+1,+W+2
    # on the same white-centre row. The next centre is black.
    x = states[:, None] + (1 << width) * np.arange(4, dtype=np.int64)
    y = (x << 1) ^ (x | (x >> 1))
    return (((y << 1) | 1) ^ (y | (y >> 1))) % (1 << width)


def bits(gaps):
    for d in gaps:
        yield from [0]*(d-1) + [1]


def possible_ends(width, gaps):
    # Overestimate arbitrary endpoints, without restricting the unknown past.
    # Start all pulsing windows at width min(17,W), widen by one unspecified
    # outer cell per gap until at width W. Projection preserves all true paths.
    w = min(width, 17)
    s = np.arange(1, 1 << w, 2, dtype=np.int64)
    for d in gaps:
        if w < width:
            s = np.r_[s, s+(1 << w)]
            w += 1
        for bit in bits([d]):
            z = successors(s, w).ravel()
            s = np.unique(z[z % 2 == bit])
    assert w == width
    return s


def reach(starts, graph):
    # A temporary source points to all starting vertices.
    n = graph.shape[0]
    row = sparse.csr_matrix((np.ones(len(starts),np.uint8), starts,
                             [0,len(starts)]), shape=(1,n))
    g = sparse.bmat([[graph, None], [row, sparse.csr_matrix((1,1), dtype=np.uint8)]],
                    format="csr")
    return breadth_first_order(g, n, return_predecessors=False)[1:]


def check(gaps, target):
    # Suppose two copies exist. Keep the interval from the *end* of the first
    # to the *end* of the second, endpoints included. Every projected vertex
    # is both reachable from and can reach some possible endpoint. Induction
    # never removes any vertex on this hypothetical interval.
    s = np.arange(1 << 14, dtype=np.int64)
    for w in range(14, target+1):
        n = len(s)
        z = successors(s,w)
        idx = np.searchsorted(s,z)
        idx[(idx == n) | (s[idx % n] != z)] = n
        graph = sparse.csr_matrix((np.ones(idx.size,np.uint8),idx.ravel(),
                                  np.arange(0,idx.size+4,4)),shape=(n,n+1))[:,:n]
        ends = np.searchsorted(s,np.intersect1d(s,possible_ends(w,gaps)))
        forward = reach(ends,graph)
        if w == target:
            # The complete second copy must lie in the surviving interval.
            f = forward[s[forward] % 2 == 1]
            for bit in bits(gaps):
                f = np.unique(idx[f])
                f = f[f < n]
                f = f[s[f] % 2 == bit]
            print(gaps[0],w,n,len(ends),len(forward),len(f))
            assert not len(f)
            return
        s = s[np.intersect1d(forward,reach(ends,graph.T))]
        s = np.r_[s, s+(1 << w)]


if __name__ == "__main__":
    check([3]*17+[5],23)
    check([2]*23+[4],32)
