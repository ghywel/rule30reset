"""Optional spacing theorem complementing two_returns.py.

In an alternating right half, from the terminal pulse of 2^23 4 to
the first pulse of a subsequent 3^17 there are >=29 sample steps
and >=4 starts of gap 5, counting the initial sample but not the final.
This does not require that the second run ends after 17 threes.
"""
from two_returns import bits, possible_ends, reach, successors
import numpy as np
from scipy import sparse


def fives(s):
    # At width >=11 the next five sampled bits are determined.  We only
    # use the low bit at each step, so zero extension is harmless.
    match = s & 1
    for i in range(5):
        y = (s << 1) ^ (s | (s >> 1))
        s = ((y << 1) | 1) ^ (y | (y >> 1))
        match &= (s & 1) == (i == 4)
    return match


def starts_of_run(candidates, w):
    # The final run is OUTSIDE the interval being lifted. Compute its
    # possible paths separately, without restricting to interval states.
    layers = [candidates[candidates % 2 == 1]]
    for bit in bits([3]*17):
        z = successors(layers[-1], w).ravel()
        layers.append(np.unique(z[z % 2 == bit]))
    live = layers[-1]
    for p in reversed(layers[:-1]):
        live = p[np.isin(successors(p, w), live, kind="sort").any(axis=1)]
    return live


def audit():
    s = np.arange(1 << 14, dtype=np.int64)
    for w in range(14,30):
        n = len(s)
        z = successors(s,w)
        idx = np.searchsorted(s,z)
        idx[(idx == n) | (s[idx % n] != z)] = n
        graph = sparse.csr_matrix((np.ones(idx.size,np.uint8),idx.ravel(),
                                   np.arange(0,idx.size+4,4)),shape=(n,n+1))[:,:n]
        graph.sum_duplicates()
        ends = np.searchsorted(s, np.intersect1d(s, possible_ends(w,[2]*23+[4])))
        forward = reach(ends,graph)
        starts = np.searchsorted(s, starts_of_run(s[forward],w))
        if w == 29:
            # Each edge costs one sample. For the second calculation, an
            # edge costs 1 iff the source begins a gap of five samples.
            dijkstra = sparse.csgraph.dijkstra
            duration = dijkstra(graph,indices=ends,min_only=True,unweighted=True)
            graph.data[:] = np.repeat(fives(s),np.diff(graph.indptr))
            count = dijkstra(graph,indices=ends,min_only=True)
            # Independent lower certificates. Along every internal edge a
            # distance label can increase by at most the edge cost.
            for label, cost in ((duration, np.ones(n)), (count, fives(s))):
                assert (label[ends] == 0).all()
                for col in idx.T:
                    ok = col < n
                    assert (label[col[ok]] <= label[ok]+cost[ok]).all()
            print(w,n,len(ends),len(starts),duration[starts].min(),count[starts].min())
            assert duration[starts].min() == 29 and count[starts].min() == 4
            return
        # Keep all windows between the end of the initial block and the
        # start of the final block. Include both possible next outer bits.
        s = s[np.intersect1d(forward,reach(starts,graph.T))]
        s = np.r_[s, s+(1 << w)]


if __name__ == "__main__":
    audit()
