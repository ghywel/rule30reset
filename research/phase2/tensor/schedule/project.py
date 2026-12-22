"""How many original 20-site windows can recur with infinitely many black samples?
Auxiliary check. NumPy and SciPy. Run with assertions enabled.
"""
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from late_entry import block


def adjacency(ids, w):
    rows, cols = [], []
    for outside in range(16):
        images = block(ids | (outside << w)) & ((1 << w) - 1)
        j = np.searchsorted(ids, images)
        i = np.flatnonzero((j < len(ids)) & (ids[np.minimum(j,len(ids)-1)] == images))
        rows.append(i.astype(np.int32))
        cols.append(j[i].astype(np.int32))
    r, c = np.concatenate(rows), np.concatenate(cols)
    return csr_matrix((np.ones(len(r),dtype=np.uint8), (r,c)),shape=(len(ids),len(ids)))


def recurrent(ids, w):
    edges = adjacency(ids, w)
    _, label = connected_components(edges, directed=True, connection='strong')
    count = np.bincount(label)
    contains_black = np.bincount(label,weights=ids & 1) > 0
    loop = count > 1
    loop[label[edges.diagonal() != 0]] = True
    return ids[(loop & contains_black)[label]]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("assertions required")
    ids = np.arange(1 << 20,dtype=np.uint64)
    print('width, candidates, retained, black, projected to 20, black projected to 20')
    for w in range(20,33):
        if w>20:
            ids = np.concatenate((ids,ids+(1<<(w-1))))
        n = len(ids)
        ids = recurrent(ids,w)
        proj = np.unique(ids & ((1<<20)-1))
        print(w,n,len(ids),int((ids&1).sum()),len(proj),int((proj&1).sum()),flush=True)
    assert (len(ids),int((ids&1).sum())) == (794849,102258)
    assert (len(proj),int((proj&1).sum())) == (5728,716)
