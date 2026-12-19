"""Independent audit of open-east certificates using actual integer rows.

Run from this directory with Python 3. Each level doubles the old candidate
rows. Edges are rebuilt from the local rule, never inferred from old edges.
The westmost cell is the most significant bit. See recurrent.md for the proof.
"""
import sys

CASES = ((7, 4), (7, 8), (7, 11), (3, 14), (7, 9))
MAX_WIDTH = 256
MAX_ROWS = 640000


def graph(clock, width, rows):
    """One full tick. Keep a target only if it is in the candidate universe."""
    ids = {key: i for i, key in enumerate(rows)}
    assert len(ids) == len(rows)
    mask = (1 << width) - 1
    edges = []
    rev = [[] for _ in rows]
    for i, (phase, r) in enumerate(rows):
        left = (clock[phase] << (width-1)) | (r >> 1)
        next_phase = (phase+1) % len(clock)
        dests = []
        for bit in range(1 if r & 1 else 2):
            right = ((r << 1) & mask) | bit
            new = left ^ (r | right)
            j = ids.get((next_phase, new))
            if j is not None:
                dests.append(j)
                rev[j].append(i)
        edges.append(dests)
    return edges, rev


def components(edges, rev):
    """Kosaraju. Negative stack indices are finish markers in the first pass."""
    seen = bytearray(len(edges))
    order = []
    todo = []
    for start in range(len(edges)):
        if seen[start]:
            continue
        todo.append(start)
        while todo:
            x = todo.pop()
            if x < 0:
                order.append(~x)
            elif not seen[x]:
                seen[x] = 1
                todo.append(~x)
                todo.extend(edges[x])
    assert len(order) == len(edges)
    for start in reversed(order):
        if not seen[start]:
            continue
        todo.append(start)
        c = []
        while todo:
            x = todo.pop()
            if seen[x]:
                c.append(x)
                seen[x] = 0
                todo.extend(rev[x])
        if len(c)>1 or start in edges[start]:
            yield c


def period(c, edges, labels, member, offset):
    """Pick an arbitrary cycle. Its shortest label period must work everywhere.

    Return 0 if the component admits aperiodic output. No graph gcd used.
    """
    for x in c:
        member[x] = 1
    path = bytearray()
    v = c[0]
    while offset[v] < 0:
        offset[v] = len(path)
        path.append(labels[v])
        v = next(w for w in edges[v] if member[w])
    cycle = path[offset[v]:]
    step = (cycle+cycle).find(cycle, 1)
    assert step > 0 and len(cycle)%step == 0
    for x in c:
        offset[x] = -1
    offset[v] = 0
    todo = [v]
    while todo:
        x = todo.pop()
        if labels[x] != cycle[offset[x]]:
            return 0
        t = (offset[x]+1) % step
        for y in edges[x]:
            if member[y]:
                if offset[y] < 0:
                    offset[y] = t
                    todo.append(y)
                elif offset[y] != t:
                    return 0
    return step


def inspect(clock, width, rows):
    edges, rev = graph(clock, width, rows)
    labels = bytes(clock[t] | (r >> (width-1)) for t,r in rows)
    member = bytearray(len(rows))
    offset = [-1]*len(rows)
    survivors = []
    bad = 0
    locked = {}
    for c in components(edges, rev):
        p = period(c, edges, labels, member, offset)
        if p:
            locked[p] = locked.get(p,0)+1
        else:
            bad += 1
            survivors.extend(rows[i] for i in c)
        for x in c:
            member[x] = 0
    return survivors, bad, locked


def audit(b, q):
    # Start at a black tick to exercise the opposite phase convention.
    clock = [1]*b + [0]*q
    survivors = [(t,0) for t in range(b+q)]
    for w in range(1, MAX_WIDTH+1):
        if len(survivors)*2 > MAX_ROWS:
            print(f'Cap {b},{q} before width {w}', file=sys.stderr)
            return
        rows = [(t,2*r+a) for t,r in survivors for a in (0,1)]
        survivors, bad, locked = inspect(clock, w, rows)
        print(f'{b},{q},{w},{len(rows)},{len(survivors)},{bad},' +
              ' '.join(f'{p}:{n}' for p,n in sorted(locked.items())), flush=True)
        if bad == 0:
            return


if __name__ == '__main__':
    print('b,q,width,candidates,variable_vertices,variable_components,locked_periods_ticks')
    for args in CASES:
        audit(*args)
