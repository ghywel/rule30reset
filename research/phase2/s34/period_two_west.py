"""Read western columns under the kit's hypothetical black-first period two.

The word s gives column -1 on successive white-centre ticks. A finite
de Bruijn graph tests which omissions force s to be eventually periodic.
"""
from itertools import product


def backward(word, distance):
    east = [c for _ in word for c in (1, 0)]
    west = [c for s in word for c in (1, s)]
    for _ in range(1, distance):
        east, west = west[:-1], [n ^ (b | a) for n, b, a in zip(west[1:], west, east)]
    return west[:3]


def has_nonperiodic_path(edges):
    # Repeated deletion of sources/sinks alone would retain paths between cycles.
    # A strongly connected component admits a nonperiodic walk iff it branches.
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "modulus-two"))
    from survivor_joint_replay import components
    parts = list(components(edges))
    for part in parts:
        vertices = set(part)
        if any(sum(v in vertices for v in edges[u]) > 1 for u in part):
            return True
    return False


def classify(distance):
    count = (distance+3)//2
    words = [w for w in product((0,1), repeat=count) if all(x|y for x,y in zip(w,w[1:]))]
    states = {w:i for i,w in enumerate(sorted({w[:-1] for w in words} | {w[1:] for w in words}))}
    edges = [[[] for _ in states] for _ in range(2)]
    seen = [False,False]
    for w in words:
        trace = backward(w, distance)
        for phase in range(2):
            if trace[phase:phase+2] == [1,0]:
                seen[phase] = True
            else:
                edges[phase][states[w[:-1]]].append(states[w[1:]])
    return seen,[has_nonperiodic_path(graph) for graph in edges]


def common_calendars(start, end):
    count = (end+3)//2
    words = [w for w in product((0,1), repeat=count) if all(x|y for x,y in zip(w,w[1:]))]
    states = {w:i for i,w in enumerate(sorted({w[:-1] for w in words} | {w[1:] for w in words}))}
    records = []
    for w in words:
        falls = set()
        for d in range(start,end+1):
            trace = backward(w,d)
            falls.update((d,p) for p in (0,1) if trace[p:p+2]==[1,0])
        records.append((states[w[:-1]],states[w[1:]],falls))
    left = [()]
    for d in range(start,end+1):
        extended = []
        for word in left:
            for phase in (0,1):
                candidate = word+(phase,)
                forbidden = {(start+i,1-p) for i,p in enumerate(candidate)}
                edges = [[] for _ in states]
                for u,v,events in records:
                    if not events & forbidden:
                        edges[u].append(v)
                if has_nonperiodic_path(edges):
                    extended.append(candidate)
        left = extended
        print("through",d,"branching calendars",left,flush=True)
        if not left:
            break


if __name__ == "__main__":
    for d in range(1,23):
        seen, avoid = classify(d)
        print(d, *("forced" if not avoid[p] else "possible" if seen[p] else "absent" for p in range(2)))

    common_calendars(9, 16)
