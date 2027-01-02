"""Regenerate Waves.lean on stdout. The proofs check the trees, not this search."""

from itertools import product

# shift, space word, memory for cycle, full memory, twice the escape rate,
# cycle encoded by 1 + displacement
CASES = [
    (3, "000101101001111", 3, 10, 9, "000201"),
    (4, "000010011111", 2, 2, 16, "0002002011"),
    (4, "00011011001011101", 2, 10, 9, "00002"),
]


def graph(s, word, width):
    """Find candidate edges backwards as in the S75 search.

    Children start at their first difference. Solve for the preceding row from
    two freely supplied bits at its right. A matching carry in the unchanged
    west ensures that the rest of this predecessor matches there too.
    """
    n = len(word)
    w = list(map(int, word))
    g = {
        (p, (1 - c,) + v): set()
        for p, c in enumerate(w)
        for v in product((0, 1), repeat=width - 1)
    }
    for dst in g:
        p, u = dst
        for a, b in product((0, 1), repeat=2):
            x = {width - 1: a, width: b}
            for j in range(width - 1, -n - 6, -1):
                y = u[j] if j >= 0 else w[(p + j) % n]
                x[j - 1] = y ^ (x[j] | x[j + 1])
                if j < 0 and all(x[i] == w[(p + i - s) % n] for i in (j - 1, j)):
                    break
            else:
                raise ValueError("No matching carry")
            start = next(
                i for i in range(j + 1, width + 1) if x[i] != w[(p + i - s) % n]
            )
            assert start <= 1
            src = (
                (p - s + start) % n,
                tuple(x[i] for i in range(start, start + width)),
            )
            g[src].add((dst, -start))
    assert all(g.values())
    return g


def cycle(g, steps):
    """Greatest invariant set with the specified steps, without incoming trees."""
    h = len(steps)
    states = {(u, i) for u in g for i in range(h)}
    while True:
        live = {
            (u, i)
            for u, i in states
            if all(d == steps[i] and (v, (i + 1) % h) in states for v, d in g[u])
        }
        reached = {(v, (i + 1) % h) for u, i in live for v, d in g[u]}
        if states == live & reached:
            break
        states = live & reached
    assert states and len(dict(states)) == len(states)
    return dict(states)


def labels(s, word, short, width, push, code):
    g = graph(s, word, width)
    on = cycle(graph(s, word, short), [int(c) - 1 for c in code])
    tags = {(p, x): on[p, x[:short]] for p, x in g if (p, x[:short]) in on}
    waiting = {
        u: [(v, d) for v, d in g[u] if v not in tags] for u in g if u not in tags
    }
    costs = dict.fromkeys(waiting, 0)
    for _ in range(len(costs) + 1):
        new = {
            u: max([0] + [push - 2 * d + costs[v] for v, d in edges])
            for u, edges in waiting.items()
        }
        if new == costs:
            break
        costs = new
    else:
        raise ValueError("positive-cost cycle")
    tags.update({u: v + len(code) for u, v in costs.items()})
    return tags


def trees(word, tags):
    def gen(p, w):
        if (p, w) in tags:
            return tags[p, w]
        a, b = (gen(p, w + (v,)) for v in (0, 1))
        return a if a == b and isinstance(a, int) else (a, b)

    return [gen(p, (1 - int(x),)) for p, x in enumerate(word)]


def render(t):
    if isinstance(t, int):
        return f"(d {t})"
    return f"(b {render(t[0])} {render(t[1])})"


def lean(case):
    s, word, _, _, push, code = case
    tags = labels(*case)
    n = len(word)
    print(f"/-- {word} in increasing site order. -/")
    print(f"def wave{n} : Table where")
    print(f"  n := {n}\n  word := {int(word[::-1], 2)}\n  s := {s}\n  h := {len(code)}")
    print(f"  k := [{','.join(code)}]\n  wind := {len(code) - sum(map(int, code))}")
    print(f"  push := {push}\n  cap := {max(tags.values()) - len(code)}")
    print("  trees := [\n    " + ",\n    ".join(map(render, trees(word, tags))) + "]")
    print(
        f"\ntheorem checked{n} : Checked wave{n} := by\n  unfold Checked\n  decide +kernel\n"
    )


if __name__ == "__main__":
    print("""import Fronts
namespace Moving
private abbrev d := Tree.done
private abbrev b := Tree.ask
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
""")
    for case in CASES:
        lean(case)
    print("end Moving")
