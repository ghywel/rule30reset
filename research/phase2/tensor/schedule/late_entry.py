"""Sharp first entry in the 0111 four-tick width-20 component. Python 3 + NumPy.
All computations are over finite sets. No solver or external file is needed.
Site +1 is bit zero. The drive starts at its single white phase.
"""
import numpy as np

N = 1 << 20
MASK = N - 1
BLOCKS = 31


def block(x):
    for drive in (0, 1, 1, 1):
        x = ((x << 1) | drive) ^ (x | (x >> 1))
    return x


def closure(seeds, step):
    s = seeds.copy()
    while True:
        larger = s | step(s)
        if np.array_equal(s, larger):
            return s
        s = larger


def graph():
    # Unrestricted graph on all 20-bit prefixes. No precomputed safe set.
    vertices = np.arange(N, dtype=np.uint32)
    edges = np.array([block(vertices | (e << 20)) & MASK for e in range(16)])

    def pre(s):
        return np.logical_or.reduce([s[row] for row in edges])

    def post(s):
        out = np.zeros(N, dtype=bool)
        for row in edges:
            out[row[s]] = True
        return out

    root = vertices == 825650
    past = closure(root, pre)
    a = past & closure(root, post)
    transient = past & ~a
    assert (past.sum(), a.sum(), transient.sum()) == (592631, 14179, 578452)
    print('ancestors, component, strictly before', past.sum(), a.sum(), transient.sum())

    # Outside past no edge leads inside. Find all outside states with any
    # black sample reachable, including their own. Repeatedly remove sinks.
    live = closure((~past) & ((vertices & 1) != 0), lambda s: (~past) & pre(s))
    sizes = []
    while live.any():
        sizes.append(int(live.sum()))
        live = live & pre(live)
        assert len(sizes) <= 18
    assert len(sizes) == 18
    print('outside ancestors, vertices with black still possible', sizes)

    # cones[i] overapproximates the 20-prefix i blocks before a transient.
    # Every predecessor of a transient is transient, by reachability.
    assert not (pre(transient) & ~transient).any()
    cones = [transient]
    for _ in range(BLOCKS):
        cones.append(pre(cones[-1]))
    print('20-bit look-ahead', [int(s.sum()) for s in cones])
    return a, transient, cones


def permit(x, width, layer):
    """A wider guess must agree with an earlier layer on every shared site."""
    w, choices = layer
    m = (1 << min(width, w)) - 1
    return np.isin(x & m, choices & m, kind='sort')


def sweep(previous):
    # previous[n] is a superset of the prefixes possible at block n
    # along any single genuine orbit meeting the chosen constraints.
    # Every necessary condition survives both passes, even when the
    # independent choices across adjacent blocks fail to glue globally.
    width, x = previous[0]
    layers = []
    for n, constraint in enumerate(previous):
        x = x[permit(x, width, constraint)]
        if not len(x):
            print('empty forward layer', n)
            return None
        if n == len(previous) - 1:
            layers.append((width, x))
            break
        # Vary the number of retained sites to keep the finite sets small.
        # All new bits are branched both ways. No sampling or truncation
        # of the number of candidates, even if this exceeds the budget.
        while width < 56 and (width < 24 or len(x) <= 8000):
            x = np.concatenate([x, x | (1 << width)])
            width += 1
            x = x[permit(x, width, constraint)]
        # Only the low width - 4 bits of the image are independent of
        # unseen cells. This is the only block transition used.
        assert 24 <= width <= 56
        y = block(x) & ((1 << (width - 4)) - 1)
        keep = permit(y, width - 4, previous[n + 1])
        layers.append((width, x[keep]))
        width, x = width - 4, np.unique(y[keep])

    for n in reversed(range(len(previous) - 1)):
        width, x = layers[n]
        y = block(x) & ((1 << (width - 4)) - 1)
        x = x[permit(y, width - 4, layers[n + 1])]
        if not len(x):
            print('empty backward layer', n)
            return None
        layers[n] = (width, x)
    print('widths', [w for w, _ in layers])
    print('sizes', [len(x) for _, x in layers])
    return layers


def inside_slips(a, layers):
    # Require A through j+35 inclusive. Carry the observed sample word
    # alongside the states. All dropped bits lie outside the valid cone.
    width, x = layers[-1]
    active = {'': x}
    for offset in range(6, 36):
        nxt = {}
        count = sum(map(len, active.values()))
        extra = min(56 - width, max(0, (250000 // count).bit_length() - 1))
        assert 24 <= width + extra <= 56
        new_bits = np.arange(1 << extra, dtype=np.uint64) << width
        for label, states in active.items():
            for bit in (0, 1):
                choices = states[(states & 1) == bit]
                if not len(choices):
                    continue
                if offset < 35:
                    all_inputs = (choices[:, None] | new_bits).ravel()
                    outputs = block(all_inputs) & ((1 << (width + extra - 4)) - 1)
                    choices = np.unique(outputs[a[outputs & MASK]])
                if len(choices):
                    nxt[label + str(bit)] = choices
        active = nxt
        width += extra - 4

    # For each possible suffix at offsets 20..35 provide a physical witness.
    witnesses = {
        '0000000001001000': 9931871463521967279117665730346927274535393729250582481994939965372294107119410636054,
        '0000000001010000': 1346680454824398,
        '0000010010000000': 2489595235544,
        '0000010100000000': 255977144408,
        '0000100100100000': 269808387294937550,
        '1001010000000001': 9833306297052376,
    }
    assert set(active) == {'01' + '0' * 12 + s for s in witnesses}
    seen = set()
    for suffix, seed in witnesses.items():
        x = seed
        path = []
        for _ in range(67):
            path.append(x & MASK)
            x = block(x)
        j = next(i for i, p in enumerate(path) if a[p])
        assert j >= 24 and a[path[j:j+36]].all()
        word = ''.join(str(p & 1) for p in path[j:j+36])
        assert word == '01001001' + '0' * 12 + suffix
        slip = next(i for i in range(8) if word[i] != word[i+28])
        seen.add(slip)
        print('suffix, seed, entry, first slip offset', suffix, seed, j, slip)
    assert seen == {0, 1, 3, 7}



def main():
    a, transient, cones = graph()
    layers = [(20, np.flatnonzero(s).astype(np.uint64)) for s in reversed(cones)]
    for round_number in range(1, 9):
        print('sweep', round_number)
        layers = sweep(layers)
        if layers is None:
            break
    assert layers is None


    # First entry j >= 24 and at least seven visits, including entry.
    # At j - 24, ..., j - 1 every prefix must still be strictly before A.
    # At j, ..., j + 6 each prefix must belong to A.
    window = list(reversed(cones[:24])) + [a] * 7
    layers = [(20, np.flatnonzero(s).astype(np.uint64)) for s in window]
    for _ in range(5):
        layers = sweep(layers)
        assert layers is not None
    words = [np.unique(x & MASK).tolist() for w, x in layers]
    forced = [405560, 856505, 19406, 323640, 702905, 771022,
              50744, 663993, 47054, 726072, 394809]
    assert words[18:29] == [[v] for v in forced]
    print('forced 20-bit prefixes at offsets -6 to 4', forced)

    # Read the samples at offsets -22 through 5. Continue from the
    # last layer at offset 6 with no further residence requirement.
    samples = [set(int(i & 1) for i in opts) for opts in words[2:-1]]
    width, x = layers[-1]
    for offset in range(6, 20):
        assert width >= 1 and len(x)
        samples.append(set(np.unique(x & 1).tolist()))
        while width < 56 and len(x) < 100000:
            x = np.concatenate([x, x | (1 << width)])
            width += 1
        assert width >= 5
        x = np.unique(block(x) & ((1 << (width - 4)) - 1))
        width -= 4
    pattern = '001' * 10 + '0' * 12
    assert samples == [{int(d)} for d in pattern]
    print('forced samples at offsets -22 to 19', pattern)

    slips = [(i-22, pair) for i,pair in enumerate(zip(pattern,pattern[28:]))
             if pair[0] != pair[1]]
    assert [i for i,_ in slips] == [-21,-20,-17,-14,-11]
    print('changes 28 blocks apart inside the record', slips)

    inside_slips(a,layers)

    # All witnesses are driven finite easts. Each enters and later
    # exits A. None claims recurrence, or origin in a singleton.
    def witness(seed, j, exit_at, first):
        x = seed
        path = []
        for _ in range(max(exit_at + 1, j + 21)):
            path.append(x & MASK)
            x = block(x)
        assert transient[path[:j]].all() and a[path[j:exit_at]].all()
        assert not a[path[exit_at]] and not transient[path[exit_at]]
        assert path[j] == first
        if j >= 24 and exit_at >= j + 7:
            assert path[j - 6:j + 5] == forced
            assert ''.join(str(y & 1) for y in path[j - 22:j + 20]) == pattern
        else:
            assert ''.join(str(y & 1) for y in path[j - 22:j + 20]) != pattern
        print('seed, first entry, first exit, entry prefix', seed, j, exit_at, first)
        return (path[j - 23] & 1, path[j + 20] & 1)

    witness(328466612686, 31, 53, 50744)
    witness(39209403003, 23, 76, 575032)
    witness(275868002, 24, 30, 980409)
    witness(9931871463521967279117665730346927274535393729250582481994939965372294107119410636054, 31, 72, 50744)
    witness(269808387294937550, 31, 119, 50744)
    assert witness(4418612937, 24, 47, 50744) == (0, 0)
    assert witness(16047073240, 24, 43, 50744) == (1, 1)


if __name__ == '__main__':
    main()
