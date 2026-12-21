"""Independent forward test with actual finite rows and prescribed centres."""
from random import Random
from itertools import product
from unittest.mock import patch as replace
from partition import clauses, partition, upper
from prefix import costs, counterexample

# Wolfram rule number, with 100 weighted 4, 010 weighted 2, and 001 weighted 1.
RULE = [(30 >> i) & 1 for i in range(8)]


def patch(east, prefix, j, word):
    """Realize 1^prefix word, check the full trace and return sites -j through j."""
    last = prefix + 2*j
    target = ((1 << prefix)-1) | (word << prefix)
    # Determine the +1 column with a driven boundary. Time zero is bit zero.
    initial = east << (last+1)
    right = 0
    for t in range(last+1):
        right |= (east & 1) << t
        east = ((east << 1) | ((target >> t) & 1)) ^ (east | (east >> 1))
    # Reconstruct successively further western columns up to their last needed time.
    centre = target
    for i in range(last+1):
        initial |= (centre & 1) << (last-i)
        centre, right = ((centre >> 1) ^ (centre | right)) & ((1 << (last-i))-1), centre
    # Fresh ordinary forward evolution with no boundary driver.
    x = initial
    for t in range(last+1):
        assert (x >> last) & 1 == (target >> t) & 1
        if t == prefix+j:
            result = (x >> (last-j)) & ((1 << (2*j+1))-1)
        x = (x << 1) ^ (x | (x >> 1))
    return result


def certificates():
    # The six clauses for the first gate must permit just the right truth table.
    gate = list(clauses({}))[1:7]
    for l, c, r, y in product((0,1), repeat=4):
        values = {1:l, 2:c, 3:r, 259:y}
        holds = all(any(values[abs(a)] == (a > 0) for a in clause) for clause in gate)
        assert holds == (RULE[4*l+2*c+r] == y)
    with replace('pathlib.Path.read_text', return_value='0'):
        try:
            partition()
        except AssertionError:
            pass
        else:
            raise AssertionError('accepted an incomplete partition')
    from pathlib import Path
    read = Path.read_text
    def damaged(path):
        s = read(path)
        return s.rstrip().rsplit('\n', 1)[0] if path.suffix == '.rup' else s
    with replace('pathlib.Path.read_text', damaged):
        try:
            list(upper(19))
        except AssertionError:
            pass
        else:
            raise AssertionError('accepted a missing last clause')
    print('Transition truth table and two negative controls passed')


def check():
    assert __debug__
    assert all(RULE[i] == ((i >> 2) ^ bool(i & 3)) for i in range(8))
    certificates()
    assert costs(0)[0][3:5] == (0, 0)
    # Re-solve with neither tree nor Wade bound. Test both sides of each cutoff.
    bounds = [0]
    for k, h in enumerate([9,18,27,36,44,53], 1):
        bounds.append(9*k+1)
        assert counterexample(k, h-1, bounds) is not None
        assert counterexample(k, h, bounds) is None
        bounds[k] = h
    print('Independent search agrees on H(1)..H(6)')
    rng = Random(338)
    cases = 0
    for k, _, _, low, high, x in costs(30):
        for j in (2*k-1, 2*k):
            size = high+2*j+8
            stripe = 2 * ((4**size-1)//3)
            a = patch(stripe, low-1, j, 0)
            b = patch(x, low-1, j, 0)
            assert (a ^ b) >> (j+1), (k, j, low, x)
            # At a sufficient prefix, change the entire east, or just one bit.
            # For small j exercise the reverse implication with every free suffix.
            seeds = [0, 1 << j, stripe, stripe >> 1, x, x ^ (1 << rng.randrange(size)),
                     rng.getrandbits(size), rng.getrandbits(size)]
            words = range(1 << (2*j+1)) if j <= 4 else [0, (1 << (2*j+1))-1,
                    rng.getrandbits(2*j+1), rng.getrandbits(2*j+1)]
            images = set()
            for word in words:
                images.add(patch(0, high, j, word))
                assert len({patch(y, high, j, word) for y in seeds}) == 1
                cases += len(seeds)
            assert len(images) == len(set(words))
    print('60 direct one-tick failures of eastern uniqueness with an all-white suffix')
    print(cases, 'forward checks at sufficient lengths, including every suffix for j <= 4')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    check()
