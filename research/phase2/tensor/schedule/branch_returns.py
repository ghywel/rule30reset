"""Rule 30, prescribed alternating centre starting white. Python 3, standard library.
The bit of weight 1 represents site +1. Samples occur at even physical ticks."""
from itertools import product

PIVOT = 22119
WORDS = ('555553', '555355')


def readings(gaps):
    return '1' + ''.join('0'*(int(g)-1) + '1' for g in gaps)


def check(condition):
    if not condition:
        raise AssertionError('Return test failed')


def possible_starts(w, n):
    """Width w, with the first n sites matching the pivot."""
    return set(range(PIVOT % (1 << n), 1 << w, 1 << n))


def jump(states, w, steps=56):
    """An even number of physical steps. One fresh bit at +w+1 each tick, no other constraints."""
    top = 1 << (w-1)
    for t in range(steps):
        new = set()
        for x in states:
            y = (((x << 1) | (t & 1)) ^ (x | (x >> 1))) & (2*top-1)
            new.add(y)
            if not x & top:  # only then can +w+1 influence +w
                new.add(y ^ top)
        states = new
    return states


def strip_test(w, first, counts):
    pivot = possible_starts(w, 18)
    states = possible_starts(w, first)
    sizes = [len(states)]
    for _ in counts[1:]:
        prev = states
        states = jump(states, w) & pivot
        sizes.append(len(states))
    print(f'Width {w}, initial match {first}, counts at 56-tick intervals {sizes}')
    check(sizes == counts)
    if states:
        check(states == prev)  # actual set equality, not just equal counts


def replay(x, n):
    """Finite right side, scalar rule table, dependency cone ending at +18."""
    row = [(x >> j) & 1 for j in range(n+18)]
    windows = []
    for t in range(n+1):
        windows.append(sum(int(v) << i for i,v in enumerate(row[:18])))
        parent = [t&1] + row
        row = [(30 >> (4*l + 2*m + r)) & 1
               for l,m,r in zip(parent, parent[1:], parent[2:])]
    return windows


def projections(x, bits, ends=False):
    seq = replay(x, 56 * len(bits))
    check(''.join(str(v & 1) for v in seq[::2]) ==
          readings(''.join(WORDS[int(c)] for c in bits)))
    if ends:
        check(seq[0] == seq[-1] == PIVOT)


def access():
    # Starting at the kit's entry window, now allow the entire tail to vary.
    # The 18-bit access path takes 26 sample intervals in the original graph.
    for w, first in [(19,52),(20,58)]:
        states = set(range(49415, 1 << w, 1 << 18))
        pivot = possible_starts(w, 18)
        for t in range(0, first, 2):
            check(not (states & pivot))
            states = jump(states, w, 2)
        check(states & pivot)
        print(f'Width {w}, first possible pivot on an even date {first}')
    visits = replay(0xa0d24f732de2c00c107, 58)
    check(visits[0] == 49415 and visits[-1] == PIVOT)
    print('Genuine first pivot at tick 58 replayed from entry window 49415.')


def kit_words():
    # The two control lists in Rule30GateTrapBranching.block at kit 89a5cce.
    for row, gaps in zip([
        [1,2,2,2,1,3,3,3,3,3,3,3,1,2,1,3,1,3,3,2,3,1,2,1,2,3,3,3],
        [3,3,1,2,1,3,1,3,3,2,3,1,2,1,2,3,3,3,1,2,2,2,1,3,3,3,3,3]
    ], WORDS):
        x = PIVOT
        word = '1'
        for z in row:
            for phase in [0,1]:
                u = x | (((z >> (1-phase)) & 1) << 18)
                x = (((u << 1) | phase) ^ (u | (u >> 1))) % (1 << 18)
            word += str(x & 1)
        check(x == PIVOT and word == readings(gaps))
        print('Kit gap word',gaps,word)


def witnesses():
    # Each separate observed word with both endpoint windows.
    projections(0x3fffff07afc96205667, '0', True)
    projections(0x3fffffffcffcffc5667, '1', True)
    print('Both single projected loops with the pivot at each end replayed.')
    # Removing one of the last required bits makes each triple possible.
    for ns,x in [((14,18,18),0x3324924924924918328b6532cc2579667),
                 ((18,17,18),0x13fffffffffffffcc1c9cfe485d105667),
                 ((18,18,17),0x3fffffffffffffffffffffed3cffc5667)]:
        obs = replay(x,112)[::56]
        check(all((v^PIVOT) % (1 << n) == 0 for v,n in zip(obs,ns)))
        print(f'Widths {ns} replayed, full 18-bit windows {obs}')
    # All orders of three words as site +1 samples, with the pivot dropped.
    xs = [0xfffffffffffffffffffffffffffffffe7fffffffffe7e7,
          0xfffffffffffffffffffffffffffffe7e7fffffffffe7e7,
          0xffffffffffffffffffffffffe7c0ffffffffffffffe7e7,
          0xffffffffffffffffffffffffffffffffffffffffffe7e7,
          0x86db6db6db6db6db3fdc9d7e15c20bddb98975e7,
          0x27fffffffffffffffffffffffff8327eb53081667,
          0xc8a488a2f116372bbcb,
          0xc92492492492492484c447ac01e4e073986c24b]
    for s,x in zip(product('01', repeat=3),xs):
        projections(x,s)
    print('All eight three-word projections replayed with no pivot requirement.')


if __name__ == '__main__':
    kit_words()
    access()
    strip_test(28,18,[1024,150,146,146])
    strip_test(29,18,[2048,147,0])
    strip_test(29,15,[16384,147,0])
    witnesses()
