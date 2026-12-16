"""R221. Read the 15 seed flips of the frozen M282 experiment in its frame."""
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "damage-pyramid"))
from damage import F, bit, val


def replay():
    counts, examples = Counter(), {}
    seed = 1
    for age in range(1, 801):
        seed = F(seed)
        if age not in (200, 400, 800):
            continue
        for depth in (5, age // 2, age, 3 * age // 2, 2 * age - 5):
            a, b = seed, seed ^ (1 << depth)
            for tick in range(1500):
                K = (a ^ b).bit_length() - 1
                w, black = (a, b) if bit(b, K) else (b, a)
                u, v = F(a), F(b)
                J = (u ^ v).bit_length() - 1
                r = K + 1 - J
                # Compute the predicted colour from the old B triple.
                s = bit(black, J) ^ (bit(black, J - 1) | bit(black, J - 2))
                reverse = (val(u) > val(v)) != (val(a) > val(b))
                assert reverse == bool(s ^ (r & 1))
                counts[r, reverse] += 1
                if r in (2, 3):
                    assert bit(w, K - 1) and not (bit(black, K - 1) or bit(black, K - 2))
                    assert reverse == (bit(black, K - 3) if r == 2 else
                                       not (bit(black, K - 3) or bit(black, K - 4)))
                    word = lambda row: ''.join(str(bit(row, K-i)) for i in range(-1, 5))
                    sample = (tick, age, depth, K, word(w), word(black))
                    examples[r, reverse] = min(sample, examples.get((r, reverse), sample))
                a, b = u, v
    assert sum(counts.values()) == 22500
    print('r kept reversed')
    for r in sorted({r for r, _ in counts}):
        print(r, counts[r, False], counts[r, True])
    print('r reversed tick age initialDepth K W B (sites -1..4)')
    for (r, reverse), example in sorted(examples.items()):
        print(r, int(reverse), *example)


if __name__ == '__main__':
    replay()
