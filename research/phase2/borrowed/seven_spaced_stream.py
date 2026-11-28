"""Extend an unresolved lifting table without storing the longest time words."""

import argparse
import json
from pathlib import Path
import subprocess

from seven_spaced_checks import FEED, JOIN, cut, ether, readings
from seven_spaced_lift import at_time, lane, minimize, refine, repeat_word, unpack_time


def finish(table, split, cache, binary, output):
    q = table['suffix']
    assert q < 2 ** (split + 1)
    lower = [(sum(((v >> k) & 1) << t for t, v in enumerate(FEED)), 28) for k in range(2)]
    packed = []
    for depth in range(split + 1):
        item = lane(q, depth, lower)
        lower = [lower[-1], item]
        packed.append(unpack_time(*item))
    base_period = max(s for _, s in lower)
    assert base_period % 64 == 0
    cache.write_bytes(b''.join(repeat_word(x, s, base_period).to_bytes(base_period // 8, 'little')
                               for x, s in lower))
    lifts = table['lifts']
    period = lifts[-1][2]
    waits = {k: set(v) for k, v in table['unresolved'].items()}
    found = table['rules']
    while any(waits.values()):
        d = len(lifts)
        # At one new diagonal the period can at most double. Collect every
        # representative of this possible refinement in a single pass.
        upper = 2 * period
        pending = refine(waits['pin'] | waits['G'], period, upper)
        times = {7 * period, 7 * upper}
        times.update(cut(3 + (r - 3) % upper) - JOIN for r in pending)
        request = ' '.join(map(str, [d - split, *sorted(times)]))
        result = subprocess.run([binary, cache], input=request, text=True, capture_output=True, check=True)
        values = {int(t): bits for t, bits in (line.split() for line in result.stdout.splitlines())}
        assert set(values) == times
        assert 7 * period % base_period == 0
        assert set(values[7 * upper]) == {'0'}
        assert '1' not in values[7 * period][:-1]
        new_period = upper if '1' in values[7 * period] else period
        waits = {k: refine(v, period, new_period) for k, v in waits.items()}
        for r in sorted(waits['pin'] | waits['G']):
            n = 3 + (r - 3) % new_period
            t = cut(n) - JOIN
            row = sum(ether(t, j) << j for j in range(JOIN))
            row |= sum(at_time(x, t) << (JOIN+j) for j, x in enumerate(packed))
            row |= int(values[t][::-1], 2) << (JOIN + split + 1)
            tr = readings(row, JOIN + d + 1)
            pin = (cut(n) + d) % 2 == 1 and tr[-1] == 0
            full = pin or ((cut(n) + d) % 2 == 0 and tr[-3] == tr[-1] == 0)
            for k, bad in [('pin', pin), ('G', full)]:
                if bad and r in waits[k]:
                    waits[k].remove(r)
                    found[k].append((new_period, r, d))
        period = new_period
        lifts.append((d, 7 * period, period, len(waits['pin']), len(waits['G'])))
        print('suffix, lift:', q, lifts[-1], flush=True)
        table['unresolved'] = {k: sorted(v) for k, v in waits.items()}
        table['rules'] = {k: minimize(v) for k, v in found.items()}
        output.write_text(json.dumps([table], indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('input', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('cache', type=Path)
    cli.add_argument('binary', type=Path)
    cli.add_argument('--split', type=int, default=45)
    opts = cli.parse_args()
    finish(json.loads(opts.input.read_text(encoding='utf-8'))[0], opts.split, opts.cache,
           opts.binary, opts.output)
