"""Build or audit the 19 near single-spike tables of K92.5.B.

Build both C++ helpers with C++20 and optimisation (-mpclmul is optional
for the streamer). The output directory holds tables for the share-scratch
packet; it should live outside the checkout.
"""

import argparse
import json
from pathlib import Path
import subprocess

from seven_spaced_checks import cut, failures, readings, seed
from seven_spaced_lift import solve
from seven_spaced_stream import finish


def certificate(table):
    lifts = table['lifts']
    assert not any(table['unresolved'].values())
    lines = [f"{table['suffix']} {len(lifts)}", ' '.join(str(v[2]) for v in lifts)]
    for name in ('pin', 'G'):
        entries = table['rules'][name]
        lines.append(str(len(entries)))
        lines.extend(' '.join(map(str, rule)) for rule in entries)
    return '\n'.join(lines) + '\n'


def first_offset(table, name, n):
    (delta,) = [d for m, r, d in table['rules'][name] if n % m == r]
    return delta


def audit(table, k, verifier, target):
    text = certificate(table)
    assert table['suffix'] == 1 << k
    (target / f'{k}.cert').write_text(text, encoding='utf-8')
    replay = subprocess.run([verifier], input=text, text=True, capture_output=True, check=True)
    print(replay.stdout.strip(), flush=True)
    (target / f'{k}-verified.txt').write_text(replay.stdout, encoding='utf-8')
    # Every member of the documented small interval by a second representation:
    # directly evolve the physical row, including the small exceptional cases.
    for n in range(1, 132):
        tr = readings(seed(n, 1 << k), cut(n) + 62)
        pin, _, full = failures(tr, 0, 0)
        if n < 3:
            expected = ((15 if k == 1 else 9, 8) if n == 1 else (15, 15))
        else:
            expected = tuple(cut(n) + first_offset(table, name, n) for name in ('pin', 'G'))
        assert (pin, full) == expected, (k, n, pin, full, expected)
    # Alter the last digit of the lag of the earliest pin-failure rule.
    corrupt = json.loads(json.dumps(table))
    corrupt['rules']['pin'][0][2] += 1
    negative = subprocess.run([verifier], input=certificate(corrupt), text=True, capture_output=True)
    assert negative.returncode and 'wrong first failure' in negative.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target', type=Path)
    parser.add_argument('verifier', type=Path)
    parser.add_argument('--build', metavar='STREAMER', type=Path,
                        help='generate fresh tables; without this option, audit existing JSON')
    args = parser.parse_args()
    args.target.mkdir(exist_ok=True, parents=True)
    for k in range(1, 20):
        path = args.target / f'spike-{k}.json'
        if args.build:
            table = solve(1 << k, {5: 54, 14: 53}.get(k, 49))
            if any(table['unresolved'].values()):
                finish(table, 45, args.target / 'lower.bin', args.build, path)
            path.write_text(json.dumps([table], indent=2) + '\n', encoding='utf-8')
        (table,) = json.loads(path.read_text(encoding='utf-8'))
        audit(table, k, args.verifier, args.target)


if __name__ == '__main__':
    main()
