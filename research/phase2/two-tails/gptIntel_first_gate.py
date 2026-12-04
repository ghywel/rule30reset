"""First opening of K122's gate with three complete ether rings. Python 3.

Run with a scratch directory and a period, or use --prepare to emit CNF alone.
The SAT cone contains all east cells through 4*n+8 at time zero. The two
gate bits are never simultaneously white at earlier gate ticks, and are
both white at the chosen tick. A SAT model is replayed by scalar Rule 30.
An UNSAT proof is written in text LRAT for independent checking.
"""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import subprocess


ETHER = '0000111' * 3


def formula(n, initial=ETHER):
    width = 4 * n + 8
    assert len(initial) <= width
    row = list(range(1, width + 1))
    variables = width
    clauses = [[i if bit == '1' else -i] for i, bit in enumerate(initial, 1)]
    for t in range(4 * n + 1):
        if t == 4 * n:
            clauses.extend([[-row[6]], [-row[7]]])
            break
        if t % 4 == 0:
            clauses.append([row[6], row[7]])
        nxt = []
        for index, (middle, right) in enumerate(zip(row, row[1:])):
            variables += 1
            nxt.append(variables)
            inputs = [row[index - 1], middle, right] if index else [middle, right]
            for bits in itertools.product((0, 1), repeat=len(inputs)):
                a, b, c = bits if index else (1 - t % 2, *bits)
                output = a ^ (b | c)
                clause = [-v if bit else v for v, bit in zip(inputs, bits)]
                clauses.append(clause + [variables if output else -variables])
        row = nxt
    header = f'p cnf {variables} {len(clauses)}\n'
    return header + ''.join(' '.join(map(str, cl)) + ' 0\n' for cl in clauses)


def replay(east, n, initial=ETHER):
    assert east.startswith(initial)
    # Nine more ticks let us check the kick that the open gate suppresses.
    # Cells beyond the original cone are fixed white for this particular model.
    row = [int(digit) for digit in east] + [0] * 10
    openings, kicks = [], []
    for t in range(4 * n + 10):
        if t % 4 == 0 and t <= 4 * n:
            assert row[:6] == [0, 0, 0, 0, 1, 1]
            if row[6:8] == [0, 0]:
                openings.append(t // 4)
        if t % 2:
            kicks.append(row[0])
        left = [int(t % 2 == 0)] + row
        row = [a ^ (b | c) for a, b, c in zip(left, row, row[1:])]
    assert openings == [n]
    assert kicks == [1, 0] * (n + 2) + [0]


def digest(path):
    with path.open('rb') as stream:
        checksum = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            checksum.update(chunk)
        return checksum.hexdigest()


def run(directory, n, prepare, rings=3, relay=False):
    directory.mkdir(parents=True, exist_ok=True)
    initial = '0000111' * rings + ('00001100' if relay else '')
    stem = directory / f'{"relay" if relay else "first-gate"}-{rings}-{n}'
    cnf = stem.with_suffix('.cnf')
    cnf.write_bytes(formula(n, initial).encode('ascii'))
    result = {'rings': rings, 'period': n, 'cnf_sha256': digest(cnf)}
    if prepare:
        return result
    proof = stem.with_suffix('.lrat')
    solver = os.getenv('CADICAL', 'cadical')
    solved = subprocess.run([solver, '-q', '--lrat', '--no-binary', str(cnf), str(proof)],
                            capture_output=True, text=True)
    if solved.returncode == 10:
        black = {int(v) for line in solved.stdout.splitlines() if line.startswith('v ')
                 for v in line[2:].split() if int(v) > 0}
        east = ''.join('1' if j in black else '0' for j in range(1, 4 * n + 9))
        replay(east, n, initial)
        result.update(status='SAT', east=east, first_open=4*n, first_missing_kick=4*n+9)
    elif solved.returncode == 20:
        for name, marker in [('cake_lpr', 's VERIFIED UNSAT'), ('lrat-check', 'VERIFIED')]:
            checked = subprocess.run([os.getenv(name.upper().replace('-', '_'), name),
                                      str(cnf), str(proof)], capture_output=True, text=True)
            if checked.returncode != 0 or marker not in checked.stdout:
                raise RuntimeError((checked.stdout, checked.stderr))
        result.update(status='UNSAT', lrat_sha256=digest(proof), lrat_bytes=proof.stat().st_size)
    else:
        raise RuntimeError((solved.returncode, solved.stdout, solved.stderr))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('period', type=int)
    parser.add_argument('--rings', type=int, default=3)
    parser.add_argument('--relay', action='store_true',
                        help='fix the next gate to its opening row 00001100')
    parser.add_argument('--prepare', action='store_true')
    args = parser.parse_args()
    print(json.dumps(run(args.directory, args.period, args.prepare,
                         args.rings, args.relay), indent=2))
