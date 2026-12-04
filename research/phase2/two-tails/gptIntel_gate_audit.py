"""Independent finite checks for K122. Run with Python 3.10+.

gate: each bit in a Python integer is a different complete eastern filling.
rhythm DIR: produce CNFs, checked proofs, and scalar-replayed SAT witnesses.
DIR is scratch storage. Requires cadical, cake_lpr and drat-trim on PATH.
"""
import argparse
import hashlib
import json
import shutil
import subprocess
from pathlib import Path


def bit_planes(width):
    cases = 1 << width
    planes = []
    for site in range(width):
        span = 1 << site
        word = ((1 << span) - 1) << span
        span *= 2
        while span < cases:
            word |= word << span
            span *= 2
        planes.append(word)
    return planes, (1 << cases) - 1


def tick(row, boundary):
    return [left ^ (middle | right)
            for left, middle, right in zip([boundary] + row, row, row[1:])]


def gate():
    planes, all_cases = bit_planes(12)
    row = [0, 0, 0, 0, all_cases, all_cases] + planes
    opened = all_cases ^ (planes[0] | planes[1])
    tables = [
        (all_cases ^ opened, ['000011', '1001100', '111101', '000001', '000011']),
        (opened, ['00001100', '1001101', '1111001', '0000111', '000110',
                  '10110', '1010', '001', '01', '0']),
    ]
    errors = []
    for t in range(10):
        for cases, table in tables:
            if t < len(table):
                for j, digit in enumerate(table[t]):
                    different = row[j] ^ (all_cases if digit == '1' else 0)
                    if different & cases:
                        errors.append([cases.bit_count(), t, j + 1])
        row = tick(row, all_cases if t % 2 == 0 else 0)

    row, all_cases = bit_planes(22)
    live = all_cases
    wall_at = {}
    for t in range(22):
        if t in (0, 4, 8):
            good = all_cases
            for bit, digit in zip(row, '000011'):
                good &= bit if digit == '1' else all_cases ^ bit
            wall_at[t] = good
        if t % 2:
            live &= row[0] if t % 4 == 1 else all_cases ^ row[0]
        row = tick(row, all_cases if t % 2 == 0 else 0)
    return {'forward_errors': errors, 'shut': 4096 - opened.bit_count(),
            'open': opened.bit_count(), 'rhythm_easts': live.bit_count(),
            'counterexamples_at_ticks': {t: (live & ~good).bit_count()
                                         for t, good in wall_at.items()}}


def cnf(samples, phase):
    size = 2 * samples
    row = list(range(1, size + 1))
    true = size + 1
    variables = true
    clauses = [[true]]
    for t in range(1, size):
        next_row = []
        for j, (middle, right) in enumerate(zip(row, row[1:])):
            left = row[j - 1] if j else (true if t % 2 else -true)
            gate, output = variables + 1, variables + 2
            variables += 2
            # gate iff middle OR right, output iff left XOR gate.
            clauses.extend([[-middle, gate], [-right, gate], [middle, right, -gate],
                            [-left, -gate, -output], [left, gate, -output],
                            [-left, gate, output], [left, -gate, output]])
            next_row.append(output)
        row = next_row
        if t % 2:
            sample = (t - 1) // 2
            clauses.append([row[0] if (sample + phase) % 4 == 3 else -row[0]])
    return (f'p cnf {variables} {len(clauses)}\n' +
            ''.join(' '.join(map(str, clause)) + ' 0\n' for clause in clauses))


def solve(directory, samples, phase):
    stem = directory / f'phase{phase}-n{samples}'
    formula = stem.with_suffix('.cnf')
    formula.write_bytes(cnf(samples, phase).encode('ascii'))
    proof = stem.with_suffix('.lrat')
    solver = shutil.which('cadical')
    result = subprocess.run([solver, '-q', '--lrat', str(formula), str(proof)],
                            capture_output=True, text=True)
    record = {'samples': samples, 'cnf_sha256': hashlib.sha256(formula.read_bytes()).hexdigest()}
    if result.returncode == 10:
        positives = {int(v) for line in result.stdout.splitlines() if line.startswith('v ')
                     for v in line[2:].split() if int(v) > 0}
        row = [int(j in positives) for j in range(1, 2 * samples + 1)]
        record['east'] = ''.join(map(str, row))
        for t in range(1, 2 * samples):
            row = tick(row, int(t % 2))
            if t % 2:
                assert row[0] == int(((t - 1) // 2 + phase) % 4 == 3)
    elif result.returncode == 20:
        verify = subprocess.run(['cake_lpr', str(formula), str(proof)],
                                capture_output=True, text=True, check=True)
        assert 's VERIFIED UNSAT' in verify.stdout, verify
        drat = stem.with_suffix('.drat')
        second = subprocess.run([solver, '-q', str(formula), str(drat)], capture_output=True)
        assert second.returncode == 20
        trimmed = subprocess.run(['drat-trim', str(formula), str(drat)],
                                 capture_output=True, text=True, check=True)
        assert 's VERIFIED' in trimmed.stdout, trimmed
        record['lrat_sha256'] = hashlib.sha256(proof.read_bytes()).hexdigest()
        record['lrat_bytes'] = proof.stat().st_size
    else:
        raise RuntimeError(result)
    return record


def rhythm(directory):
    directory.mkdir(parents=True, exist_ok=True)
    results = {}
    for phase in range(4):
        # After 0..3 samples the rotation begins 0001. Once the
        # 32-sample exclusion is checked, 35 samples exclude every phase.
        n = 32 if phase == 0 else 32 + (-phase) % 4
        entries = [solve(directory, n, phase)]
        if 'east' in entries[0]:
            raise ValueError(f'Expected upper bound failed: {entries[0]}')
        while 'east' not in entries[-1]:
            n -= 1
            entries.append(solve(directory, n, phase))
        results[phase] = entries
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('gate')
    commands.add_parser('rhythm').add_argument('directory', type=Path)
    args = parser.parse_args()
    result = gate() if args.command == 'gate' else rhythm(args.directory.resolve())
    print(json.dumps(result, indent=2))
